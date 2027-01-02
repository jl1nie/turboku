# Agreement with NetBSD/m68k 1.6.2 and with C

What `M68K.md`, point 3, asks for. It is about NetBSD and GCC, not about ku: how ku passes its own values between its own functions is not decided here.

Two kinds of rule, and they are not equally sure:

- **Measured** (calls, types): what GCC 2.95.3 of NetBSD 1.6.2 does, shown by programs it compiled (`-O2`, its default of a 68020 with FPU), run on QEMU's 68040. Lines of `tests/m68k_abi/call.out`.
- **Read in the sources** of the 1.6.2 kernel (`sys/arch/m68k`, `sys/arch/nano68k`, `sys/kern`) and libc: program start, system calls, signals, memory. The probes `start` and `sys` show them, and **say the same on NetBSD 1.6.2 on the Nano** (2027-01-02); where the sources had been misread, the board decided.

`cargo test --test m68k_abi` holds each probe to its `.out` file. The probes are our code alone (no libc, no libgcc); `tests/m68k_abi/build.sh` makes them again.

## Calls (measured)

| | Rule | Line of `call.out` |
|---|---|---|
| Kept by a call | `d2`-`d7`, `a2`-`a6` (`a6` is the frame pointer), `fp2`-`fp7` | `kept:` |
| Lost in a call | `d0`, `d1`, `a0`, `a1`, `fp0`, `fp1` | `c-survives-clobber...` |
| Arguments | All on the stack, the first at `4(sp)` on entry, each in whole 4-byte slots; the caller removes them | the lines of words |
| `char`, `short` | Extended to 32 bits by their sign, in one slot | `char short int (prototype)` |
| `long long` | Two slots, high word first | `char short int longlong pointer` |
| `float`, `double`, `long double` | 4 (with a prototype; 8 without), 8, 12 bytes | `double double longdouble`, `float int` |
| Struct of 1, 2 or 3 bytes | In the **low** bytes of its slot, as an integer of that size would be | `struct1 struct2 struct3 struct4` |
| Struct of more than 4 bytes | From the start of its first slot, the last padded behind | `struct5 struct6 struct8`, `struct12 ...` |
| Variadic | The same places; `va_arg` walks them | `variadic:`, `variadic-from-c:` |
| Result of 1, 2 or 4 bytes | `d0` (rely on the low bytes only for 1 and 2) | `char:`, `short:`, `int:` |
| Result of 8 bytes | `d0` high, `d1` low | `longlong:` |
| Pointer result | **`a0`**, which C reads; GCC's functions also leave it in `d0` | `pointer:`, `c-reads-pointer-from-a0` |
| Floating result | `fp0`, extended | `float:`, `double:`, `longdouble:` |
| Struct result, of any size | Never in registers: the caller puts the address for it in **`a0`**, the callee writes there | `struct1:` ... `struct-double:`, `c-reads-struct-from-a0-address` |

Hand-written functions that return a pointer should set both `a0` and `d0`. Unions, complex numbers and `-fpic` (`a5`) were not measured.

## Types (measured)

| Type | Size | Alignment in a struct |
|---|---|---|
| `char` (signed) | 1 | 1 |
| `short` | 2 | 2 |
| `int`, `long`, pointer, `float` | 4 | **4** |
| `long long`, `double` | 8 | **8** |
| `long double` | 12 | **8** (`struct {char; long double}` has 24 bytes) |

This is not the 2-byte alignment of older m68k systems. A struct of `char`s has no padding (3, 5 bytes); bit fields fill from the high bit, and `{unsigned a:3, b:7}` has 2 bytes.

**Stack.** At a call `sp` was a multiple of 4 in every case measured (a 3-byte array, a `char` local, `alloca(3)`), and it is at program start. Keep it so; do not count on more.

## Program start (`start.out`)

`execve` leaves (`copyargs`, `setregs`):

- `sp`, a multiple of 4, points at `argc`; then the pointers of `argv`, a 0, those of `envp`, a 0, and the auxiliary vector as pairs (`AT_NULL` alone for a static program); the strings follow.
- `a2` points at `ps_strings` {`argv`, `argc`, `envp`, `envc`}, at `0xfffbfff0`: 16 bytes below the top of user space, `0xfffc0000`, on nano68k.
- All other data and address registers are 0. The FPU is in its null state.
- A dynamic program starts in `/usr/libexec/ld.elf_so`, which finds `AT_PHDR`, `AT_PHENT`, `AT_PHNUM`, `AT_PAGESZ`, `AT_BASE`, `AT_FLAGS`, `AT_ENTRY` in the vector and enters the program with `a0` and `a1` set (its object and its clean-up).

## System calls (`sys.out`)

- `trap #0`, the number in `d0`, the arguments on the stack from `4(sp)` on, as a C function finds them; the word at `(sp)` is not read.
- Success: carry clear, the result in `d0`. `d1` is unchanged unless the call has a second result. `a0` is unchanged on nano68k; kernels with `COMPAT_AOUT_M68K` (`GENERIC` of mac68k, x68k and others) put the result there too. So do not rely on `a0` either way: a stub that returns a pointer to C copies `d0` to `a0` itself.
- Failure: carry set, the error in `d0`; `d1` and `a0` unchanged. (`ENOENT` 2, `EBADF` 9, `EFAULT` 14, `EEXIST` 17.)
- All other registers are kept.
- Two results: `pipe` read end in `d0`, write end in `d1`. `fork`, `vfork`: in the parent `d0` is the child and `d1` is 0; in the child `d0` is 0 and `d1` is as before the call (libc's `fork` expects a 1 there, and comes out right with any value). `lseek` gives its offset in `d0:d1`.
- A 64-bit argument has a padding word before it: `lseek(fd, pad, offset, whence)`, `pread`/`pwrite(fd, buf, n, pad, offset)`, `mmap(addr, len, prot, flags, fd, pad, offset)`.
- `__syscall` (198) takes the number as a 64-bit first argument, its low half second; `syscall` (0) takes it as one word.
- `break` (17) takes the new end of the data, not an increase, and returns 0.

## Signals (`sys.out`)

- `__sigaction14` (291) with `struct sigaction` {handler, 16 bytes of mask, flags}, 24 bytes. The older `sigaction` (46) is another structure.
- The handler is called as C: `handler(int sig, int code, struct sigcontext *scp)`. It may spoil what any C function may, and everything is put back afterwards, `d0` and `a1` too. The FPU registers are put back only where there is an FPU: **on the Nano, where the kernel emulates it, `fp0`-`fp7` are not saved** (`fputype` is 0), so a handler that calculates with floating point spoils `fp0` and `fp1` of what it interrupted.
- It returns into the kernel's code on the user stack (`sigcode.s`, 18 bytes, shown by `sigreturn-code`): it calls the handler, drops the signal number and does **`trap #3`**, which restores from the context; if that returns, `exit(errno)`.
- `struct sigcontext`, 44 bytes: `sc_onstack`, old mask, `sc_sp`, `sc_fp`, `sc_ap`, `sc_pc`, `sc_ps`, 16 bytes of `sc_mask`.

## Executables

The kernel takes a file for a program of NetBSD only with a `PT_NOTE` of at most 1024 bytes that starts with {7, 4, 1, "NetBSD\0\0", version}. Without it `execve` fails with `ENOEXEC` (8), and a shell then tries to read the file as a script. `crt0` has the note, and `src/m68k/elf.rs` writes it.

## Memory

- A page is **4096** bytes on nano68k (`sysctl hw.pagesize`). Other m68k ports of NetBSD have 8192, and the official binaries align their segments to `0x2000`: an executable should do so too.
- A static program's text starts at `0x2000`; page 0 is not mapped; user space ends below `0xfffc0000`.
- Code written at run time needs a page that may be executed (`mmap`, `mprotect`) and then the instruction cache flushed, as `m68k_sync_icache` of `libm68k` does: **`trap #12`**, `d0` = `0x80000004`, `a1` = address, `d1` = length. QEMU does not need it, so no test on the PC can tell whether it was left out.
