# The specification of ku: index

[日本語](docs/ja/SPEC.md)

It is split into six documents by what you read them for.

| Document | Contents | Changes when |
|---|---|---|
| [LANGUAGE.md](LANGUAGE.md) | The rules of the language, the same on every machine and in every compiler | A rule is decided anew |
| [ABI-6809.md](ABI-6809.md) | Sizes, layout, passing and agreements with the OS on the 6809 | An agreement for connecting changes |
| [LIBRARY.md](LIBRARY.md) | The functions of the standard library | A function is added |
| [IMPLEMENTATION.md](IMPLEMENTATION.md) | How the compilers are made, limits, measured speed and size | Any time |
| [DESIGN.md](DESIGN.md) | Why and how things were decided, candidates, open questions | Something is decided |
| [CONFORMANCE.md](CONFORMANCE.md) | The specification both compilers keep, what may differ, tests | Tests or differences are added |

If they disagree, `LANGUAGE.md` is right.

How the compilers are checked against all this is in [TESTING.md](TESTING.md).

These are the English versions. The originals, in Japanese, are in [docs/ja](docs/ja). A change goes into both.

## Chapter numbers

The numbers are given to topics and are the same as in the `SPEC.md` from before the split. The same topic has the same number in every document, so for a "SPEC 13" in the sources or tests, look at row 13 of the table below. "13.9" in `tests/rules` is rule 9 of chapter 13 of `LANGUAGE.md`.

| Chapter | [Rules](LANGUAGE.md) | [On the 6809](ABI-6809.md) | [Library](LIBRARY.md) | [How it is made](IMPLEMENTATION.md) | [Decisions](DESIGN.md) | [Conformance](CONFORMANCE.md) |
|---|---|---|---|---|---|---|
| 1. Aims |  |  |  |  | ● |  |
| 2. An example | ● |  |  |  |  |  |
| 3. Types | ● | ● |  |  | ● |  |
| 4. Type inference | ● |  |  |  | ● |  |
| 5. Statements | ● |  |  |  |  |  |
| 6. enum and match | ● | ● |  | ● |  |  |
| 7. Expressions | ● |  |  | ● |  | ● |
| 8. What was left out |  |  |  |  | ● |  |
| 9. Passing parameters and results | ● | ● |  | ● | ● |  |
| 10. Target environments |  | ● |  | ● | ● |  |
| 11. Self-hosting |  |  |  | ● |  |  |
| 12. Forks in the design (decided) |  |  |  |  | ● |  |
| 13. Owned types (affine types) | ● |  |  | ● | ● |  |
| 14. Function pointers, and closures that can only be passed | ● | ● |  | ● | ● | ● |
| 15. 32-bit integers | ● | ● |  | ● |  |  |
| 16. Several files and the ku command | ● |  |  | ● | ● |  |
| 17. Inlining |  |  |  | ● |  | ● |
| 18. Collections and iterators | ● |  | ● | ● | ● | ● |
| 19. What can be used without use | ● | ● |  | ● |  |  |
| 20. OS calls and arguments at start-up | ● | ● | ● |  | ● | ● |
| 21. Tuples | ● |  |  |  |  |  |
| 22. The compiler written in ku |  |  |  | ● |  | ● |
| 23. Returning failure: `?` and `Error` | ● |  |  |  |  | ● |
| 24. The standard library, and text with values in it | ● |  | ● |  |  |  |
| 25. The edges of integers | ● |  |  |  |  | ● |
| 26. Checking views, and `unsafe` | ● |  |  | ● |  | ● |
| 27. Range checks | ● |  |  | ● |  | ● |
| 28. Nodes: `new` and `Shared` | ● |  |  | ● | ● | ● |
| 29. Interrupts | ● | ● | ● |  | ● | ● |
