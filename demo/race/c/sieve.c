/* The sieve of BYTE magazine, 1981: the odd primes up to 16383, ten times. */
#include <stdio.h>
#define SIZE 8190
unsigned char flags[SIZE + 1];

unsigned int sieve(void)
{
	unsigned int count = 0, i, k, prime;
	for (i = 0; i <= SIZE; i++)
		flags[i] = 1;
	for (i = 0; i <= SIZE; i++) {
		if (flags[i]) {
			prime = i + i + 3;
			for (k = i + prime; k <= SIZE; k += prime)
				flags[k] = 0;
			count++;
		}
	}
	return count;
}
int main(void)
{
	unsigned int n = 0;
	unsigned char i;
	for (i = 0; i < 10; i++)
		n = sieve();
	printf("%u primes\n", n);
	return 0;
}
