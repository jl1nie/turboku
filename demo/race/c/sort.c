/* Shell's sort of 2,000 numbers, five times. */
#include <stdio.h>
#define N 2000
unsigned int a[N];

void sort(void)
{
	unsigned int gap, i, j, v;
	for (gap = N / 2; gap != 0; gap /= 2) {
		for (i = gap; i < N; i++) {
			v = a[i];
			for (j = i; j >= gap && a[j - gap] > v; j -= gap)
				a[j] = a[j - gap];
			a[j] = v;
		}
	}
}
int main(void)
{
	unsigned int r = 1, sum = 0, i;
	unsigned char k;
	for (k = 0; k < 5; k++) {
		for (i = 0; i < N; i++) {
			r = r * 25173 + 13849;
			a[i] = r;
		}
		sort();
		for (i = 1; i < N; i++)
			if (a[i - 1] > a[i])
				printf("wrong\n");
		sum += a[N / 2];
	}
	printf("the middle: %u\n", sum);
	return 0;
}
