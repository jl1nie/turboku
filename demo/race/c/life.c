/* Life on 32 by 32 cells without an edge, 40 steps. */
#include <stdio.h>
unsigned char cells[1024], next[1024];

void step(void)
{
	unsigned char x, y, n;
	unsigned int row, above, below, l, r, i;
	for (y = 0; y < 32; y++) {
		row = (unsigned int)y * 32;
		above = (unsigned int)((y - 1) & 31) * 32;
		below = (unsigned int)((y + 1) & 31) * 32;
		for (x = 0; x < 32; x++) {
			l = (x - 1) & 31;
			r = (x + 1) & 31;
			n = cells[above + l] + cells[above + x] + cells[above + r] + cells[row + l] + cells[row + r]
				+ cells[below + l] + cells[below + x] + cells[below + r];
			next[row + x] = n == 3 || (n == 2 && cells[row + x]);
		}
	}
	for (i = 0; i < 1024; i++)
		cells[i] = next[i];
}
int main(void)
{
	unsigned int r = 1, i, n = 0;
	for (i = 0; i < 1024; i++) {
		r = r * 25173 + 13849;
		cells[i] = r >> 15;
	}
	for (i = 0; i < 40; i++)
		step();
	for (i = 0; i < 1024; i++)
		n += cells[i];
	printf("%u cells\n", n);
	return 0;
}
