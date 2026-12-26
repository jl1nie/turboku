/* All ways to put eight queens on a board, five times. */
#include <stdio.h>
unsigned char column[8], up[15], down[15];
unsigned int found;

void place(unsigned char row)
{
	unsigned char c;
	if (row == 8) {
		found++;
		return;
	}
	for (c = 0; c < 8; c++) {
		if (!column[c] && !up[row + c] && !down[row + 7 - c]) {
			column[c] = up[row + c] = down[row + 7 - c] = 1;
			place(row + 1);
			column[c] = up[row + c] = down[row + 7 - c] = 0;
		}
	}
}
int main(void)
{
	unsigned char i;
	for (i = 0; i < 5; i++)
		place(0);
	printf("%u boards\n", found);
	return 0;
}
