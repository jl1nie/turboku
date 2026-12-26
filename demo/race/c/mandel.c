/* The Mandelbrot set in numbers with 12 bits behind the point. */
#include <unistd.h>
#define WIDE 78
#define HIGH 22
#define MOST 50

int mul(int a, int b)
{
	return (long)a * b >> 12;
}
unsigned char depth(int x, int y)
{
	int a = 0, b = 0, aa, bb;
	unsigned char n;
	for (n = 0; n < MOST; n++) {
		if (a <= -8192 || a >= 8192 || b <= -8192 || b >= 8192)
			return n;
		aa = mul(a, a);
		bb = mul(b, b);
		if (aa + bb > 16384)
			return n;
		b = mul(a, b) * 2 + y;
		a = aa - bb + x;
	}
	return MOST;
}
char shade(unsigned char n)
{
	return n == MOST ? ' ' : " .:-=+*#%@"[n < 9 ? n : 9];
}
int main(void)
{
	char line[WIDE + 1];
	unsigned char row, c;
	line[WIDE] = '\n';
	for (row = 0; row < HIGH; row++) {
		for (c = 0; c < WIDE; c++)
			line[c] = shade(depth(c * 160 - 9000, row * 400 - 4200));
		write(1, line, WIDE + 1);
	}
	return 0;
}
