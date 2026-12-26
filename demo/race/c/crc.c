/* The CRC-32 of 16 KB, bit by bit: 32-bit numbers. */
#include <stdio.h>

int main(void)
{
	unsigned long crc = 0xffffffffUL;
	unsigned int i;
	unsigned char bit;
	for (i = 0; i < 16384; i++) {
		crc ^= (unsigned char)i;
		for (bit = 0; bit < 8; bit++) {
			if (crc & 1)
				crc = (crc >> 1) ^ 0xedb88320UL;
			else
				crc >>= 1;
		}
	}
	printf("%lu\n", ~crc);
	return 0;
}
