#include <stdio.h>
#include <stddef.h>
#include "/grid_gpu.h"



int main(void){ printf("sizeof rfg_atom_g=%zu lstOff=%zu\n", sizeof(rfg_atom_g), offsetof(rfg_atom_g,lstOff), offsetof(rfg_atom_g,lstN)); return 0; }
