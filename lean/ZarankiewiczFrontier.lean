import ZarankiewiczUpperCerts
import Witnesses.Z_12_17
import Witnesses.Z_13_19
import Witnesses.Z_13_20
import Witnesses.Z_13_21
import Witnesses.Z_13_23
import Witnesses.Z_14_19
import Witnesses.Z_14_20
import Witnesses.Z_14_21
import Witnesses.Z_14_22
import Witnesses.Z_14_23
import Witnesses.Z_15_19
import Witnesses.Z_15_20
import Witnesses.Z_15_21
import Witnesses.Z_15_22
import Witnesses.Z_15_23
import Witnesses.Z_16_17
import Witnesses.Z_16_18
import Witnesses.Z_16_19
import Witnesses.Z_16_20
import Witnesses.Z_16_21
import Witnesses.Z_16_22
import Witnesses.Z_16_23

/-!
# Zarankiewicz Frontier — Complete Kernel-Verified Lower & Upper Bound Audit Module

Imports all 22 frontier lower-bound witness certificates and all 14 new upper-bound
certificates, and prints the exact axioms used by every theorem directly from Lean 4.36.0's kernel.
-/

#print axioms Zarankiewicz.Witnesses.zarankiewicz_12_17_ge_103
#print axioms Zarankiewicz.Witnesses.zarankiewicz_13_19_ge_120
#print axioms Zarankiewicz.Witnesses.zarankiewicz_13_20_ge_125
#print axioms Zarankiewicz.Witnesses.zarankiewicz_13_21_ge_131
#print axioms Zarankiewicz.Witnesses.zarankiewicz_13_23_ge_140
#print axioms Zarankiewicz.Witnesses.zarankiewicz_14_19_ge_128
#print axioms Zarankiewicz.Witnesses.zarankiewicz_14_20_ge_131
#print axioms Zarankiewicz.Witnesses.zarankiewicz_14_21_ge_136
#print axioms Zarankiewicz.Witnesses.zarankiewicz_14_22_ge_142
#print axioms Zarankiewicz.Witnesses.zarankiewicz_14_23_ge_146
#print axioms Zarankiewicz.Witnesses.zarankiewicz_15_19_ge_136
#print axioms Zarankiewicz.Witnesses.zarankiewicz_15_20_ge_139
#print axioms Zarankiewicz.Witnesses.zarankiewicz_15_21_ge_144
#print axioms Zarankiewicz.Witnesses.zarankiewicz_15_22_ge_150
#print axioms Zarankiewicz.Witnesses.zarankiewicz_15_23_ge_156
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_17_ge_132
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_18_ge_137
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_19_ge_142
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_20_ge_147
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_21_ge_152
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_22_ge_158
#print axioms Zarankiewicz.Witnesses.zarankiewicz_16_23_ge_163
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_13_21_le_133
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_14_20_le_136
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_14_21_le_141
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_14_22_le_146
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_14_23_le_151
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_15_20_le_144
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_15_21_le_149
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_15_22_le_155
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_15_23_le_160
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_16_19_le_146
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_16_20_le_152
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_16_21_le_157
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_16_22_le_163
#print axioms Zarankiewicz.UpperCerts.zarankiewicz_16_23_le_168

#print axioms Zarankiewicz.zarankiewicz_lower_bound_of_masks
#print axioms Zarankiewicz.zarankiewicz_monotone_col
#print axioms Zarankiewicz.zarankiewicz_two_one_col
#print axioms Zarankiewicz.zarankiewicz_symm
#print axioms Zarankiewicz.kst_k22_rows
#print axioms Zarankiewicz.kst_k23_rows
#print axioms Zarankiewicz.kst_k23_cols
#print axioms Zarankiewicz.kst_k33_rows
#print axioms Zarankiewicz.z22UB_of_split_row
#print axioms Zarankiewicz.z23UB_of_split_col
#print axioms Zarankiewicz.z23UB_of_roman_col_filtered
#print axioms Zarankiewicz.z33UB_of_roman_row_filtered
#print axioms Zarankiewicz.z33UB_of_roman_row_split_filtered
#print axioms Zarankiewicz.z23UB_12_12_60
#print axioms Zarankiewicz.z23UB_13_12_64
#print axioms Zarankiewicz.Z23Cert.z23UB_of_checkZ23
