import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 22, 3, 3) ≥ 158

- Previous best lower bound (Nov 2026 literature): `150` (dfield2026)
- Certified lower bound: `158` (improvement: `+8`)
- Certified upper bound: `163` (prev literature UB: `167`, remaining gap: `5`)
- Witness SHA-256: `43615aa3ccaa744caab3d9de6df593bd128f9bf2a2a44248807e778fd6134341`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 22` `K_{3,3}`-free witness with `158` ones:
  -- row  0: 1000010101100001111100
  -- row  1: 0110101100101000100110
  -- row  2: 1100110000011100011010
  -- row  3: 0010011110010110010100
  -- row  4: 1010101011000011001010
  -- row  5: 0111011001001001010001
  -- row  6: 1011001000110100101001
  -- row  7: 1101000110001010001101
  -- row  8: 0001100101010101000111
  -- row  9: 0001110010100010110011
  -- row 10: 1100101000010011110001
  -- row 11: 1111010100000001000010
  -- row 12: 0011000111011000111000
  -- row 13: 1010110010101100000101
  -- row 14: 0101001001100110001110
  -- row 15: 0100000011111111100000
-/
def masks_16_22 : List Nat := [1017505, 1643734, 1456179, 682468, 1360725, 2265710, 2436173, 2904459, 3713688, 3360056, 2345043, 1081519, 465804, 2635061, 1861194, 130818]

/-- Machine-checked kernel proof that `Z(16, 22, 3, 3) ≥ 158`. -/
theorem zarankiewicz_16_22_ge_158 : ZarankiewiczLowerBound 16 22 158 :=
  zarankiewicz_lower_bound_of_masks masks_16_22 rfl rfl rfl

end Zarankiewicz.Witnesses
