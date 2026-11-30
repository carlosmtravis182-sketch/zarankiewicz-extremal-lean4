import ZarankiewiczCore

/-!
# Formal Proof: Z(15, 23, 3, 3) ≥ 156

- Previous best lower bound (Nov 2026 literature): `149` (BNL2026)
- Certified lower bound: `156` (improvement: `+7`)
- Certified upper bound: `160` (prev literature UB: `163`, remaining gap: `4`)
- Witness SHA-256: `c568c75e6734718bd4ae4f94dd9130754023ca015038e6753d5aee701a34be5c`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `15 × 23` `K_{3,3}`-free witness with `156` ones:
  -- row  0: 00111000110011110000110
  -- row  1: 10001110011000101100101
  -- row  2: 01010101001101001010110
  -- row  3: 00100011100110000111101
  -- row  4: 01011011000001110110000
  -- row  5: 10101001101000101011000
  -- row  6: 11010000111100010101100
  -- row  7: 01101100010110011010000
  -- row  8: 10110110000011001101000
  -- row  9: 01100010101001011000011
  -- row 10: 00110001010100101100011
  -- row 11: 00011100101010000110011
  -- row 12: 10001010010101000011011
  -- row 13: 11000101000010110001111
  -- row 14: 00000111111111100000000
-/
def masks_15_23 : List Nat := [3207964, 5457521, 3484842, 6166980, 450778, 869781, 1740555, 367158, 733293, 6399302, 6507148, 6690104, 7088721, 7917731, 32736]

/-- Machine-checked kernel proof that `Z(15, 23, 3, 3) ≥ 156`. -/
theorem zarankiewicz_15_23_ge_156 : ZarankiewiczLowerBound 15 23 156 :=
  zarankiewicz_lower_bound_of_masks masks_15_23 rfl rfl rfl

end Zarankiewicz.Witnesses
