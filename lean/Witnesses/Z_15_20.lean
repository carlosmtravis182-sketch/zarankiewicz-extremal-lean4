import ZarankiewiczCore

/-!
# Formal Proof: Z(15, 20, 3, 3) ≥ 139

- Previous best lower bound (Nov 2026 literature): `138` (BNL2026)
- Certified lower bound: `139` (improvement: `+1`)
- Certified upper bound: `144` (prev literature UB: `146`, remaining gap: `5`)
- Witness SHA-256: `88f1a9838c3d4d257661d8e180e5b05ccd8514256fd34adbe04bec3727975eb7`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `15 × 20` `K_{3,3}`-free witness with `139` ones:
  -- row  0: 10100010101100110100
  -- row  1: 11000111110011101100
  -- row  2: 01100011100100001011
  -- row  3: 00101111001010000101
  -- row  4: 01110001011111010000
  -- row  5: 00101000111000101001
  -- row  6: 10001010010110011001
  -- row  7: 01010000001010111111
  -- row  8: 01001100100101010101
  -- row  9: 10111101110000010010
  -- row 10: 10001001001101001110
  -- row 11: 01001110011100100010
  -- row 12: 10110100000111100011
  -- row 13: 00101010000001111010
  -- row 14: 00000010111001010011
-/
def masks_15_20 : List Nat := [183621, 226275, 854470, 660724, 48782, 608020, 629329, 1037322, 698674, 295869, 470161, 282226, 817197, 385108, 829248]

/-- Machine-checked kernel proof that `Z(15, 20, 3, 3) ≥ 139`. -/
theorem zarankiewicz_15_20_ge_139 : ZarankiewiczLowerBound 15 20 139 :=
  zarankiewicz_lower_bound_of_masks masks_15_20 rfl rfl rfl

end Zarankiewicz.Witnesses
