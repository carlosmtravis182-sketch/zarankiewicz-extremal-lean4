import ZarankiewiczCore

/-!
# Formal Proof: Z(14, 21, 3, 3) ≥ 136

- Previous best lower bound (Nov 2026 literature): `131` (BNL2026)
- Certified lower bound: `136` (improvement: `+5`)
- Certified upper bound: `141` (prev literature UB: `143`, remaining gap: `5`)
- Witness SHA-256: `37d0faec52ba0f3d7ec8b57911f662d507a0591978fe426169d7f839dd558d18`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `14 × 21` `K_{3,3}`-free witness with `136` ones:
  -- row  0: 000111000111110101110
  -- row  1: 011111001100001000100
  -- row  2: 001100110100101000010
  -- row  3: 011000001011111000010
  -- row  4: 010010111000100001110
  -- row  5: 100100011010101100101
  -- row  6: 010000100111001011101
  -- row  7: 100001011100011001011
  -- row  8: 001010101110000110011
  -- row  9: 110011100000111110000
  -- row 10: 011001010001000110111
  -- row 11: 111110010010010011000
  -- row 12: 101101101001100011000
  -- row 13: 010100111101010100000
-/
def masks_14_21 : List Nat := [966200, 279358, 545484, 556294, 922066, 1365385, 1527362, 1729441, 1673044, 127091, 1935526, 205983, 203117, 43978]

/-- Machine-checked kernel proof that `Z(14, 21, 3, 3) ≥ 136`. -/
theorem zarankiewicz_14_21_ge_136 : ZarankiewiczLowerBound 14 21 136 :=
  zarankiewicz_lower_bound_of_masks masks_14_21 rfl rfl rfl

end Zarankiewicz.Witnesses
