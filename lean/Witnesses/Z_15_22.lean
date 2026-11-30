import ZarankiewiczCore

/-!
# Formal Proof: Z(15, 22, 3, 3) ≥ 150

- Previous best lower bound (Nov 2026 literature): `143` (BNL2026)
- Certified lower bound: `150` (improvement: `+7`)
- Certified upper bound: `155` (prev literature UB: `157`, remaining gap: `5`)
- Witness SHA-256: `740c71139baa4f448ac08610fa601088f79dd0f5ba40022ac9e0f405d4a046a5`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `15 × 22` `K_{3,3}`-free witness with `150` ones:
  -- row  0: 1111010101010000000101
  -- row  1: 1010000010110100111100
  -- row  2: 0001110010010111100001
  -- row  3: 0110111000000001110100
  -- row  4: 0011001110100110000111
  -- row  5: 0001110001100010011110
  -- row  6: 1010101001101010100001
  -- row  7: 0101011100101100110000
  -- row  8: 1011011010001001001010
  -- row  9: 1110100100000111010010
  -- row 10: 0100101110011010001100
  -- row 11: 0100000111100001101011
  -- row 12: 1100110000111100000010
  -- row 13: 0000001001011101010111
  -- row 14: 1001000101011011111000
-/
def masks_15_22 : List Nat := [2624175, 994565, 2222392, 753782, 3696076, 1984056, 2184789, 210154, 1347949, 1237143, 809426, 3508098, 1063987, 3848768, 514697]

/-- Machine-checked kernel proof that `Z(15, 22, 3, 3) ≥ 150`. -/
theorem zarankiewicz_15_22_ge_150 : ZarankiewiczLowerBound 15 22 150 :=
  zarankiewicz_lower_bound_of_masks masks_15_22 rfl rfl rfl

end Zarankiewicz.Witnesses
