import ZarankiewiczCore

/-!
# Formal Proof: Z(14, 23, 3, 3) ≥ 146

- Previous best lower bound (Nov 2026 literature): `141` (dfield2026)
- Certified lower bound: `146` (improvement: `+5`)
- Certified upper bound: `151` (prev literature UB: `153`, remaining gap: `5`)
- Witness SHA-256: `aafcaff1f9e3fc582bd80e8e1e96a59b81361dfeb39aa5b3cb173c16eaffc854`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `14 × 23` `K_{3,3}`-free witness with `146` ones:
  -- row  0: 01110110111010010000100
  -- row  1: 01110000001001111110010
  -- row  2: 11001100011000001001110
  -- row  3: 10101111101000100010011
  -- row  4: 00011001101010001101101
  -- row  5: 00010111000101110001110
  -- row  6: 10000011011011010111000
  -- row  7: 01101010000011100000101
  -- row  8: 10100000000101000101101
  -- row  9: 00111101010111001010000
  -- row 10: 11000100100110111011001
  -- row 11: 01001000000101001100001
  -- row 12: 01011010110100000111010
  -- row 13: 10100001110100011100110
-/
def masks_14_23 : List Nat := [1087342, 2614286, 3737139, 6571509, 5969304, 3729640, 964289, 5271638, 5908485, 342716, 5101859, 4401170, 3017562, 3378053]

/-- Machine-checked kernel proof that `Z(14, 23, 3, 3) ≥ 146`. -/
theorem zarankiewicz_14_23_ge_146 : ZarankiewiczLowerBound 14 23 146 :=
  zarankiewicz_lower_bound_of_masks masks_14_23 rfl rfl rfl

end Zarankiewicz.Witnesses
