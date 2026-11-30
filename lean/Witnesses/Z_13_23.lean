import ZarankiewiczCore

/-!
# Formal Proof: Z(13, 23, 3, 3) ≥ 140

- Previous best lower bound (Nov 2026 literature): `139` (dfield2026)
- Certified lower bound: `140` (improvement: `+1`)
- Certified upper bound: `143` (prev literature UB: `143`, remaining gap: `3`)
- Witness SHA-256: `572c1cb031b977708182c9aeac0149d96d3014c92ddbf9dccb96285189ba52ca`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `13 × 23` `K_{3,3}`-free witness with `140` ones:
  -- row  0: 11011010010111010100000
  -- row  1: 01010100110010101010011
  -- row  2: 11101111000001100000111
  -- row  3: 01110010101100011000101
  -- row  4: 01000101111001010110100
  -- row  5: 00000011111111100001001
  -- row  6: 01101001001110101110000
  -- row  7: 00110000100101100111110
  -- row  8: 10100111100010011101000
  -- row  9: 00111100001011010011001
  -- row 10: 00011110011000101101100
  -- row 11: 10000100000101001000010
  -- row 12: 10001001010100011011111
-/
def masks_13_23 : List Nat := [178779, 6640426, 7364855, 5344590, 1484706, 4751296, 482454, 4090124, 758245, 5026876, 1787512, 2172961, 8227473]

/-- Machine-checked kernel proof that `Z(13, 23, 3, 3) ≥ 140`. -/
theorem zarankiewicz_13_23_ge_140 : ZarankiewiczLowerBound 13 23 140 :=
  zarankiewicz_lower_bound_of_masks masks_13_23 rfl rfl rfl

end Zarankiewicz.Witnesses
