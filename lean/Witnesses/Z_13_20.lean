import ZarankiewiczCore

/-!
# Formal Proof: Z(13, 20, 3, 3) ≥ 125

- Previous best lower bound (Nov 2026 literature): `120` (ext(13,19))
- Certified lower bound: `125` (improvement: `+5`)
- Certified upper bound: `128` (prev literature UB: `128`, remaining gap: `3`)
- Witness SHA-256: `e88edd8fe8ae91aae15e2c3e8f6f96079e63c69c13dead6ac30355637f5819ae`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `13 × 20` `K_{3,3}`-free witness with `125` ones:
  -- row  0: 11001111000010010110
  -- row  1: 00011101111110010000
  -- row  2: 00001011101000101111
  -- row  3: 00100110110011001100
  -- row  4: 01101000110100110101
  -- row  5: 10010011010001110001
  -- row  6: 11111110011000001001
  -- row  7: 01110010101011110010
  -- row  8: 10100100001101010111
  -- row  9: 10111000000110101010
  -- row 10: 01100000000000001110
  -- row 11: 01010101100101001011
  -- row 12: 11000001011111101100
-/
def masks_13_20 : List Nat := [430323, 40888, 1000912, 209764, 707350, 582345, 591487, 324942, 961573, 350237, 458758, 862634, 228995]

/-- Machine-checked kernel proof that `Z(13, 20, 3, 3) ≥ 125`. -/
theorem zarankiewicz_13_20_ge_125 : ZarankiewiczLowerBound 13 20 125 :=
  zarankiewicz_lower_bound_of_masks masks_13_20 rfl rfl rfl

end Zarankiewicz.Witnesses
