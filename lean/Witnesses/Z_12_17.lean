import ZarankiewiczCore

/-!
# Formal Proof: Z(12, 17, 3, 3) ≥ 103

- Previous best lower bound (Nov 2026 literature): `102` (BNL2026)
- Certified lower bound: `103` (improvement: `+1`)
- Certified upper bound: `104` (prev literature UB: `104`, remaining gap: `1`)
- Witness SHA-256: `cb6cb82d7ad996dbcb4a7f41fb5fb5e7255be9426d1ee42904c583573e9f590e`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `12 × 17` `K_{3,3}`-free witness with `103` ones:
  -- row  0: 01011110100111000
  -- row  1: 10000101001101101
  -- row  2: 10011000011010101
  -- row  3: 00110000101111011
  -- row  4: 01101101010110111
  -- row  5: 00101011111100000
  -- row  6: 11011001100000011
  -- row  7: 11110011000010100
  -- row  8: 11100100110001001
  -- row  9: 00111110001001110
  -- row 10: 10000111111010010
  -- row 11: 11000010010101110
-/
def masks_12_17 : List Nat := [14714, 93345, 87577, 113932, 121526, 4052, 98715, 20687, 74535, 58492, 38881, 59971]

/-- Machine-checked kernel proof that `Z(12, 17, 3, 3) ≥ 103`. -/
theorem zarankiewicz_12_17_ge_103 : ZarankiewiczLowerBound 12 17 103 :=
  zarankiewicz_lower_bound_of_masks masks_12_17 rfl rfl rfl

end Zarankiewicz.Witnesses
