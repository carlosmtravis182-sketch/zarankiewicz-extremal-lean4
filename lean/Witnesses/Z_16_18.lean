import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 18, 3, 3) ≥ 137

- Previous best lower bound (Nov 2026 literature): `136` (Saurabh2026)
- Certified lower bound: `137` (improvement: `+1`)
- Certified upper bound: `140` (prev literature UB: `140`, remaining gap: `3`)
- Witness SHA-256: `814ef318355cfbb0670f8e7c63e4649a504cffa3350cae8e27f0673068b643f8`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 18` `K_{3,3}`-free witness with `137` ones:
  -- row  0: 100001001110111100
  -- row  1: 100001101001000110
  -- row  2: 110100001101100010
  -- row  3: 111000100011110001
  -- row  4: 001111001001101001
  -- row  5: 010111100100110100
  -- row  6: 000011110001010001
  -- row  7: 100100110000101111
  -- row  8: 010101010011011010
  -- row  9: 011000111101001100
  -- row 10: 010010011010100111
  -- row 11: 110110101010001000
  -- row 12: 000010100111101010
  -- row 13: 101110010111000100
  -- row 14: 001101101110000011
  -- row 15: 111010000100011011
-/
def masks_16_18 : List Nat := [63265, 100705, 72459, 146503, 153916, 45690, 141552, 250057, 93354, 52166, 234898, 17755, 89680, 36509, 198508, 221719]

/-- Machine-checked kernel proof that `Z(16, 18, 3, 3) ≥ 137`. -/
theorem zarankiewicz_16_18_ge_137 : ZarankiewiczLowerBound 16 18 137 :=
  zarankiewicz_lower_bound_of_masks masks_16_18 rfl rfl rfl

end Zarankiewicz.Witnesses
