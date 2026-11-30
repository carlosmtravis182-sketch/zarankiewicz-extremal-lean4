import ZarankiewiczCore

/-!
# Formal Proof: Z(14, 20, 3, 3) ≥ 131

- Previous best lower bound (Nov 2026 literature): `128` (dfield2026)
- Certified lower bound: `131` (improvement: `+3`)
- Certified upper bound: `136` (prev literature UB: `137`, remaining gap: `5`)
- Witness SHA-256: `81c6b0c4ec3cdc627ae7853c40ddf861a9fb0d225aa08ce7fb88986d1a1d07ca`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `14 × 20` `K_{3,3}`-free witness with `131` ones:
  -- row  0: 10100010101100110100
  -- row  1: 11000111110011101100
  -- row  2: 01110011100100001010
  -- row  3: 00111111001010000101
  -- row  4: 01100001011111010000
  -- row  5: 00111000111001101000
  -- row  6: 10011010010110011000
  -- row  7: 01010000001010111110
  -- row  8: 01011100100101010100
  -- row  9: 10101101110000010010
  -- row 10: 10001001001101001111
  -- row 11: 01001110011100100010
  -- row 12: 10110100000111100011
  -- row 13: 00101010000000111011
-/
def masks_14_20 : List Nat := [183621, 226275, 330190, 660732, 48774, 91932, 105049, 513034, 174394, 295861, 994449, 282226, 817197, 901204]

/-- Machine-checked kernel proof that `Z(14, 20, 3, 3) ≥ 131`. -/
theorem zarankiewicz_14_20_ge_131 : ZarankiewiczLowerBound 14 20 131 :=
  zarankiewicz_lower_bound_of_masks masks_14_20 rfl rfl rfl

end Zarankiewicz.Witnesses
