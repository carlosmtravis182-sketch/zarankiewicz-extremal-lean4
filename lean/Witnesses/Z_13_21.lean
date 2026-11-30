import ZarankiewiczCore

/-!
# Formal Proof: Z(13, 21, 3, 3) ≥ 131

- Previous best lower bound (Nov 2026 literature): `127` (BNL2026)
- Certified lower bound: `131` (improvement: `+4`)
- Certified upper bound: `133` (prev literature UB: `134`, remaining gap: `2`)
- Witness SHA-256: `f660885879dac014fe8f05851bbacf2a7cc66a4fd4d3199487272876f84f9549`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `13 × 21` `K_{3,3}`-free witness with `131` ones:
  -- row  0: 110011110000100101101
  -- row  1: 000111011111100100000
  -- row  2: 000010111010001011110
  -- row  3: 001001101100110011001
  -- row  4: 011010001101001101011
  -- row  5: 100100110100011100011
  -- row  6: 111111100110000010010
  -- row  7: 011100101010111100100
  -- row  8: 101001000011010101110
  -- row  9: 101110000001101010101
  -- row 10: 011000000000000011100
  -- row 11: 010101011001010010111
  -- row 12: 110000010111111011000
-/
def masks_13_21 : List Nat := [1478899, 40888, 1000912, 1258340, 1755926, 1630921, 591487, 324942, 961573, 1398813, 458758, 1911210, 228995]

/-- Machine-checked kernel proof that `Z(13, 21, 3, 3) ≥ 131`. -/
theorem zarankiewicz_13_21_ge_131 : ZarankiewiczLowerBound 13 21 131 :=
  zarankiewicz_lower_bound_of_masks masks_13_21 rfl rfl rfl

end Zarankiewicz.Witnesses
