import ZarankiewiczCore

/-!
# Formal Proof: Z(14, 22, 3, 3) ≥ 142

- Previous best lower bound (Nov 2026 literature): `139` (dfield2026)
- Certified lower bound: `142` (improvement: `+3`)
- Certified upper bound: `146` (prev literature UB: `147`, remaining gap: `4`)
- Witness SHA-256: `933499388b9b8bd2e49d15486af4348430e8053d203b6bfef7d436a8c5e5b50e`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `14 × 22` `K_{3,3}`-free witness with `142` ones:
  -- row  0: 0111011011101001000010
  -- row  1: 0111000000100111111001
  -- row  2: 1100110001100000100111
  -- row  3: 1010111110100010001001
  -- row  4: 0001100110101010110110
  -- row  5: 0001011100010111000111
  -- row  6: 1000001101100101011100
  -- row  7: 1010101001001110000000
  -- row  8: 1010000000011100010110
  -- row  9: 0011110101010100101000
  -- row 10: 1100010010011011101100
  -- row 11: 0100101000011100110000
  -- row 12: 0101101011010000011101
  -- row 13: 1010000111010001110011
-/
def masks_14_22 : List Nat := [1087342, 2614286, 3737139, 2377205, 1791384, 3729640, 960193, 29269, 1718277, 338620, 907555, 211026, 3017562, 3378053]

/-- Machine-checked kernel proof that `Z(14, 22, 3, 3) ≥ 142`. -/
theorem zarankiewicz_14_22_ge_142 : ZarankiewiczLowerBound 14 22 142 :=
  zarankiewicz_lower_bound_of_masks masks_14_22 rfl rfl rfl

end Zarankiewicz.Witnesses
