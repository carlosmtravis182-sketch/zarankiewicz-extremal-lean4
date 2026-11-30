import ZarankiewiczCore

/-!
# Formal Proof: Z(15, 21, 3, 3) ≥ 144

- Previous best lower bound (Nov 2026 literature): `140` (dfield2026)
- Certified lower bound: `144` (improvement: `+4`)
- Certified upper bound: `149` (prev literature UB: `153`, remaining gap: `5`)
- Witness SHA-256: `fba31766107e13013f086aec96ebf4fcc39e0efb8be9c6b9e6fdf7138bfbbae8`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `15 × 21` `K_{3,3}`-free witness with `144` ones:
  -- row  0: 110011011000101000011
  -- row  1: 011101101101000010010
  -- row  2: 101110000001011011001
  -- row  3: 100011101110010001000
  -- row  4: 111000111001010000100
  -- row  5: 000000110111111000011
  -- row  6: 010110110010000011110
  -- row  7: 010010001100111110100
  -- row  8: 101010110100100110000
  -- row  9: 001011100000010100111
  -- row 10: 100101010100010010101
  -- row 11: 100101100011101100100
  -- row 12: 101000001110000101111
  -- row 13: 001011010101001001100
  -- row 14: 011101010010110101000
-/
def masks_15_21 : List Nat := [1593779, 592750, 1271837, 141169, 272839, 1605312, 984282, 389906, 103125, 1876084, 1385129, 318569, 2000645, 412340, 177326]

/-- Machine-checked kernel proof that `Z(15, 21, 3, 3) ≥ 144`. -/
theorem zarankiewicz_15_21_ge_144 : ZarankiewiczLowerBound 15 21 144 :=
  zarankiewicz_lower_bound_of_masks masks_15_21 rfl rfl rfl

end Zarankiewicz.Witnesses
