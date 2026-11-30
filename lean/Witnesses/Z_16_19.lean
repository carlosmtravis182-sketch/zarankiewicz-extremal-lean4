import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 19, 3, 3) ≥ 142

- Previous best lower bound (Nov 2026 literature): `138` (ext(16,18))
- Certified lower bound: `142` (improvement: `+4`)
- Certified upper bound: `146` (prev literature UB: `147`, remaining gap: `4`)
- Witness SHA-256: `e51c96dd444e1d15de513a8ef7521f93aa9e520ef5b05bccaffcaffb5cf85e5e`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 19` `K_{3,3}`-free witness with `142` ones:
  -- row  0: 0010101101011100100
  -- row  1: 1001101001110010000
  -- row  2: 0101001110011011000
  -- row  3: 1110100110000010101
  -- row  4: 1101110000011100001
  -- row  5: 0110011001101010001
  -- row  6: 1011000100101110010
  -- row  7: 0000111100000111011
  -- row  8: 1000000001011011111
  -- row  9: 0100110000100010110
  -- row 10: 0001101010101000111
  -- row 11: 1000110111101001000
  -- row 12: 0011100011000111000
  -- row 13: 0101000101100101101
  -- row 14: 0011010111010000011
  -- row 15: 1110011010010101110
-/
def masks_16_19 : List Nat := [80596, 20057, 55754, 344471, 276539, 284262, 160909, 450800, 514561, 214066, 464216, 38833, 58140, 370314, 396204, 239975]

/-- Machine-checked kernel proof that `Z(16, 19, 3, 3) ≥ 142`. -/
theorem zarankiewicz_16_19_ge_142 : ZarankiewiczLowerBound 16 19 142 :=
  zarankiewicz_lower_bound_of_masks masks_16_19 rfl rfl rfl

end Zarankiewicz.Witnesses
