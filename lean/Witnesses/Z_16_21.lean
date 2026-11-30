import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 21, 3, 3) ≥ 152

- Previous best lower bound (Nov 2026 literature): `148` (dfield2026)
- Certified lower bound: `152` (improvement: `+4`)
- Certified upper bound: `157` (prev literature UB: `162`, remaining gap: `5`)
- Witness SHA-256: `be9edf61fd8d0559f2cd39916fb31a0852de365d0cbee014e9cafabf33fb37b4`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 21` `K_{3,3}`-free witness with `152` ones:
  -- row  0: 111000101101100001010
  -- row  1: 001100110111010110000
  -- row  2: 100010010110001101110
  -- row  3: 010001011001000110110
  -- row  4: 100101000101101100100
  -- row  5: 000111010011100001010
  -- row  6: 100100011000111010010
  -- row  7: 101110000001000010111
  -- row  8: 011101100000011001110
  -- row  9: 110001000011011011001
  -- row 10: 000010111001111000101
  -- row 11: 000011100100110110011
  -- row 12: 111111011000000100001
  -- row 13: 001001001110001000011
  -- row 14: 010100001110100011101
  -- row 15: 101001110010100010100
-/
def masks_16_21 : List Nat := [662343, 110284, 968337, 887202, 317993, 662712, 618889, 1902621, 942190, 1272867, 1341904, 1684080, 1081791, 1591076, 1513226, 333029]

/-- Machine-checked kernel proof that `Z(16, 21, 3, 3) ≥ 152`. -/
theorem zarankiewicz_16_21_ge_152 : ZarankiewiczLowerBound 16 21 152 :=
  zarankiewicz_lower_bound_of_masks masks_16_21 rfl rfl rfl

end Zarankiewicz.Witnesses
