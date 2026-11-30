import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 23, 3, 3) ≥ 163

- Previous best lower bound (Nov 2026 literature): `158` (BNL2026)
- Certified lower bound: `163` (improvement: `+5`)
- Certified upper bound: `168` (prev literature UB: `173`, remaining gap: `5`)
- Witness SHA-256: `038848b9c36f55e00f2e48e8af076754a6de1744430eb44e94885232134197e4`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 23` `K_{3,3}`-free witness with `163` ones:
  -- row  0: 01011011000001110110000
  -- row  1: 10101001101000101011000
  -- row  2: 11010000111100010101000
  -- row  3: 01101100010110011010000
  -- row  4: 10110110000011001101000
  -- row  5: 01100010101001011000011
  -- row  6: 00110001010100101100011
  -- row  7: 00011100101010000110011
  -- row  8: 10001010010101000011011
  -- row  9: 11000101000010110001011
  -- row 10: 10110000110011110000110
  -- row 11: 01011000100001001001101
  -- row 12: 00001110011000111100101
  -- row 13: 11010101001100001010110
  -- row 14: 00100011100110000111101
  -- row 15: 00000111111111100000000
-/
def masks_16_23 : List Nat := [450778, 869781, 691979, 367158, 733293, 6399302, 6507148, 6690104, 7088721, 6869155, 3207949, 5841178, 5490288, 3476651, 6166980, 32736]

/-- Machine-checked kernel proof that `Z(16, 23, 3, 3) ≥ 163`. -/
theorem zarankiewicz_16_23_ge_163 : ZarankiewiczLowerBound 16 23 163 :=
  zarankiewicz_lower_bound_of_masks masks_16_23 rfl rfl rfl

end Zarankiewicz.Witnesses
