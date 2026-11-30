import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 20, 3, 3) ≥ 147

- Previous best lower bound (Nov 2026 literature): `146` (BNL2026)
- Certified lower bound: `147` (improvement: `+1`)
- Certified upper bound: `152` (prev literature UB: `155`, remaining gap: `5`)
- Witness SHA-256: `16b528140bd501304d7553e8ddf426dfd81f30bf9a337ad4e496c21340b3db5b`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 20` `K_{3,3}`-free witness with `147` ones:
  -- row  0: 11100010100110010101
  -- row  1: 00110011011100111000
  -- row  2: 10001011011001010011
  -- row  3: 01000101110100001011
  -- row  4: 10010100010111010010
  -- row  5: 00011101001110000101
  -- row  6: 11010001000011101001
  -- row  7: 10111000000100001011
  -- row  8: 00110110101001100011
  -- row  9: 11001100001101101100
  -- row 10: 00101001100111100010
  -- row 11: 00101100010010111001
  -- row 12: 11111101110000000000
  -- row 13: 00011010110001001100
  -- row 14: 01010000101010011110
  -- row 15: 10100111000010001110
-/
def masks_16_20 : List Nat := [694599, 118476, 829137, 854946, 309801, 662712, 618635, 854045, 812396, 224307, 293268, 643636, 959, 205656, 496906, 463077]

/-- Machine-checked kernel proof that `Z(16, 20, 3, 3) ≥ 147`. -/
theorem zarankiewicz_16_20_ge_147 : ZarankiewiczLowerBound 16 20 147 :=
  zarankiewicz_lower_bound_of_masks masks_16_20 rfl rfl rfl

end Zarankiewicz.Witnesses
