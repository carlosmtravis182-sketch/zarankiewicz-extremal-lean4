import ZarankiewiczCore

/-!
# Formal Proof: Z(16, 17, 3, 3) ≥ 132

- Previous best lower bound (Nov 2026 literature): `132` (Afrasyab2026)
- Certified lower bound: `132` (improvement: `+0`)
- Certified upper bound: `133` (prev literature UB: `133`, remaining gap: `1`)
- Witness SHA-256: `8d2ecd9d2ed08a0f6ce09ee25227b8e98b5a0c428a4ebc60ef454bbd200385d1`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `16 × 17` `K_{3,3}`-free witness with `132` ones:
  -- row  0: 00110110110011000
  -- row  1: 10010011011001100
  -- row  2: 11001001001100110
  -- row  3: 01101100100110010
  -- row  4: 10011001100111000
  -- row  5: 11001100110001100
  -- row  6: 01100110011000110
  -- row  7: 00110011001110010
  -- row  8: 01100011100101101
  -- row  9: 00111001110000111
  -- row 10: 10011100011010011
  -- row 11: 11000110001111001
  -- row 12: 10010110100100110
  -- row 13: 11000011110010010
  -- row 14: 01101001011011000
  -- row 15: 00111100001101100
-/
def masks_16_17 : List Nat := [13164, 26313, 52371, 39222, 14745, 25395, 50790, 40140, 92614, 115612, 103993, 80995, 51561, 37827, 13974, 27708]

/-- Machine-checked kernel proof that `Z(16, 17, 3, 3) ≥ 132`. -/
theorem zarankiewicz_16_17_ge_132 : ZarankiewiczLowerBound 16 17 132 :=
  zarankiewicz_lower_bound_of_masks masks_16_17 rfl rfl rfl

end Zarankiewicz.Witnesses
