/-!
# Zarankiewicz Extremal Graph Theory — Core Definitions & Sound Kernel Verifier (Pure Lean 4)

Zero external dependencies (pure Lean 4 `Init` only — no Mathlib, no `native_decide`, no `sorry`).
All proofs are verified directly by Lean 4's trusted kernel.
-/

namespace Zarankiewicz

/-- An `m × n` binary matrix representing the bipartite adjacency matrix of a graph on `(m, n)` vertices. -/
abbrev BinMatrix (m n : Nat) := Fin m → Fin n → Bool

/-- Sum of `f i` for `i : Fin k` (defined recursively from the right). -/
def sumFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

/-- Exact number of `1`-entries (edges) in `A`. -/
def countOnes {m n : Nat} (A : BinMatrix m n) : Nat :=
  sumFin (fun r => sumFin (fun c => if A r c then 1 else 0))

/-- Predicate asserting that `A` contains an all-ones `3 × 3` submatrix (a `K_{3,3}` subgraph). -/
def HasK33 {m n : Nat} (A : BinMatrix m n) : Prop :=
  ∃ (r1 r2 r3 : Fin m) (c1 c2 c3 : Fin n),
    r1.val < r2.val ∧ r2.val < r3.val ∧
    c1.val < c2.val ∧ c2.val < c3.val ∧
    A r1 c1 = true ∧ A r1 c2 = true ∧ A r1 c3 = true ∧
    A r2 c1 = true ∧ A r2 c2 = true ∧ A r2 c3 = true ∧
    A r3 c1 = true ∧ A r3 c2 = true ∧ A r3 c3 = true

/-- `A` is `K_{3,3}`-free iff it contains no all-ones `3 × 3` submatrix. -/
def IsK33Free {m n : Nat} (A : BinMatrix m n) : Prop := ¬ HasK33 A

/-- The Zarankiewicz lower bound `Z(m, n, 3, 3) ≥ k`: there exists a `K_{3,3}`-free `m × n`
binary matrix with exactly `k` ones. -/
def ZarankiewiczLowerBound (m n k : Nat) : Prop :=
  ∃ A : BinMatrix m n, countOnes A = k ∧ IsK33Free A

/-! ## Bitmask Representation & Fast Kernel-Sound Checker -/

/-- Construct a `BinMatrix m n` from a list of `Nat` row bitmasks. -/
def matrixOfMasks (m n : Nat) (rows : List Nat) : BinMatrix m n :=
  fun r c => (rows.getD r.val 0).testBit c.val

/-- Count the number of set bits of `x` in bit positions `0, ..., k - 1`. -/
def countBitsBelow (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsBelow x k + (if x.testBit k then 1 else 0)

/-- Sum of `countBitsBelow` over the first `k` masks in `rows`. -/
def countOnesPrefix (n : Nat) (rows : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countOnesPrefix n rows k + countBitsBelow (rows.getD k 0) n

/-- Check that every triple of rows in `rows` has at most 2 common set bits below `n`. -/
def checkMaskPair (a b : Nat) (n : Nat) : List Nat → Bool
  | [] => true
  | c :: rest => decide (countBitsBelow (a &&& b &&& c) n ≤ 2) && checkMaskPair a b n rest

def checkMaskOne (a : Nat) (n : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => checkMaskPair a b n rest && checkMaskOne a n rest

def checkAllMasks (n : Nat) : List Nat → Bool
  | [] => true
  | a :: rest => checkMaskOne a n rest && checkAllMasks n rest

/-! ## Soundness Proofs -/

theorem countBitsBelow_ge_one {x k c1 : Nat} (hc1 : c1 < k) (hb1 : x.testBit c1 = true) :
    1 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c1 = k
    · subst h; rw [hb1]; simp
    · have hc1' : c1 < k := by omega
      have := ih hc1'
      omega

theorem countBitsBelow_ge_two {x k c1 c2 : Nat}
    (hc12 : c1 < c2) (hc2 : c2 < k)
    (hb1 : x.testBit c1 = true) (hb2 : x.testBit c2 = true) :
    2 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c2 = k
    · subst h
      rw [hb2]; simp
      exact countBitsBelow_ge_one hc12 hb1
    · have hc2' : c2 < k := by omega
      have := ih hc2'
      omega

theorem countBitsBelow_ge_three {x k c1 c2 c3 : Nat}
    (hc12 : c1 < c2) (hc23 : c2 < c3) (hc3 : c3 < k)
    (hb1 : x.testBit c1 = true) (hb2 : x.testBit c2 = true) (hb3 : x.testBit c3 = true) :
    3 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c3 = k
    · subst h
      rw [hb3]; simp
      exact countBitsBelow_ge_two hc12 hc23 hb1 hb2
    · have hc3' : c3 < k := by omega
      have := ih hc3'
      omega

theorem checkMaskPair_sound {a b n : Nat} {L : List Nat}
    (h : checkMaskPair a b n L = true) {i : Nat} (hi : i < L.length) :
    countBitsBelow (a &&& b &&& L.getD i 0) n ≤ 2 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons c rest ih =>
    unfold checkMaskPair at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      exact of_decide_eq_true h.1
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih h.2 (by simpa using hi)

theorem checkMaskOne_sound {a n : Nat} {L : List Nat}
    (h : checkMaskOne a n L = true) {i j : Nat} (hij : i < j) (hj : j < L.length) :
    countBitsBelow (a &&& L.getD i 0 &&& L.getD j 0) n ≤ 2 := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons b rest ih =>
    unfold checkMaskOne at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact checkMaskPair_sound h.1 (by simpa using hj)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact ih h.2 (by omega) (by simpa using hj)

theorem checkAllMasks_sound {n : Nat} {L : List Nat}
    (h : checkAllMasks n L = true) {i j k : Nat}
    (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    countBitsBelow (L.getD i 0 &&& L.getD j 0 &&& L.getD k 0) n ≤ 2 := by
  induction L generalizing i j k with
  | nil => simp at hk
  | cons a rest ih =>
    unfold checkAllMasks at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact checkMaskOne_sound h.1 (by omega) (by simpa using hk)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.getD_cons_succ]
          exact ih h.2 (by omega) (by omega) (by simpa using hk)

/-- Soundness of `checkAllMasks`: if it returns `true`, the corresponding binary matrix is `K_{3,3}`-free. -/
theorem isK33Free_of_checkAllMasks {m n : Nat} {rows : List Nat}
    (hlen : rows.length = m) (hchk : checkAllMasks n rows = true) :
    IsK33Free (matrixOfMasks m n rows) := by
  intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
         h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  have hle : countBitsBelow (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0) n ≤ 2 :=
    checkAllMasks_sound hchk hr12 hr23 (by omega)
  have hb1 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c1.val = true := by
    rw [Nat.testBit_and, Nat.testBit_and]
    change (matrixOfMasks m n rows r1 c1 && matrixOfMasks m n rows r2 c1 && matrixOfMasks m n rows r3 c1) = true
    rw [h11, h21, h31]; rfl
  have hb2 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c2.val = true := by
    rw [Nat.testBit_and, Nat.testBit_and]
    change (matrixOfMasks m n rows r1 c2 && matrixOfMasks m n rows r2 c2 && matrixOfMasks m n rows r3 c2) = true
    rw [h12, h22, h32]; rfl
  have hb3 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c3.val = true := by
    rw [Nat.testBit_and, Nat.testBit_and]
    change (matrixOfMasks m n rows r1 c3 && matrixOfMasks m n rows r2 c3 && matrixOfMasks m n rows r3 c3) = true
    rw [h13, h23, h33]; rfl
  have hge : 3 ≤ countBitsBelow (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0) n :=
    countBitsBelow_ge_three hc12 hc23 c3.isLt hb1 hb2 hb3
  omega

theorem sumFin_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add {t : Nat} (f g : Fin t → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold sumFin
    simp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_zero {t : Nat} : sumFin (fun _ : Fin t => 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold sumFin
    simp only
    rw [ih]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun r : Fin m => sumFin (fun c : Fin n => f r c)) =
    sumFin (fun c : Fin n => sumFin (fun r : Fin m => f r c)) := by
  induction n with
  | zero =>
    change sumFin (fun _ : Fin m => 0) = 0
    exact sumFin_zero
  | succ n ih =>
    have hstep : ∀ r : Fin m,
        sumFin (fun c : Fin (n + 1) => f r c) =
        sumFin (fun c : Fin n => f r c.castSucc) + f r (Fin.last n) := fun _ => rfl
    rw [sumFin_congr hstep, sumFin_add, ih (fun r c => f r c.castSucc)]
    rfl

theorem sumFin_testBit_eq_countBitsBelow (x n : Nat) :
    sumFin (fun c : Fin n => if x.testBit c.val then 1 else 0) = countBitsBelow x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin countBitsBelow
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

theorem countOnes_matrixOfMasks (m n : Nat) (rows : List Nat) :
    countOnes (matrixOfMasks m n rows) = countOnesPrefix n rows m := by
  unfold countOnes
  have hrow : ∀ r : Fin m,
      sumFin (fun c : Fin n => if matrixOfMasks m n rows r c then 1 else 0) =
      countBitsBelow (rows.getD r.val 0) n := fun r =>
    sumFin_testBit_eq_countBitsBelow (rows.getD r.val 0) n
  rw [sumFin_congr hrow]
  clear hrow
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin countOnesPrefix
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Master Certificate Theorem: any witness list `rows` of length `m` whose bitmasks pass
`countOnesPrefix n rows m = k` and `checkAllMasks n rows = true` proves `ZarankiewiczLowerBound m n k`. -/
theorem zarankiewicz_lower_bound_of_masks {m n k : Nat} (rows : List Nat)
    (hlen : rows.length = m)
    (hcnt : countOnesPrefix n rows m = k)
    (hchk : checkAllMasks n rows = true) :
    ZarankiewiczLowerBound m n k := by
  refine ⟨matrixOfMasks m n rows, ?_, isK33Free_of_checkAllMasks hlen hchk⟩
  rw [countOnes_matrixOfMasks, hcnt]

/-! ## General Structural Theorems in Extremal Graph Theory -/

/-- Monotonicity: adding an empty column preserves `K_{3,3}`-freeness and edge count. -/
theorem zarankiewicz_monotone_col {m n k : Nat} (h : ZarankiewiczLowerBound m n k) :
    ZarankiewiczLowerBound m (n + 1) k := by
  obtain ⟨A, hcnt, hfree⟩ := h
  let A' : BinMatrix m (n + 1) := fun r c =>
    if hc : c.val < n then A r ⟨c.val, hc⟩ else false
  refine ⟨A', ?_, ?_⟩
  · unfold countOnes at hcnt ⊢
    rw [← hcnt]
    apply sumFin_congr
    intro r
    change sumFin (fun c : Fin n => if A' r c.castSucc then 1 else 0) +
           (if A' r (Fin.last n) then 1 else 0) =
           sumFin (fun c : Fin n => if A r c then 1 else 0)
    have hlast : A' r (Fin.last n) = false := by simp [A']
    rw [hlast]
    have hsub : sumFin (fun c : Fin n => if A' r c.castSucc then 1 else 0) =
                sumFin (fun c : Fin n => if A r c then 1 else 0) := by
      apply sumFin_congr; intro c; simp [A', c.isLt]
    rw [hsub]; simp
  · intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
           h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hc3lt : c3.val < n := by
      by_cases hlt : c3.val < n
      · exact hlt
      · simp [A', hlt] at h13
    have hc2lt : c2.val < n := by omega
    have hc1lt : c1.val < n := by omega
    apply hfree
    exact ⟨r1, r2, r3, ⟨c1.val, hc1lt⟩, ⟨c2.val, hc2lt⟩, ⟨c3.val, hc3lt⟩,
           hr12, hr23, hc12, hc23,
           by simpa [A', hc1lt] using h11,
           by simpa [A', hc2lt] using h12,
           by simpa [A', hc3lt] using h13,
           by simpa [A', hc1lt] using h21,
           by simpa [A', hc2lt] using h22,
           by simpa [A', hc3lt] using h23,
           by simpa [A', hc1lt] using h31,
           by simpa [A', hc2lt] using h32,
           by simpa [A', hc3lt] using h33⟩

/-- Two-One Extension Lemma: if `2 ≤ m`, then `Z(m, n, 3, 3) ≥ k → Z(m, n + 1, 3, 3) ≥ k + 2`. -/
theorem zarankiewicz_two_one_col {m n k : Nat} (hm : 2 ≤ m) (h : ZarankiewiczLowerBound m n k) :
    ZarankiewiczLowerBound m (n + 1) (k + 2) := by
  obtain ⟨A, hcnt, hfree⟩ := h
  let A' : BinMatrix m (n + 1) := fun r c =>
    if hc : c.val < n then A r ⟨c.val, hc⟩ else decide (r.val < 2)
  refine ⟨A', ?_, ?_⟩
  · have hrow : ∀ r : Fin m,
        sumFin (fun c : Fin (n + 1) => if A' r c then 1 else 0) =
        sumFin (fun c : Fin n => if A r c then 1 else 0) + (if r.val < 2 then 1 else 0) := by
      intro r
      change sumFin (fun c : Fin n => if A' r c.castSucc then 1 else 0) +
             (if A' r (Fin.last n) then 1 else 0) =
             sumFin (fun c : Fin n => if A r c then 1 else 0) + (if r.val < 2 then 1 else 0)
      have hsub : sumFin (fun c : Fin n => if A' r c.castSucc then 1 else 0) =
                  sumFin (fun c : Fin n => if A r c then 1 else 0) := by
        apply sumFin_congr; intro c; simp [A', c.isLt]
      rw [hsub]
      simp [A']
    have htwo : ∀ {t : Nat}, 2 ≤ t → sumFin (fun r : Fin t => if r.val < 2 then 1 else 0) = 2 := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero => omega
        | succ t' =>
          cases t' with
          | zero => rfl
          | succ t'' =>
            change sumFin (fun r : Fin (t'' + 2) => if r.val < 2 then 1 else 0) +
                   (if t'' + 2 < 2 then 1 else 0) = 2
            rw [ih (by omega)]
            have hnot : ¬ (t'' + 2 < 2) := by omega
            simp [hnot]
    unfold countOnes at hcnt ⊢
    rw [sumFin_congr hrow, sumFin_add, hcnt, htwo hm]
  · intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
           h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hc3lt : c3.val < n := by
      by_cases hlt : c3.val < n
      · exact hlt
      · have h3 : r3.val < 2 := by simpa [A', hlt] using h33
        omega
    have hc2lt : c2.val < n := by omega
    have hc1lt : c1.val < n := by omega
    apply hfree
    exact ⟨r1, r2, r3, ⟨c1.val, hc1lt⟩, ⟨c2.val, hc2lt⟩, ⟨c3.val, hc3lt⟩,
           hr12, hr23, hc12, hc23,
           by simpa [A', hc1lt] using h11,
           by simpa [A', hc2lt] using h12,
           by simpa [A', hc3lt] using h13,
           by simpa [A', hc1lt] using h21,
           by simpa [A', hc2lt] using h22,
           by simpa [A', hc3lt] using h23,
           by simpa [A', hc1lt] using h31,
           by simpa [A', hc2lt] using h32,
           by simpa [A', hc3lt] using h33⟩

/-- Symmetry: transposing a `K_{3,3}`-free `m × n` matrix yields a `K_{3,3}`-free `n × m` matrix
with the exact same number of ones (`Z(m, n, 3, 3) ≥ k → Z(n, m, 3, 3) ≥ k`). -/
theorem zarankiewicz_symm {m n k : Nat} (h : ZarankiewiczLowerBound m n k) :
    ZarankiewiczLowerBound n m k := by
  obtain ⟨A, hcnt, hfree⟩ := h
  let AT : BinMatrix n m := fun c r => A r c
  refine ⟨AT, ?_, ?_⟩
  · unfold countOnes at hcnt ⊢
    rw [← hcnt]
    exact (sumFin_comm (fun r c => if A r c then 1 else 0)).symm
  · intro ⟨c1, c2, c3, r1, r2, r3, hc12, hc23, hr12, hr23,
           h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    exact hfree ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
                 h11, h21, h31, h12, h22, h32, h13, h23, h33⟩

end Zarankiewicz


namespace Zarankiewicz.OnlineDemo
open Zarankiewicz


/-- Row bitmasks for the `12 × 17` `K_{3,3}`-free witness with `103` ones:
  -- row  0: 01011110100111000
  -- row  1: 10000101001101101
  -- row  2: 10011000011010101
  -- row  3: 00110000101111011
  -- row  4: 01101101010110111
  -- row  5: 00101011111100000
  -- row  6: 11011001100000011
  -- row  7: 11110011000010100
  -- row  8: 11100100110001001
  -- row  9: 00111110001001110
  -- row 10: 10000111111010010
  -- row 11: 11000010010101110
-/
def masks_12_17 : List Nat := [14714, 93345, 87577, 113932, 121526, 4052, 98715, 20687, 74535, 58492, 38881, 59971]

/-- Machine-checked kernel proof that `Z(12, 17, 3, 3) ≥ 103`. -/
theorem zarankiewicz_12_17_ge_103 : ZarankiewiczLowerBound 12 17 103 :=
  zarankiewicz_lower_bound_of_masks masks_12_17 rfl rfl rfl




/-- Row bitmasks for the `15 × 22` `K_{3,3}`-free witness with `150` ones:
  -- row  0: 1111010101010000000101
  -- row  1: 1010000010110100111100
  -- row  2: 0001110010010111100001
  -- row  3: 0110111000000001110100
  -- row  4: 0011001110100110000111
  -- row  5: 0001110001100010011110
  -- row  6: 1010101001101010100001
  -- row  7: 0101011100101100110000
  -- row  8: 1011011010001001001010
  -- row  9: 1110100100000111010010
  -- row 10: 0100101110011010001100
  -- row 11: 0100000111100001101011
  -- row 12: 1100110000111100000010
  -- row 13: 0000001001011101010111
  -- row 14: 1001000101011011111000
-/
def masks_15_22 : List Nat := [2624175, 994565, 2222392, 753782, 3696076, 1984056, 2184789, 210154, 1347949, 1237143, 809426, 3508098, 1063987, 3848768, 514697]

/-- Machine-checked kernel proof that `Z(15, 22, 3, 3) ≥ 150`. -/
theorem zarankiewicz_15_22_ge_150 : ZarankiewiczLowerBound 15 22 150 :=
  zarankiewicz_lower_bound_of_masks masks_15_22 rfl rfl rfl




/-- Row bitmasks for the `16 × 22` `K_{3,3}`-free witness with `158` ones:
  -- row  0: 1000010101100001111100
  -- row  1: 0110101100101000100110
  -- row  2: 1100110000011100011010
  -- row  3: 0010011110010110010100
  -- row  4: 1010101011000011001010
  -- row  5: 0111011001001001010001
  -- row  6: 1011001000110100101001
  -- row  7: 1101000110001010001101
  -- row  8: 0001100101010101000111
  -- row  9: 0001110010100010110011
  -- row 10: 1100101000010011110001
  -- row 11: 1111010100000001000010
  -- row 12: 0011000111011000111000
  -- row 13: 1010110010101100000101
  -- row 14: 0101001001100110001110
  -- row 15: 0100000011111111100000
-/
def masks_16_22 : List Nat := [1017505, 1643734, 1456179, 682468, 1360725, 2265710, 2436173, 2904459, 3713688, 3360056, 2345043, 1081519, 465804, 2635061, 1861194, 130818]

/-- Machine-checked kernel proof that `Z(16, 22, 3, 3) ≥ 158`. -/
theorem zarankiewicz_16_22_ge_158 : ZarankiewiczLowerBound 16 22 158 :=
  zarankiewicz_lower_bound_of_masks masks_16_22 rfl rfl rfl


#print axioms zarankiewicz_12_17_ge_103
#print axioms zarankiewicz_15_22_ge_150
#print axioms zarankiewicz_16_22_ge_158
end Zarankiewicz.OnlineDemo
