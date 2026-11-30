/-!
# Standalone Pure Lean 4 Proof: Z(15, 22, 3, 3) >= 150
Zero imports, zero `sorry`, zero `native_decide`.
-/
namespace Z15_22

abbrev BinMatrix (m n : Nat) := Fin m → Fin n → Bool

def sumFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

def countOnes {m n : Nat} (A : BinMatrix m n) : Nat :=
  sumFin (fun r => sumFin (fun c => if A r c then 1 else 0))

def HasK33 {m n : Nat} (A : BinMatrix m n) : Prop :=
  ∃ (r1 r2 r3 : Fin m) (c1 c2 c3 : Fin n),
    r1.val < r2.val ∧ r2.val < r3.val ∧ c1.val < c2.val ∧ c2.val < c3.val ∧
    A r1 c1 = true ∧ A r1 c2 = true ∧ A r1 c3 = true ∧
    A r2 c1 = true ∧ A r2 c2 = true ∧ A r2 c3 = true ∧
    A r3 c1 = true ∧ A r3 c2 = true ∧ A r3 c3 = true

def ZarankiewiczLowerBound (m n k : Nat) : Prop :=
  ∃ A : BinMatrix m n, countOnes A = k ∧ ¬ HasK33 A

def matrixOfMasks (m n : Nat) (rows : List Nat) : BinMatrix m n :=
  fun r c => (rows.getD r.val 0).testBit c.val

def countBitsBelow (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsBelow x k + (if x.testBit k then 1 else 0)

def countOnesPrefix (n : Nat) (rows : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countOnesPrefix n rows k + countBitsBelow (rows.getD k 0) n

def checkMaskPair (a b n : Nat) : List Nat → Bool
  | [] => true
  | c :: rest => decide (countBitsBelow (a &&& b &&& c) n ≤ 2) && checkMaskPair a b n rest

def checkMaskOne (a n : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => checkMaskPair a b n rest && checkMaskOne a n rest

def checkAllMasks (n : Nat) : List Nat → Bool
  | [] => true
  | a :: rest => checkMaskOne a n rest && checkAllMasks n rest

theorem cbb_ge1 {x k c1 : Nat} (h1 : c1 < k) (b1 : x.testBit c1 = true) : 1 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c1 = k
    · subst h; rw [b1]; simp
    · have := ih (by omega); omega

theorem cbb_ge2 {x k c1 c2 : Nat} (h12 : c1 < c2) (h2 : c2 < k)
    (b1 : x.testBit c1 = true) (b2 : x.testBit c2 = true) : 2 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c2 = k
    · subst h; rw [b2]; simp; exact cbb_ge1 h12 b1
    · have := ih (by omega); omega

theorem cbb_ge3 {x k c1 c2 c3 : Nat} (h12 : c1 < c2) (h23 : c2 < c3) (h3 : c3 < k)
    (b1 : x.testBit c1 = true) (b2 : x.testBit c2 = true) (b3 : x.testBit c3 = true) :
    3 ≤ countBitsBelow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBitsBelow
    by_cases h : c3 = k
    · subst h; rw [b3]; simp; exact cbb_ge2 h12 h23 b1 b2
    · have := ih (by omega); omega

theorem cmp_ok {a b n : Nat} {L : List Nat} (h : checkMaskPair a b n L = true) {i : Nat} (hi : i < L.length) :
    countBitsBelow (a &&& b &&& L.getD i 0) n ≤ 2 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons c r ih =>
    unfold checkMaskPair at h; rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact of_decide_eq_true h.1
    | succ i' => exact ih h.2 (by simpa using hi)

theorem cmo_ok {a n : Nat} {L : List Nat} (h : checkMaskOne a n L = true) {i j : Nat}
    (hij : i < j) (hj : j < L.length) : countBitsBelow (a &&& L.getD i 0 &&& L.getD j 0) n ≤ 2 := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons b r ih =>
    unfold checkMaskOne at h; rw [Bool.and_eq_true] at h
    cases i with
    | zero => cases j with | zero => omega | succ j' => exact cmp_ok h.1 (by simpa using hj)
    | succ i' => cases j with | zero => omega | succ j' => exact ih h.2 (by omega) (by simpa using hj)

theorem cam_ok {n : Nat} {L : List Nat} (h : checkAllMasks n L = true) {i j k : Nat}
    (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    countBitsBelow (L.getD i 0 &&& L.getD j 0 &&& L.getD k 0) n ≤ 2 := by
  induction L generalizing i j k with
  | nil => simp at hk
  | cons a r ih =>
    unfold checkAllMasks at h; rw [Bool.and_eq_true] at h
    cases i with
    | zero => cases j with | zero => omega | succ j' => cases k with
      | zero => omega | succ k' => exact cmo_ok h.1 (by omega) (by simpa using hk)
    | succ i' => cases j with | zero => omega | succ j' => cases k with
      | zero => omega | succ k' => exact ih h.2 (by omega) (by omega) (by simpa using hk)

theorem sumFin_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  induction k with | zero => rfl | succ k ih => unfold sumFin; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_bits (x n : Nat) :
    sumFin (fun c : Fin n => if x.testBit c.val then 1 else 0) = countBitsBelow x n := by
  induction n with | zero => rfl | succ n ih => unfold sumFin countBitsBelow; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]

theorem lb_of_masks {m n k : Nat} (rows : List Nat) (hl : rows.length = m)
    (hc : countOnesPrefix n rows m = k) (hk : checkAllMasks n rows = true) :
    ZarankiewiczLowerBound m n k := by
  refine ⟨matrixOfMasks m n rows, ?_, ?_⟩
  · unfold countOnes matrixOfMasks
    rw [sumFin_congr (fun r : Fin m => sumFin_bits (rows.getD r.val 0) n)]
    rw [← hc]; clear hl hc hk
    induction m with | zero => rfl | succ m ih => unfold sumFin countOnesPrefix; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
  · intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hle := cam_ok hk hr12 hr23 (by omega)
    have hb1 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c1.val = true := by
      rw [Nat.testBit_and, Nat.testBit_and]; change (matrixOfMasks m n rows r1 c1 && matrixOfMasks m n rows r2 c1 && matrixOfMasks m n rows r3 c1) = true; rw [h11, h21, h31]; rfl
    have hb2 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c2.val = true := by
      rw [Nat.testBit_and, Nat.testBit_and]; change (matrixOfMasks m n rows r1 c2 && matrixOfMasks m n rows r2 c2 && matrixOfMasks m n rows r3 c2) = true; rw [h12, h22, h32]; rfl
    have hb3 : (rows.getD r1.val 0 &&& rows.getD r2.val 0 &&& rows.getD r3.val 0).testBit c3.val = true := by
      rw [Nat.testBit_and, Nat.testBit_and]; change (matrixOfMasks m n rows r1 c3 && matrixOfMasks m n rows r2 c3 && matrixOfMasks m n rows r3 c3) = true; rw [h13, h23, h33]; rfl
    have hge := cbb_ge3 hc12 hc23 c3.isLt hb1 hb2 hb3
    omega

-- Explicit 15 x 22 K_{3,3}-free witness with 150 ones (+7 over BNL 2026 baseline)
def masks_15_22 : List Nat := [2624175, 994565, 2222392, 753782, 3696076, 1984056, 2184789, 210154, 1347949, 1237143, 809426, 3508098, 1063987, 3848768, 514697]

theorem zarankiewicz_15_22_ge_150 : ZarankiewiczLowerBound 15 22 150 :=
  lb_of_masks masks_15_22 rfl rfl rfl

#print axioms zarankiewicz_15_22_ge_150
end Z15_22
