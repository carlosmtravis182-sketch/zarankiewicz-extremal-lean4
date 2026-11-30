import ZarankiewiczUpper

/-!
# Exact Combinatorial & Certified Branch-and-Bound Upper Bounds for `Z(a, b, 2, 3)` (Pure Lean 4)

Zero external dependencies (pure Lean 4 `Init` only — no Mathlib, no `native_decide`, no `sorry`).
-/

namespace Zarankiewicz

/-! ## Helper Lemmas on `countP`, `sumFin`, and `K_{2,3}`-Free Row Intersections -/

def commonCols {m n : Nat} (A : BinMatrix m n) (r1 r2 : Fin m) : Nat :=
  countP (fun c : Fin n => A r1 c && A r2 c)

theorem commonCols_le_two {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A)
    {r1 r2 : Fin m} (hne : r1.val ≠ r2.val) :
    commonCols A r1 r2 ≤ 2 := by
  apply Nat.le_of_not_lt; intro hgt
  unfold commonCols at hgt
  obtain ⟨c1, c2, c3, hc12, hc23, h1, h2, h3⟩ :=
    exists_three_true (by omega : 3 ≤ countP (fun c => A r1 c && A r2 c))
  rw [Bool.and_eq_true] at h1 h2 h3
  by_cases hlt : r1.val < r2.val
  · exact hf ⟨r1, r2, c1, c2, c3, hlt, hc12, hc23, h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩
  · have hgt' : r2.val < r1.val := by omega
    exact hf ⟨r2, r1, c1, c2, c3, hgt', hc12, hc23, h1.2, h2.2, h3.2, h1.1, h2.1, h3.1⟩

theorem countP_le_of_imp {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) : countP p ≤ countP q := by
  unfold countP
  apply sumFin_le_sumFin; intro i
  cases hp : p i
  · simp
  · rw [h i hp]; simp

theorem countP_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countP p = countP q := by
  unfold countP; apply sumFin_congr; intro i; rw [h i]

private theorem bool_split_and (a b : Bool) :
    (if (a && b) then 1 else 0) + (if (a && !b) then 1 else 0) = if a then 1 else 0 := by
  cases a <;> cases b <;> rfl

private theorem bool_or_add_and (a b : Bool) :
    (if (a || b) then 1 else 0) + (if (a && b) then 1 else 0) =
    (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private theorem bool_or3_and_le (a b c d : Bool) :
    (if ((a || b || c) && d) then 1 else 0) ≤
    (if (a && d) then 1 else 0) + (if (b && d) then 1 else 0) + (if (c && d) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem bool_inc3_le (g a b c : Bool) :
    (if (g && a) then 1 else 0) + (if (g && b) then 1 else 0) + (if (g && c) then 1 else 0) ≤
    (if g then 1 else 0) + (if (g && a && b) then 1 else 0) +
    (if (g && a && c) then 1 else 0) + (if (g && b && c) then 1 else 0) := by
  cases g <;> cases a <;> cases b <;> cases c <;> decide

theorem countP_split_and {n : Nat} (p q : Fin n → Bool) :
    countP (fun i => p i && q i) + countP (fun i => p i && !(q i)) = countP p := by
  unfold countP; rw [← sumFin_add]; apply sumFin_congr; intro i
  exact bool_split_and (p i) (q i)

theorem countP_or_add_and {n : Nat} (p q : Fin n → Bool) :
    countP (fun i => p i || q i) + countP (fun i => p i && q i) = countP p + countP q := by
  unfold countP; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro i
  exact bool_or_add_and (p i) (q i)

theorem countP_or_disjoint {n : Nat} {p q : Fin n → Bool}
    (hdisj : ∀ i, p i = true → q i = false) :
    countP (fun i => p i || q i) = countP p + countP q := by
  have hzero : countP (fun i => p i && q i) = 0 := by
    unfold countP
    calc sumFin (fun i => if (p i && q i) then 1 else 0)
        = sumFin (fun _ : Fin n => 0) := by
          apply sumFin_congr; intro i
          cases hp : p i
          · rfl
          · rw [hdisj i hp]; rfl
      _ = 0 := sumFin_zero
  have h := countP_or_add_and p q
  omega

theorem countP_or3_and_le {n : Nat} (p1 p2 p3 q : Fin n → Bool) :
    countP (fun i => (p1 i || p2 i || p3 i) && q i) ≤
    countP (fun i => p1 i && q i) + countP (fun i => p2 i && q i) + countP (fun i => p3 i && q i) := by
  unfold countP
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_le_sumFin; intro i
  exact bool_or3_and_le (p1 i) (p2 i) (p3 i) (q i)

theorem eq_false_of_countP_eq_zero {n : Nat} {p : Fin n → Bool}
    (hz : countP p = 0) (i : Fin n) : p i = false := by
  cases hp : p i
  · rfl
  · have hsp := sumFin_split (fun j : Fin n => if p j then 1 else 0) i
    unfold countP at hz; rw [hp] at hsp; simp at hsp; omega

theorem exists_one_true {n : Nat} {p : Fin n → Bool} (h : 1 ≤ countP p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => simp [countP, sumFin] at h
  | succ n ih =>
    by_cases hlast : p (Fin.last n) = true
    · exact ⟨Fin.last n, hlast⟩
    · have hf : p (Fin.last n) = false := by cases hx : p (Fin.last n) <;> simp_all
      have h1 := countP_succ_false p hf
      rw [h1] at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j.castSucc, hj⟩

theorem countP_and_ne {n : Nat} (p : Fin n → Bool) (i0 : Fin n) :
    countP (fun i => p i && decide (i.val ≠ i0.val)) + (if p i0 then 1 else 0) = countP p := by
  have hsp := sumFin_split (fun i : Fin n => if p i then 1 else 0) i0
  unfold countP
  have heq : sumFin (fun i : Fin n => if (p i && decide (i.val ≠ i0.val)) then 1 else 0) =
             sumFin (fun i : Fin n => if decide (i.val ≠ i0.val) then (if p i then 1 else 0) else 0) := by
    apply sumFin_congr; intro i
    cases h : decide (i.val ≠ i0.val) <;> simp
  rw [heq]; omega

theorem countP_and_ne_true {n : Nat} {p : Fin n → Bool} {i0 : Fin n} (h : p i0 = true) :
    countP (fun i => p i && decide (i.val ≠ i0.val)) + 1 = countP p := by
  have := countP_and_ne p i0
  rw [h] at this; simpa using this

theorem imp_of_countP_eq {n : Nat} {p q : Fin n → Bool}
    (himp : ∀ i, p i = true → q i = true) (heq : countP p = countP q) :
    ∀ i, q i = true → p i = true := by
  intro i hq
  have hsp := countP_split_and q p
  have hand : countP (fun j => q j && p j) = countP p := by
    apply countP_congr; intro j
    cases hp : p j
    · simp
    · simp [himp j hp]
  have hz : countP (fun j => q j && !(p j)) = 0 := by omega
  have hfi := eq_false_of_countP_eq_zero hz i
  rw [hq] at hfi
  cases hp : p i <;> simp_all

theorem countP_ge_three_of_distinct {n : Nat} {q : Fin n → Bool} {a b c : Fin n}
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val)
    (ha : q a = true) (hb : q b = true) (hc : q c = true) :
    3 ≤ countP q := by
  have s1 := countP_and_ne_true (p := q) (i0 := a) ha
  have hb' : (q b && decide (b.val ≠ a.val)) = true := by simp [hb, Ne.symm hab]
  have s2 := countP_and_ne_true (p := fun j => q j && decide (j.val ≠ a.val)) (i0 := b) hb'
  have hc' : ((q c && decide (c.val ≠ a.val)) && decide (c.val ≠ b.val)) = true := by
    simp [hc, Ne.symm hac, Ne.symm hbc]
  have s3 := countP_and_ne_true (p := fun j => (q j && decide (j.val ≠ a.val)) && decide (j.val ≠ b.val)) (i0 := c) hc'
  omega

theorem rdeg_ge_of_del_row_k23 {m n U U_del : Nat} {A : BinMatrix m n}
    (hf : IsK23Free A) (hdel : Z23UB (m - 1) n U_del)
    (hge : U + 1 ≤ countOnes A) (r0 : Fin m) :
    U + 1 ≤ U_del + rdeg A r0 := by
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun _ : Fin n => true
  have hcp_r : countP pr = m - 1 := countP_ne r0
  have hcp_c : countP pc = n := countP_true n
  let B : BinMatrix (m - 1) n :=
    fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK23Free B := by
    have hsub := isK23Free_submatrix hf pr pc
    intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_row A r0
    have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r
      by_cases hne : r.val ≠ r0.val
      · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [← sumFin_add]; apply sumFin_congr; intro c; cases A r0 c <;> simp
      · simp [pr, hne]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub := hdel B hBfree
  omega

theorem cdeg_lt_of_min_rdeg {m n dmin k U22 : Nat} {A : BinMatrix m n}
    (hf : IsK23Free A) (hrmin : ∀ r, dmin ≤ rdeg A r)
    (h22 : Z22UB k (n - 1) U22) (hlt : U22 < k * (dmin - 1)) (c0 : Fin n) :
    cdeg A c0 < k := by
  apply Nat.lt_of_not_ge; intro hge
  let pr := fun r : Fin m => A r c0
  let pc := fun c : Fin n => decide (c.val ≠ c0.val)
  have hcp_r : countP pr = cdeg A c0 := rfl
  have hcp_c : countP pc = n - 1 := countP_ne c0
  let B : BinMatrix k (n - 1) :=
    fun r c => A (embedP pr ⟨r.val, by omega⟩) (embedP pc ⟨c.val, hcp_c.symm ▸ c.isLt⟩)
  have hBfree : IsK22Free B := by
    have hsub := isK22Free_col_neighborhood hf c0
    intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22'⟩
    have hr1lt : r1.val < countP (fun r => A r c0) := by change r1.val < countP pr; omega
    have hr2lt : r2.val < countP (fun r => A r c0) := by change r2.val < countP pr; omega
    exact hsub ⟨⟨r1.val, hr1lt⟩, ⟨r2.val, hr2lt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                hr, hc, h11, h12, h21, h22'⟩
  have hrow_ge : ∀ r : Fin k, dmin - 1 ≤ sumFin (fun c : Fin (n - 1) => if B r c then 1 else 0) := by
    intro r
    let rA : Fin m := embedP pr ⟨r.val, by omega⟩
    have hrA_c0 : A rA c0 = true := embedP_spec pr ⟨r.val, by omega⟩
    have hsum_eq : sumFin (fun c : Fin (n - 1) => if B r c then 1 else 0) =
                   sumFin (fun c : Fin n => if pc c then (if A rA c then 1 else 0) else 0) := by
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      calc sumFin (fun c : Fin (n - 1) => if B r c then 1 else 0)
          = sumFin (fun c : Fin (countP pc) => if A rA (embedP pc c) then 1 else 0) := by
            apply hcast hcp_c.symm; intro x _ _; rfl
        _ = sumFin (fun c : Fin n => if pc c then (if A rA c then 1 else 0) else 0) :=
            sumFin_embedP pc (fun c => if A rA c then 1 else 0)
    rw [hsum_eq]
    have hsp := sumFin_split (fun c : Fin n => if A rA c then 1 else 0) c0
    have hpc_eq : sumFin (fun c : Fin n => if pc c then (if A rA c then 1 else 0) else 0) =
                  sumFin (fun c : Fin n => if c.val = c0.val then 0 else if A rA c then 1 else 0) := by
      apply sumFin_congr; intro c
      by_cases h : c.val = c0.val <;> simp [pc, h]
    have hdg : rdeg A rA = sumFin (fun c : Fin n => if A rA c then 1 else 0) := rfl
    have hge_r := hrmin rA
    rw [hpc_eq]; rw [hrA_c0] at hsp; simp at hsp; omega
  have hBge : k * (dmin - 1) ≤ countOnes B := sumFin_ge_const hrow_ge
  have hBub := h22 B hBfree
  omega

/-! ## Modular Proof of `Z23UB 12 12 60` and `Z23UB 13 12 64` -/

/-- Helper 1: Row degree split across `{c0, p1, p2}` and their complement `G` in `Fin 12`. -/
theorem rdeg_split_c0_p1_p2 {a : Nat} (A : BinMatrix a 12)
    (c0 p1 p2 : Fin 12) (G : Fin 12 → Bool)
    (h01 : p1.val ≠ c0.val) (h02 : p2.val ≠ c0.val) (h12 : p2.val ≠ p1.val)
    (hG_spec : ∀ c : Fin 12, G c = (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)))
    (r : Fin a) :
    rdeg A r = (if A r c0 then 1 else 0) + (if A r p1 then 1 else 0) +
               (if A r p2 then 1 else 0) + countP (fun c => G c && A r c) := by
  have h1 := countP_and_ne (fun c => A r c) c0
  have h2 := countP_and_ne (fun c => A r c && decide (c.val ≠ c0.val)) p1
  have h3 := countP_and_ne (fun c => (A r c && decide (c.val ≠ c0.val)) && decide (c.val ≠ p1.val)) p2
  have hGeq : countP (fun c => G c && A r c) =
              countP (fun c => ((A r c && decide (c.val ≠ c0.val)) && decide (c.val ≠ p1.val)) && decide (c.val ≠ p2.val)) := by
    apply countP_congr; intro c; rw [hG_spec c]
    cases A r c <;> cases decide (c.val ≠ c0.val) <;> cases decide (c.val ≠ p1.val) <;> cases decide (c.val ≠ p2.val) <;> rfl
  have hp1_s : (A r p1 && decide (p1.val ≠ c0.val)) = A r p1 := by simp [h01]
  have hp2_s : ((A r p2 && decide (p2.val ≠ c0.val)) && decide (p2.val ≠ p1.val)) = A r p2 := by simp [h02, h12]
  rw [hp1_s] at h2; rw [hp2_s] at h3
  have hrdeg_eq : countP (fun c => A r c) = rdeg A r := rfl
  omega

/-- Helper 2: Given the `D(11, 4, 2) = 6` grid certificate `(c0, p1, p2, G)`, deduce `a ≤ 12`
and `(∃ r, 6 ≤ rdeg A r) → a ≤ 11`. -/
theorem k23_col6_count_bound {a : Nat} {A : BinMatrix a 12}
    (hf : IsK23Free A) (hrmin : ∀ r : Fin a, 5 ≤ rdeg A r)
    (c0 p1 p2 : Fin 12) (G : Fin 12 → Bool)
    (hc0 : cdeg A c0 = 6)
    (h01 : p1.val ≠ c0.val) (h02 : p2.val ≠ c0.val) (h12 : p2.val ≠ p1.val)
    (hG_spec : ∀ c : Fin 12, G c = (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)))
    (hG_cnt : countP G = 9)
    (hC0_deg5 : ∀ r : Fin a, A r c0 = true → rdeg A r = 5)
    (hp1_G_le3 : ∀ r : Fin a, A r c0 = false → A r p1 = true → countP (fun c => G c && A r c) ≤ 3)
    (hp2_G_le3 : ∀ r : Fin a, A r c0 = false → A r p2 = true → countP (fun c => G c && A r c) ≤ 3) :
    (a ≤ 12) ∧ ((∃ r : Fin a, 6 ≤ rdeg A r) → a ≤ 11) := by
  have hrdeg_split := rdeg_split_c0_p1_p2 A c0 p1 p2 G h01 h02 h12 hG_spec
  let inC0 : Fin a → Bool := fun r => A r c0
  let inT3 : Fin a → Bool := fun r => !(A r c0) && A r p1 && A r p2
  let inT4 : Fin a → Bool := fun r => !(A r c0) && !(A r p1) && !(A r p2)
  have hpart : countP inC0 + countP inT3 + countP inT4 = a := by
    calc countP inC0 + countP inT3 + countP inT4
        = countP (fun _ : Fin a => true) := by
          unfold countP; rw [← sumFin_add, ← sumFin_add]
          apply sumFin_congr; intro r; simp only
          have hd := hrdeg_split r; have hge5 := hrmin r
          cases hc0' : A r c0
          · cases hp1' : A r p1
            · cases hp2' : A r p2
              · simp [inC0, inT3, inT4, hc0', hp1', hp2']
              · exfalso; have := hp2_G_le3 r hc0' hp2'; rw [hc0', hp1', hp2'] at hd; simp at hd; omega
            · cases hp2' : A r p2
              · exfalso; have := hp1_G_le3 r hc0' hp1'; rw [hc0', hp1', hp2'] at hd; simp at hd; omega
              · simp [inC0, inT3, inT4, hc0', hp1', hp2']
          · simp [inC0, inT3, inT4, hc0']
      _ = a := countP_true a
  have hT3_deg5 : ∀ r : Fin a, inT3 r = true → rdeg A r = 5 ∧ countP (fun c => G c && A r c) = 3 := by
    intro r hr
    simp only [inT3, Bool.and_eq_true, Bool.not_eq_true'] at hr
    have hd := hrdeg_split r; have hge5 := hrmin r
    have hle3 := hp1_G_le3 r hr.1.1 hr.1.2
    rw [hr.1.1, hr.1.2, hr.2] at hd; simp at hd; omega
  have hT3_le3 : countP inT3 ≤ 3 := by
    have hcol_le1 : ∀ c : Fin 12, G c = true → countP (fun r : Fin a => inT3 r && A r c) ≤ 1 := by
      intro c hc
      apply Nat.le_of_not_lt; intro hgt
      obtain ⟨r1, r2, hr12, h1, h2⟩ := exists_two_true (by omega : 2 ≤ countP (fun r => inT3 r && A r c))
      simp only [inT3, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      have hcomm := commonCols_le_two hf (by omega : r1.val ≠ r2.val)
      have hGs : (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)) = true :=
        (hG_spec c).symm.trans hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hGs
      have hc_le : 3 ≤ commonCols A r1 r2 :=
        countP_ge_three_of_distinct (Ne.symm h12) (Ne.symm hGs.1.2) (Ne.symm hGs.2)
          (by simp [h1.1.1.2, h2.1.1.2]) (by simp [h1.1.2, h2.1.2]) (by simp [h1.2, h2.2])
      omega
    have hdbl : 3 * countP inT3 ≤ 9 := by
      calc 3 * countP inT3
          = sumFin (fun r : Fin a => 3 * (if inT3 r then 1 else 0)) := by unfold countP; rw [← sumFin_mul_left]
        _ = sumFin (fun r : Fin a => sumFin (fun c : Fin 12 => if inT3 r && G c && A r c then 1 else 0)) := by
            apply sumFin_congr; intro r
            cases hr : inT3 r
            · simp [sumFin_zero]
            · have h3 := (hT3_deg5 r hr).2
              simp only [ite_true, Nat.mul_one, Bool.true_and]
              exact h3.symm
        _ = sumFin (fun c : Fin 12 => sumFin (fun r : Fin a => if inT3 r && G c && A r c then 1 else 0)) :=
            sumFin_comm _
        _ ≤ sumFin (fun c : Fin 12 => if G c then 1 else 0) := by
            apply sumFin_le_sumFin; intro c
            cases hg : G c
            · simp [sumFin_zero]
            · simp only [ite_true]
              have hle := hcol_le1 c hg
              have hEq : sumFin (fun r : Fin a => if inT3 r && true && A r c then 1 else 0) =
                         countP (fun r : Fin a => inT3 r && A r c) := by
                unfold countP; apply sumFin_congr; intro r; rw [Bool.and_true]
              omega
        _ = 9 := hG_cnt
    omega
  have hT4_inG : ∀ r : Fin a, inT4 r = true → countP (fun c => G c && A r c) = rdeg A r := by
    intro r hr
    simp only [inT4, Bool.and_eq_true, Bool.not_eq_true'] at hr
    have hd := hrdeg_split r
    rw [hr.1.1, hr.1.2, hr.2] at hd; simp at hd; omega
  have hT4_le3 : countP inT4 ≤ 3 := by
    have hcol_le2 : ∀ c0' : Fin 12, G c0' = true → countP (fun r : Fin a => inT4 r && A r c0') ≤ 2 := by
      intro c0' hc0'
      apply Nat.le_of_not_lt; intro hgt
      obtain ⟨r1, r2, r3, hr12, hr23, h1, h2, h3⟩ :=
        exists_three_true (by omega : 3 ≤ countP (fun r => inT4 r && A r c0'))
      rw [Bool.and_eq_true] at h1 h2 h3
      let G' : Fin 12 → Bool := fun c => G c && decide (c.val ≠ c0'.val)
      have hG'_cnt : countP G' = 8 := by
        have := countP_and_ne_true (p := G) (i0 := c0') hc0'
        change countP (fun c => G c && decide (c.val ≠ c0'.val)) = 8; omega
      have hge4 : ∀ r, inT4 r = true → A r c0' = true → 4 ≤ countP (fun c => G' c && A r c) := by
        intro r hrt hrc
        have hG5 := hT4_inG r hrt; have hmin := hrmin r
        have h1' := countP_and_ne_true (p := fun c => G c && A r c) (i0 := c0') (by simp [hc0', hrc])
        have hEq : countP (fun c => G' c && A r c) =
                   countP (fun c => (G c && A r c) && decide (c.val ≠ c0'.val)) := by
          apply countP_congr; intro c; simp only [G']
          cases G c <;> cases A r c <;> cases decide (c.val ≠ c0'.val) <;> rfl
        omega
      have hov_le1 : ∀ x y : Fin a, x.val ≠ y.val → A x c0' = true → A y c0' = true →
          countP (fun c => G' c && A x c && A y c) ≤ 1 := by
        intro x y hne hxc hyc
        have hcomm := commonCols_le_two hf hne
        have s1 := countP_and_ne_true (p := fun c => A x c && A y c) (i0 := c0') (by simp [hxc, hyc])
        have hle : countP (fun c => G' c && A x c && A y c) ≤
                   countP (fun c => (A x c && A y c) && decide (c.val ≠ c0'.val)) := by
          apply countP_le_of_imp; intro c hc
          simp only [G', Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
          exact ⟨⟨hc.1.2, hc.2⟩, hc.1.1.2⟩
        unfold commonCols at hcomm; omega
      have ha1 := hge4 r1 h1.1 h1.2
      have ha2 := hge4 r2 h2.1 h2.2
      have ha3 := hge4 r3 h3.1 h3.2
      have ho12 := hov_le1 r1 r2 (by omega) h1.2 h2.2
      have ho13 := hov_le1 r1 r3 (by omega) h1.2 h3.2
      have ho23 := hov_le1 r2 r3 (by omega) h2.2 h3.2
      have hinc : countP (fun c => G' c && A r1 c) + countP (fun c => G' c && A r2 c) + countP (fun c => G' c && A r3 c) ≤
                  countP G' + countP (fun c => G' c && A r1 c && A r2 c) +
                  countP (fun c => G' c && A r1 c && A r3 c) + countP (fun c => G' c && A r2 c && A r3 c) := by
        unfold countP
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
        apply sumFin_le_sumFin; intro c
        exact bool_inc3_le (G' c) (A r1 c) (A r2 c) (A r3 c)
      omega
    have hdbl : 5 * countP inT4 ≤ 18 := by
      calc 5 * countP inT4
          = sumFin (fun r : Fin a => 5 * (if inT4 r then 1 else 0)) := by unfold countP; rw [← sumFin_mul_left]
        _ ≤ sumFin (fun r : Fin a => sumFin (fun c : Fin 12 => if inT4 r && G c && A r c then 1 else 0)) := by
            apply sumFin_le_sumFin; intro r
            cases hr : inT4 r
            · simp [sumFin_zero]
            · have hGeq := hT4_inG r hr; have hmin := hrmin r
              simp only [ite_true, Nat.mul_one, Bool.true_and]
              change 5 ≤ countP (fun c => G c && A r c); omega
        _ = sumFin (fun c : Fin 12 => sumFin (fun r : Fin a => if inT4 r && G c && A r c then 1 else 0)) :=
            sumFin_comm _
        _ ≤ sumFin (fun c : Fin 12 => 2 * (if G c then 1 else 0)) := by
            apply sumFin_le_sumFin; intro c
            cases hg : G c
            · simp [sumFin_zero]
            · simp only [ite_true, Nat.mul_one]
              have hle := hcol_le2 c hg
              have hEq : sumFin (fun r : Fin a => if inT4 r && true && A r c then 1 else 0) =
                         countP (fun r : Fin a => inT4 r && A r c) := by
                unfold countP; apply sumFin_congr; intro r; rw [Bool.and_true]
              omega
        _ = 2 * countP G := by rw [sumFin_mul_left]; rfl
        _ = 18 := by rw [hG_cnt]
    omega
  have hC0_cnt : countP inC0 = 6 := hc0
  refine ⟨by omega, ?_⟩
  intro ⟨rstar, hrstar_ge6⟩
  have hrstar_T4 : inT4 rstar = true := by
    have hd := hrdeg_split rstar
    cases hc0' : A rstar c0
    · cases hp1' : A rstar p1
      · cases hp2' : A rstar p2
        · simp [inT4, hc0', hp1', hp2']
        · exfalso; have := hp2_G_le3 rstar hc0' hp2'; rw [hc0', hp1', hp2'] at hd; simp at hd; omega
      · cases hp2' : A rstar p2
        · exfalso; have := hp1_G_le3 rstar hc0' hp1'; rw [hc0', hp1', hp2'] at hd; simp at hd; omega
        · exfalso; have := (hT3_deg5 rstar (by simp [inT3, hc0', hp1', hp2'])).1; omega
    · exfalso; have := hC0_deg5 rstar hc0'; omega
  have hrstar_G6 : 6 ≤ countP (fun c => G c && A rstar c) := by
    rw [hT4_inG rstar hrstar_T4]; exact hrstar_ge6
  let Gmiss : Fin 12 → Bool := fun c => G c && !(A rstar c)
  have hGmiss_le3 : countP Gmiss ≤ 3 := by
    have hsp := countP_split_and G (fun c => A rstar c)
    change countP (fun c => G c && !(A rstar c)) ≤ 3; omega
  have hother_covers : ∀ r : Fin a, (inT4 r && decide (r.val ≠ rstar.val)) = true →
      3 ≤ countP (fun c => Gmiss c && A r c) := by
    intro r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hrG5 : 5 ≤ countP (fun c => G c && A r c) := by rw [hT4_inG r hr.1]; exact hrmin r
    have hsp := countP_split_and (fun c => G c && A r c) (fun c => A rstar c)
    have hov : countP (fun c => (G c && A r c) && A rstar c) ≤ 2 := by
      have hcomm := commonCols_le_two hf hr.2
      have hle : countP (fun c => (G c && A r c) && A rstar c) ≤ commonCols A r rstar := by
        apply countP_le_of_imp; intro c hc; simp only [Bool.and_eq_true] at hc ⊢; exact ⟨hc.1.2, hc.2⟩
      omega
    have hEq : countP (fun c => Gmiss c && A r c) =
               countP (fun c => (G c && A r c) && !(A rstar c)) := by
      apply countP_congr; intro c; simp only [Gmiss]; cases G c <;> cases A r c <;> cases A rstar c <;> rfl
    omega
  have hother_le1 : countP (fun r : Fin a => inT4 r && decide (r.val ≠ rstar.val)) ≤ 1 := by
    apply Nat.le_of_not_lt; intro hgt
    obtain ⟨r1, r2, hr12, h1, h2⟩ :=
      exists_two_true (by omega : 2 ≤ countP (fun r => inT4 r && decide (r.val ≠ rstar.val)))
    have hc1 := hother_covers r1 h1
    have hc2 := hother_covers r2 h2
    have h1_le : countP (fun c => Gmiss c && A r1 c) ≤ countP Gmiss :=
      countP_le_of_imp (fun c hc => (Bool.and_eq_true _ _ |>.mp hc).1)
    have h2_le : countP (fun c => Gmiss c && A r2 c) ≤ countP Gmiss :=
      countP_le_of_imp (fun c hc => (Bool.and_eq_true _ _ |>.mp hc).1)
    have hGmiss_eq3 : countP Gmiss = 3 := by omega
    have hall1 := imp_of_countP_eq (fun c hc => (Bool.and_eq_true _ _ |>.mp hc).1) (by omega : countP (fun c => Gmiss c && A r1 c) = countP Gmiss)
    have hall2 := imp_of_countP_eq (fun c hc => (Bool.and_eq_true _ _ |>.mp hc).1) (by omega : countP (fun c => Gmiss c && A r2 c) = countP Gmiss)
    have hcomm := commonCols_le_two hf (by omega : r1.val ≠ r2.val)
    have h3le : 3 ≤ commonCols A r1 r2 := by
      rw [← hGmiss_eq3]
      apply countP_le_of_imp; intro c hc
      have h1c := hall1 c hc; have h2c := hall2 c hc
      simp only [Bool.and_eq_true] at h1c h2c ⊢; exact ⟨h1c.2, h2c.2⟩
    omega
  have hT4_le2 : countP inT4 ≤ 2 := by
    have := countP_and_ne_true (p := inT4) (i0 := rstar) hrstar_T4; omega
  omega

/-- Helper 3: Construct the `D(11, 4, 2) = 6` grid certificate from a degree-6 column `c0`. -/
theorem k23_col6_grid_exists {a : Nat} {A : BinMatrix a 12}
    (hf : IsK23Free A) (hrmin : ∀ r : Fin a, 5 ≤ rdeg A r)
    (h22_6 : Z22UB 6 11 24)
    (c0 : Fin 12) (hc0 : cdeg A c0 = 6) :
    ∃ (p1 p2 : Fin 12) (G : Fin 12 → Bool),
      p1.val ≠ c0.val ∧ p2.val ≠ c0.val ∧ p2.val ≠ p1.val ∧
      (∀ c : Fin 12, G c = (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val))) ∧
      countP G = 9 ∧
      (∀ r : Fin a, A r c0 = true → rdeg A r = 5) ∧
      (∀ r : Fin a, A r c0 = false → A r p1 = true → countP (fun c => G c && A r c) ≤ 3) ∧
      (∀ r : Fin a, A r c0 = false → A r p2 = true → countP (fun c => G c && A r c) ≤ 3) := by
  let inC0 : Fin a → Bool := fun r => A r c0
  have hC0_cnt : countP inC0 = 6 := hc0
  let pc0 : Fin 12 → Bool := fun c => decide (c.val ≠ c0.val)
  have hpc0_cnt : countP pc0 = 11 := countP_ne c0
  let B : BinMatrix 6 11 :=
    fun r c => submatrix A inC0 pc0 ⟨r.val, hC0_cnt.symm ▸ r.isLt⟩ ⟨c.val, hpc0_cnt.symm ▸ c.isLt⟩
  have hBfree : IsK22Free B := by
    have hsub := isK22Free_col_neighborhood hf c0
    intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22'⟩
    exact hsub ⟨⟨r1.val, hC0_cnt.symm ▸ r1.isLt⟩, ⟨r2.val, hC0_cnt.symm ▸ r2.isLt⟩,
                ⟨c1.val, hpc0_cnt.symm ▸ c1.isLt⟩, ⟨c2.val, hpc0_cnt.symm ▸ c2.isLt⟩,
                hr, hc, h11, h12, h21, h22'⟩
  have hB_le : countOnes (submatrix A inC0 pc0) ≤ 24 := by
    have heq : countOnes B = countOnes (submatrix A inC0 pc0) := by
      unfold countOnes B
      have hcast : ∀ {p q : Nat} (heq : p = q) (f1 : Fin p → Nat) (f2 : Fin q → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro p q heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hC0_cnt.symm; intro r _ _
      apply hcast hpc0_cnt.symm; intro c _ _; rfl
    rw [← heq]; exact h22_6 B hBfree
  have hB_eq_sum : countOnes (submatrix A inC0 pc0) =
      sumFin (fun r : Fin a => if inC0 r then (rdeg A r - 1) else 0) := by
    rw [countOnes_submatrix]
    apply sumFin_congr; intro r
    cases hrc : A r c0
    · simp [inC0, hrc]
    · simp only [inC0, hrc, ite_true]
      have hsp := sumFin_split (fun c : Fin 12 => if A r c then 1 else 0) c0
      have hpc_eq : sumFin (fun c : Fin 12 => if pc0 c then (if A r c then 1 else 0) else 0) =
                    sumFin (fun c : Fin 12 => if c.val = c0.val then 0 else if A r c then 1 else 0) := by
        apply sumFin_congr; intro c; by_cases h : c.val = c0.val <;> simp [pc0, h]
      have hdg : rdeg A r = sumFin (fun c : Fin 12 => if A r c then 1 else 0) := rfl
      rw [hpc_eq]; rw [hrc] at hsp; simp at hsp; omega
  have hC0_deg5 : ∀ r : Fin a, A r c0 = true → rdeg A r = 5 := by
    intro r0 hr0
    have hge_all : ∀ r : Fin a, (if inC0 r then 4 else 0) ≤ (if inC0 r then (rdeg A r - 1) else 0) := by
      intro r; cases inC0 r; · simp
      · have := hrmin r; simp; omega
    have hsum4 : sumFin (fun r : Fin a => if inC0 r then 4 else 0) = 24 := by
      have h1 : sumFin (fun r : Fin a => if inC0 r then 4 else 0) =
                sumFin (fun r : Fin a => 4 * (if inC0 r then 1 else 0)) := by
        apply sumFin_congr; intro r; cases inC0 r <;> simp
      rw [h1, sumFin_mul_left]; change 4 * countP inC0 = 24; rw [hC0_cnt]
    have hsp1 := sumFin_split (fun r : Fin a => if inC0 r then (rdeg A r - 1) else 0) r0
    have hsp2 := sumFin_split (fun r : Fin a => if inC0 r then 4 else 0) r0
    have hrest : sumFin (fun r : Fin a => if decide (r.val ≠ r0.val) then (if inC0 r then 4 else 0) else 0) ≤
                 sumFin (fun r : Fin a => if decide (r.val ≠ r0.val) then (if inC0 r then (rdeg A r - 1) else 0) else 0) := by
      apply sumFin_le_sumFin; intro r
      cases decide (r.val ≠ r0.val)
      · simp
      · simp only [ite_true]; exact hge_all r
    have hle5 : rdeg A r0 - 1 ≤ 4 := by
      rw [hB_eq_sum] at hB_le
      simp only [inC0, hr0, ite_true] at hsp1 hsp2 hrest hsum4 hB_le; omega
    have hge5 := hrmin r0; omega
  have hB_eq24 : countOnes (submatrix A inC0 pc0) = 24 := by
    rw [hB_eq_sum]
    have h1 : sumFin (fun r : Fin a => if inC0 r then (rdeg A r - 1) else 0) =
              sumFin (fun r : Fin a => 4 * (if inC0 r then 1 else 0)) := by
      apply sumFin_congr; intro r
      cases hr : A r c0; · simp [inC0, hr]
      · have hd5 := hC0_deg5 r hr; simp [inC0, hr, hd5]
    rw [h1, sumFin_mul_left]; change 4 * countP inC0 = 24; rw [hC0_cnt]
  have hsum_c : sumFin (fun c : Fin 11 => countP (fun r : Fin a => inC0 r && A r (embedP pc0 ⟨c.val, hpc0_cnt.symm ▸ c.isLt⟩))) = 24 := by
    calc sumFin (fun c : Fin 11 => countP (fun r : Fin a => inC0 r && A r (embedP pc0 ⟨c.val, hpc0_cnt.symm ▸ c.isLt⟩)))
        = sumFin (fun c : Fin (countP pc0) => countP (fun r : Fin a => inC0 r && A r (embedP pc0 c))) := by
          have hcast : ∀ {p q : Nat} (heq : p = q) (f1 : Fin p → Nat) (f2 : Fin q → Nat),
              (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
            intro p q heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
          exact hcast hpc0_cnt.symm _ _ (fun _ _ _ => rfl)
      _ = sumFin (fun c : Fin 12 => if pc0 c then countP (fun r : Fin a => inC0 r && A r c) else 0) :=
          sumFin_embedP pc0 (fun c => countP (fun r => inC0 r && A r c))
      _ = sumFin (fun c : Fin 12 => sumFin (fun r : Fin a => if inC0 r then (if pc0 c then (if A r c then 1 else 0) else 0) else 0)) := by
          apply sumFin_congr; intro c; cases hpc : pc0 c
          · simp [sumFin_zero]
          · simp only [ite_true]; unfold countP; apply sumFin_congr; intro r
            cases hr : inC0 r <;> simp [hr]
      _ = sumFin (fun r : Fin a => sumFin (fun c : Fin 12 => if inC0 r then (if pc0 c then (if A r c then 1 else 0) else 0) else 0)) :=
          (sumFin_comm _).symm
      _ = sumFin (fun r : Fin a => if inC0 r then sumFin (fun c : Fin 12 => if pc0 c then (if A r c then 1 else 0) else 0) else 0) := by
          apply sumFin_congr; intro r; cases hr : inC0 r <;> simp [sumFin_zero]
      _ = countOnes (submatrix A inC0 pc0) := (countOnes_submatrix A inC0 pc0).symm
      _ = 24 := hB_eq24
  obtain ⟨p1idx, hp1_ge⟩ := exists_ge_avg (by omega : 0 < 11)
    (fun c : Fin 11 => countP (fun r : Fin a => inC0 r && A r (embedP pc0 ⟨c.val, hpc0_cnt.symm ▸ c.isLt⟩)))
  rw [hsum_c] at hp1_ge
  let p1 : Fin 12 := embedP pc0 ⟨p1idx.val, hpc0_cnt.symm ▸ p1idx.isLt⟩
  have h01 : p1.val ≠ c0.val := of_decide_eq_true (embedP_spec pc0 ⟨p1idx.val, hpc0_cnt.symm ▸ p1idx.isLt⟩)
  have hp1_deg3 : 3 ≤ countP (fun r : Fin a => inC0 r && A r p1) := by
    change 3 ≤ countP (fun r : Fin a => inC0 r && A r (embedP pc0 ⟨p1idx.val, hpc0_cnt.symm ▸ p1idx.isLt⟩))
    omega
  obtain ⟨u1, u2, u3, hu12, hu23, hu1, hu2, hu3⟩ := exists_three_true hp1_deg3
  rw [Bool.and_eq_true] at hu1 hu2 hu3
  let notC0P1 : Fin 12 → Bool := fun c => decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val)
  have hG_sz : ∀ (u : Fin a), A u c0 = true → A u p1 = true →
      countP (fun c => notC0P1 c && A u c) = 3 := by
    intro u huc0 hup1
    have hd5 := hC0_deg5 u huc0
    have h1 := countP_and_ne_true (p := fun c => A u c) (i0 := c0) huc0
    have h2 : (A u p1 && decide (p1.val ≠ c0.val)) = true := by simp [hup1, h01]
    have h3 := countP_and_ne_true (p := fun c => A u c && decide (c.val ≠ c0.val)) (i0 := p1) h2
    have hEq : countP (fun c => notC0P1 c && A u c) =
               countP (fun c => (A u c && decide (c.val ≠ c0.val)) && decide (c.val ≠ p1.val)) := by
      apply countP_congr; intro c; simp only [notC0P1]
      cases A u c <;> cases decide (c.val ≠ c0.val) <;> cases decide (c.val ≠ p1.val) <;> rfl
    have hrdeg_eq : countP (fun c => A u c) = rdeg A u := rfl
    omega
  have hG_disj : ∀ {x y : Fin a}, x.val ≠ y.val → A x c0 = true → A x p1 = true →
      A y c0 = true → A y p1 = true → ∀ c : Fin 12, (notC0P1 c && A x c) = true → (notC0P1 c && A y c) = false := by
    intro x y hne hxc0 hxp1 hyc0 hyp1 c hcx
    cases hcy : (notC0P1 c && A y c)
    · rfl
    · exfalso
      rw [Bool.and_eq_true] at hcx hcy
      simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hcx
      have hcomm := commonCols_le_two hf hne
      have hc_le : 3 ≤ commonCols A x y :=
        countP_ge_three_of_distinct (Ne.symm h01) (Ne.symm hcx.1.1) (Ne.symm hcx.1.2)
          (by simp [hxc0, hyc0]) (by simp [hxp1, hyp1]) (by simp [hcx.2, hcy.2])
      omega
  let G1 : Fin 12 → Bool := fun c => notC0P1 c && A u1 c
  let G2 : Fin 12 → Bool := fun c => notC0P1 c && A u2 c
  let G3 : Fin 12 → Bool := fun c => notC0P1 c && A u3 c
  let Gu : Fin 12 → Bool := fun c => G1 c || G2 c || G3 c
  have hG12_sz : countP (fun c => G1 c || G2 c) = 6 := by
    rw [countP_or_disjoint (hG_disj (by omega) hu1.1 hu1.2 hu2.1 hu2.2), hG_sz u1 hu1.1 hu1.2, hG_sz u2 hu2.1 hu2.2]
  have hGu_cnt : countP Gu = 9 := by
    have hd : ∀ c, (G1 c || G2 c) = true → G3 c = false := by
      intro c h; rw [Bool.or_eq_true] at h
      cases h with
      | inl h1 => exact hG_disj (by omega) hu1.1 hu1.2 hu3.1 hu3.2 c h1
      | inr h2 => exact hG_disj (by omega) hu2.1 hu2.2 hu3.1 hu3.2 c h2
    rw [countP_or_disjoint hd, hG12_sz, hG_sz u3 hu3.1 hu3.2]
  have hnotC0P1_sz : countP notC0P1 = 10 := by
    have h1 := countP_and_ne_true (p := fun _ : Fin 12 => true) (i0 := c0) rfl
    have h2 : (true && decide (p1.val ≠ c0.val)) = true := by simp [h01]
    have h3 := countP_and_ne_true (p := fun c : Fin 12 => true && decide (c.val ≠ c0.val)) (i0 := p1) h2
    have hEq : countP notC0P1 = countP (fun c : Fin 12 => (true && decide (c.val ≠ c0.val)) && decide (c.val ≠ p1.val)) := by
      apply countP_congr; intro c; simp only [notC0P1]
      cases decide (c.val ≠ c0.val) <;> cases decide (c.val ≠ p1.val) <;> rfl
    have ht := countP_true 12; omega
  have hGu_sub : ∀ c, Gu c = true → notC0P1 c = true := by
    intro c hc; simp only [Gu, G1, G2, G3, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hrem_cnt : countP (fun c => notC0P1 c && !(Gu c)) = 1 := by
    have hsp := countP_split_and notC0P1 Gu
    have hand : countP (fun c => notC0P1 c && Gu c) = countP Gu := by
      apply countP_congr; intro c; cases hg : Gu c; · simp
      · simp [hGu_sub c hg]
    omega
  obtain ⟨p2, hp2_spec⟩ := exists_one_true (by omega : 1 ≤ countP (fun c => notC0P1 c && !(Gu c)))
  have h02 : p2.val ≠ c0.val := by
    simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hp2_spec; exact hp2_spec.1.1
  have h12 : p2.val ≠ p1.val := by
    simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hp2_spec; exact hp2_spec.1.2
  have hp2_notGu : Gu p2 = false := by
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hp2_spec; exact hp2_spec.2
  have hGu_spec : ∀ c : Fin 12, Gu c = (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)) := by
    intro c
    by_cases hc : Gu c = true
    · have hnc := hGu_sub c hc
      have hne2 : c.val ≠ p2.val := by
        intro heq; have : c = p2 := Fin.ext heq; rw [this] at hc; simp [hp2_notGu] at hc
      simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hnc
      simp [hc, hnc.1, hnc.2, hne2]
    · have hgf : Gu c = false := by cases h : Gu c <;> simp_all
      rw [hgf]; symm
      by_cases h0 : c.val = c0.val
      · simp [h0]
      · by_cases h1 : c.val = p1.val
        · simp [h1]
        · by_cases h2 : c.val = p2.val
          · simp [h2]
          · exfalso
            have s1 := countP_and_ne_true (p := fun j => notC0P1 j && !(Gu j)) (i0 := p2) hp2_spec
            have hz : countP (fun j => (notC0P1 j && !(Gu j)) && decide (j.val ≠ p2.val)) = 0 := by omega
            have hfc := eq_false_of_countP_eq_zero hz c
            simp [notC0P1, h0, h1, h2, hgf] at hfc
  -- Remaining 3 rows in C0
  let inR2 : Fin a → Bool := fun r => inC0 r && decide (r.val ≠ u1.val) && decide (r.val ≠ u2.val) && decide (r.val ≠ u3.val)
  have hR2_cnt : countP inR2 = 3 := by
    have s1 := countP_and_ne_true (p := inC0) (i0 := u1) hu1.1
    have hu2' : (inC0 u2 && decide (u2.val ≠ u1.val)) = true := by simp [inC0, hu2.1]; omega
    have s2 := countP_and_ne_true (p := fun r => inC0 r && decide (r.val ≠ u1.val)) (i0 := u2) hu2'
    have hu3' : ((inC0 u3 && decide (u3.val ≠ u1.val)) && decide (u3.val ≠ u2.val)) = true := by simp [inC0, hu3.1]; omega
    have s3 := countP_and_ne_true (p := fun r => (inC0 r && decide (r.val ≠ u1.val)) && decide (r.val ≠ u2.val)) (i0 := u3) hu3'
    change countP (fun r => ((inC0 r && decide (r.val ≠ u1.val)) && decide (r.val ≠ u2.val)) && decide (r.val ≠ u3.val)) = 3
    omega
  have hrdeg_split := rdeg_split_c0_p1_p2 A c0 p1 p2 Gu h01 h02 h12 hGu_spec
  have hR2_hit_le1 : ∀ (r u : Fin a), r.val ≠ u.val → A r c0 = true → A u c0 = true →
      countP (fun c => (notC0P1 c && A u c) && A r c) ≤ 1 := by
    intro r u hne hrc0 huc0
    have hcomm := commonCols_le_two hf hne
    have s1 := countP_and_ne_true (p := fun c => A r c && A u c) (i0 := c0) (by simp [hrc0, huc0])
    have hle : countP (fun c => (notC0P1 c && A u c) && A r c) ≤
               countP (fun c => (A r c && A u c) && decide (c.val ≠ c0.val)) := by
      apply countP_le_of_imp; intro c hc
      simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      exact ⟨⟨hc.2, hc.1.2⟩, hc.1.1.1⟩
    unfold commonCols at hcomm; omega
  have hR2_props : ∀ v : Fin a, inR2 v = true → A v c0 = true ∧ A v p1 = false ∧ A v p2 = true := by
    intro v hv
    simp only [inR2, inC0, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hvc0, hne1⟩, hne2⟩, hne3⟩ := hv
    have hd5 := hC0_deg5 v hvc0
    have hvp1 : A v p1 = false := by
      cases hp : A v p1; · rfl
      · exfalso
        have hsz3 := hG_sz v hvc0 hp
        have hle : countP (fun c => notC0P1 c && A v c) ≤ countP (fun c => notC0P1 c && !(Gu c)) := by
          apply countP_le_of_imp; intro c hc
          have d1 := hG_disj hne1 hvc0 hp hu1.1 hu1.2 c hc
          have d2 := hG_disj hne2 hvc0 hp hu2.1 hu2.2 c hc
          have d3 := hG_disj hne3 hvc0 hp hu3.1 hu3.2 c hc
          rw [Bool.and_eq_true] at hc
          change (notC0P1 c && !(G1 c || G2 c || G3 c)) = true
          simp only [G1, G2, G3, d1, d2, d3, hc.1]; rfl
        omega
    have hvG_le3 : countP (fun c => Gu c && A v c) ≤ 3 := by
      have h1 := hR2_hit_le1 v u1 hne1 hvc0 hu1.1
      have h2 := hR2_hit_le1 v u2 hne2 hvc0 hu2.1
      have h3 := hR2_hit_le1 v u3 hne3 hvc0 hu3.1
      have hsum := countP_or3_and_le G1 G2 G3 (fun c => A v c)
      change countP (fun c => (G1 c || G2 c || G3 c) && A v c) ≤ 3
      change countP (fun c => G1 c && A v c) ≤ 1 at h1
      change countP (fun c => G2 c && A v c) ≤ 1 at h2
      change countP (fun c => G3 c && A v c) ≤ 1 at h3
      omega
    have hsp := hrdeg_split v
    have hvp2 : A v p2 = true := by
      cases hp2' : A v p2
      · rw [hvc0, hvp1, hp2'] at hsp; simp at hsp; omega
      · rfl
    exact ⟨hvc0, hvp1, hvp2⟩
  obtain ⟨v1, v2, v3, hv12, hv23, hv1, hv2, hv3⟩ := exists_three_true (by omega : 3 ≤ countP inR2)
  have hv1p := hR2_props v1 hv1
  have hv2p := hR2_props v2 hv2
  have hv3p := hR2_props v3 hv3
  let H1 : Fin 12 → Bool := fun c => Gu c && A v1 c
  let H2 : Fin 12 → Bool := fun c => Gu c && A v2 c
  let H3 : Fin 12 → Bool := fun c => Gu c && A v3 c
  have hH_sz : ∀ (v : Fin a), A v c0 = true → A v p1 = false → A v p2 = true →
      countP (fun c => Gu c && A v c) = 3 := by
    intro v hvc0 hvp1 hvp2
    have hd5 := hC0_deg5 v hvc0
    have hsp := hrdeg_split v
    rw [hvc0, hvp1, hvp2] at hsp; simp at hsp; omega
  have hH_disj : ∀ {x y : Fin a}, x.val ≠ y.val → A x c0 = true → A x p2 = true →
      A y c0 = true → A y p2 = true → ∀ c : Fin 12, (Gu c && A x c) = true → (Gu c && A y c) = false := by
    intro x y hne hxc0 hxp2 hyc0 hyp2 c hcx
    cases hcy : (Gu c && A y c); · rfl
    · exfalso
      rw [Bool.and_eq_true] at hcx hcy
      have hGs : (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)) = true :=
        (hGu_spec c).symm.trans hcx.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hGs
      have hcomm := commonCols_le_two hf hne
      have hc_le : 3 ≤ commonCols A x y :=
        countP_ge_three_of_distinct (Ne.symm h02) (Ne.symm hGs.1.1) (Ne.symm hGs.2)
          (by simp [hxc0, hyc0]) (by simp [hxp2, hyp2]) (by simp [hcx.2, hcy.2])
      omega
  have hH_eq_Gu : ∀ c : Fin 12, Gu c = (H1 c || H2 c || H3 c) := by
    have hH12 : countP (fun c => H1 c || H2 c) = 6 := by
      rw [countP_or_disjoint (hH_disj (by omega) hv1p.1 hv1p.2.2 hv2p.1 hv2p.2.2),
          hH_sz v1 hv1p.1 hv1p.2.1 hv1p.2.2, hH_sz v2 hv2p.1 hv2p.2.1 hv2p.2.2]
    have hH123 : countP (fun c => H1 c || H2 c || H3 c) = 9 := by
      have hd : ∀ c, (H1 c || H2 c) = true → H3 c = false := by
        intro c h; rw [Bool.or_eq_true] at h
        cases h with
        | inl h1 => exact hH_disj (by omega) hv1p.1 hv1p.2.2 hv3p.1 hv3p.2.2 c h1
        | inr h2 => exact hH_disj (by omega) hv2p.1 hv2p.2.2 hv3p.1 hv3p.2.2 c h2
      rw [countP_or_disjoint hd, hH12, hH_sz v3 hv3p.1 hv3p.2.1 hv3p.2.2]
    have himp : ∀ c, (H1 c || H2 c || H3 c) = true → Gu c = true := by
      intro c h; simp only [H1, H2, H3, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (⟨hg, _⟩ | ⟨hg, _⟩) | ⟨hg, _⟩ <;> exact hg
    have hrev := imp_of_countP_eq himp (by omega)
    intro c
    cases hg : Gu c
    · cases hh : (H1 c || H2 c || H3 c); · rfl
      · have := himp c hh; rw [hg] at this; contradiction
    · exact (hrev c hg).symm
  refine ⟨p1, p2, Gu, h01, h02, h12, hGu_spec, hGu_cnt, hC0_deg5, ?_, ?_⟩
  · -- hp1_G_le3
    intro r hrc0 hrp1
    have hhit : ∀ (u : Fin a), A u c0 = true → A u p1 = true →
        countP (fun c => (notC0P1 c && A u c) && A r c) ≤ 1 := by
      intro u huc0 hup1
      have hne : r.val ≠ u.val := by intro heq; have : r = u := Fin.ext heq; rw [this] at hrc0; simp_all
      have hcomm := commonCols_le_two hf hne
      have s1 := countP_and_ne_true (p := fun c => A r c && A u c) (i0 := p1) (by simp [hrp1, hup1])
      have hle : countP (fun c => (notC0P1 c && A u c) && A r c) ≤
                 countP (fun c => (A r c && A u c) && decide (c.val ≠ p1.val)) := by
        apply countP_le_of_imp; intro c hc
        simp only [notC0P1, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
        exact ⟨⟨hc.2, hc.1.2⟩, hc.1.1.2⟩
      unfold commonCols at hcomm; omega
    have h1 := hhit u1 hu1.1 hu1.2
    have h2 := hhit u2 hu2.1 hu2.2
    have h3 := hhit u3 hu3.1 hu3.2
    have hsum := countP_or3_and_le G1 G2 G3 (fun c => A r c)
    change countP (fun c => (G1 c || G2 c || G3 c) && A r c) ≤ 3
    change countP (fun c => G1 c && A r c) ≤ 1 at h1
    change countP (fun c => G2 c && A r c) ≤ 1 at h2
    change countP (fun c => G3 c && A r c) ≤ 1 at h3
    omega
  · -- hp2_G_le3
    intro r hrc0 hrp2
    have hhit : ∀ (v : Fin a), A v c0 = true → A v p2 = true →
        countP (fun c => (Gu c && A v c) && A r c) ≤ 1 := by
      intro v hvc0 hvp2
      have hne : r.val ≠ v.val := by intro heq; have : r = v := Fin.ext heq; rw [this] at hrc0; simp_all
      have hcomm := commonCols_le_two hf hne
      have s1 := countP_and_ne_true (p := fun c => A r c && A v c) (i0 := p2) (by simp [hrp2, hvp2])
      have hle : countP (fun c => (Gu c && A v c) && A r c) ≤
                 countP (fun c => (A r c && A v c) && decide (c.val ≠ p2.val)) := by
        apply countP_le_of_imp; intro c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
        have hGs : (decide (c.val ≠ c0.val) && decide (c.val ≠ p1.val) && decide (c.val ≠ p2.val)) = true :=
          (hGu_spec c).symm.trans hc.1.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hGs
        exact ⟨⟨hc.2, hc.1.2⟩, hGs.2⟩
      unfold commonCols at hcomm; omega
    have h1 := hhit v1 hv1p.1 hv1p.2.2
    have h2 := hhit v2 hv2p.1 hv2p.2.2
    have h3 := hhit v3 hv3p.1 hv3p.2.2
    have hEq : countP (fun c => Gu c && A r c) = countP (fun c => (H1 c || H2 c || H3 c) && A r c) :=
      countP_congr (fun c => by rw [hH_eq_Gu c])
    have hsum := countP_or3_and_le H1 H2 H3 (fun c => A r c)
    change countP (fun c => H1 c && A r c) ≤ 1 at h1
    change countP (fun c => H2 c && A r c) ≤ 1 at h2
    change countP (fun c => H3 c && A r c) ≤ 1 at h3
    omega

/-- Pure combinatorial theorem: `Z(12, 12, 2, 3) ≤ 60`. -/
theorem z23UB_12_12_60 (h11 : Z23UB 11 12 56) (h22_6 : Z22UB 6 11 24) (h22_7 : Z22UB 7 11 27) :
    Z23UB 12 12 60 := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : 61 ≤ countOnes A := by omega
  have hrmin : ∀ r : Fin 12, 5 ≤ rdeg A r := by
    intro r; have := rdeg_ge_of_del_row_k23 hf h11 hge r; omega
  have hcmax : ∀ c : Fin 12, cdeg A c ≤ 6 := by
    intro c; have := cdeg_lt_of_min_rdeg hf hrmin h22_7 (by decide) c; omega
  obtain ⟨c0, hc0_ge⟩ := exists_ge_avg (by decide : 0 < 12) (cdeg A)
  rw [← countOnes_eq_sum_cdeg] at hc0_ge
  have hc0_eq6 : cdeg A c0 = 6 := by have := hcmax c0; omega
  obtain ⟨p1, p2, G, h01, h02, h12, hGs, hGc, hdeg5, hp1, hp2⟩ :=
    k23_col6_grid_exists hf hrmin h22_6 c0 hc0_eq6
  obtain ⟨rstar, hrstar⟩ := exists_ge_avg (by decide : 0 < 12) (rdeg A)
  rw [← countOnes_eq_sum_rdeg] at hrstar
  have hle11 := (k23_col6_count_bound hf hrmin c0 p1 p2 G hc0_eq6 h01 h02 h12 hGs hGc hdeg5 hp1 hp2).2 ⟨rstar, by omega⟩
  omega

/-- Pure combinatorial theorem: `Z(13, 12, 2, 3) ≤ 64`. -/
theorem z23UB_13_12_64 (h12 : Z23UB 12 12 60) (h22_6 : Z22UB 6 11 24) (h22_7 : Z22UB 7 11 27) :
    Z23UB 13 12 64 := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : 65 ≤ countOnes A := by omega
  have hrmin : ∀ r : Fin 13, 5 ≤ rdeg A r := by
    intro r; have := rdeg_ge_of_del_row_k23 hf h12 hge r; omega
  have hcmax : ∀ c : Fin 12, cdeg A c ≤ 6 := by
    intro c; have := cdeg_lt_of_min_rdeg hf hrmin h22_7 (by decide) c; omega
  obtain ⟨c0, hc0_ge⟩ := exists_ge_avg (by decide : 0 < 12) (cdeg A)
  rw [← countOnes_eq_sum_cdeg] at hc0_ge
  have hc0_eq6 : cdeg A c0 = 6 := by have := hcmax c0; omega
  obtain ⟨p1, p2, G, h01, h02, h12, hGs, hGc, hdeg5, hp1, hp2⟩ :=
    k23_col6_grid_exists hf hrmin h22_6 c0 hc0_eq6
  have hle12 := (k23_col6_count_bound hf hrmin c0 p1 p2 G hc0_eq6 h01 h02 h12 hGs hGc hdeg5 hp1 hp2).1
  omega

end Zarankiewicz
