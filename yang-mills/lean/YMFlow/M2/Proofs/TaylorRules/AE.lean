module

public import YMFlow.M2.Proofs.TaylorRules.Lists
public import YMFlow.M2.Proofs.TaylorRules.Sums

/-!
# x.taylorrules (a) and (e)

(a): the bound of `CoeffBound` and the polynomial growth of `A` give a product of summable weights.
(e): `D^n_B D^m G(B)[(e,Y)] at 0 = D^{m+n} G(0)[(e,Y),(f,Z)]` by the append rule and the permutation invariance of
`Lists.lean`; the bounds follow from those of `G` at the order `m + n` (the diameter decreases when the links
`e_i` are dropped).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem SmL_of_smoothSlicesAt {n : ℕ} {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)}
    (h : SmoothSlicesAt n F B) (l : List (Link ℤ × Lie N)) : SmL n F B l :=
  h _ _ _

/-- A bound by a product of weights gives absolute summability. -/
theorem summable_of_wexp_bound {k : ℕ} {f : (Fin k → Link ℤ) → ℝ} {K a : ℝ} (ha : 0 < a)
    (h : ∀ gs, |f gs| ≤ K * ∏ j, wexp a (gs j)) : Summable fun gs => |f gs| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h ((summable_prod_wexp ha k).mul_left K)

/-- The bound of `CoeffBound` at an anchor, with directions of polynomial growth, by weights. -/
theorem wexp_bound {k : ℕ} {f : (Fin k → Link ℤ) → ℝ} {x : Pt ℤ} {c C : ℝ} (hc : 0 < c)
    {A : Field ℤ (Lie N)} (hA : GrowsPoly A)
    (h : ∀ gs : Fin k → Link ℤ, |f gs| ≤
      C * Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) * ∏ i, ‖A (gs i)‖) :
    ∃ K a : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ gs, |f gs| ≤ K * ∏ j, wexp a (gs j) := by
  obtain ⟨K, a, ha, hK, hKb⟩ := exp_ptDiam_prod_le hc x hA k
  refine ⟨|C| * K, _, ha, by positivity, fun gs => ?_⟩
  calc |f gs| ≤ C * Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) *
        ∏ i, ‖A (gs i)‖ := h gs
    _ ≤ |C| * (Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) *
        ∏ i, ‖A (gs i)‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C)
          (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ ≤ |C| * (K * ∏ j, wexp a (gs j)) := mul_le_mul_of_nonneg_left (hKb gs) (abs_nonneg _)
    _ = |C| * K * ∏ j, wexp a (gs j) := by ring

theorem partA : TaylorRules.PartA N := by
  intro G x hG A hA n
  obtain ⟨c, C, hc, _, hb⟩ := hG n
  obtain ⟨K, a, ha, _, hKb⟩ := wexp_bound hc hA (fun gs => hb gs fun i => A (gs i))
  exact summable_of_wexp_bound ha hKb

/-! ## (e) -/

theorem ofFn_append_pairs {m n : ℕ} (es : Fin m → Link ℤ) (fs : Fin n → Link ℤ) (Ys : Fin m → Lie N)
    (Zs : Fin n → Lie N) :
    (List.ofFn fun i => (Fin.append es fs i, Fin.append Ys Zs i)) =
      (List.ofFn fun i => (es i, Ys i)) ++ List.ofFn fun i => (fs i, Zs i) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The derivative of a derivative. -/
theorem dirDeriv_dirDeriv {G : Field ℤ (Lie N) → ℝ} {m n : ℕ} (es : Fin m → Link ℤ)
    (Ys : Fin m → Lie N) (fs : Fin n → Link ℤ) (Zs : Fin n → Lie N)
    (hG : SmoothSlicesAt (n + m) G 0) :
    dirDeriv (fun B => dirDeriv G B es Ys) 0 fs Zs =
      dirDeriv G 0 (Fin.append es fs) (Fin.append Ys Zs) := by
  set le := List.ofFn fun i => (es i, Ys i)
  set lf := List.ofFn fun i => (fs i, Zs i)
  have h1 : (fun B => dirDeriv G B es Ys) = fun B => dD G B le :=
    funext fun B => (dD_ofFn G B es Ys).symm
  have hsm : SmL (lf.length + le.length) G 0 (lf ++ le) :=
    (SmL_of_smoothSlicesAt hG _).of_le (by simp [le, lf])
  rw [h1, ← dD_ofFn _ 0 fs Zs, ← dD_append G lf 0 le hsm,
    dD_perm G List.perm_append_comm 0 (by simpa using hsm), ← ofFn_append_pairs, dD_ofFn]

theorem smoothSlicesAt_dirDeriv {G : Field ℤ (Lie N) → ℝ} {m n : ℕ} (es : Fin m → Link ℤ)
    (Ys : Fin m → Lie N) (hG : SmoothSlicesAt (n + m) G 0) :
    SmoothSlicesAt n (fun B => dirDeriv G B es Ys) 0 := by
  intro k fs Zs
  set le := List.ofFn fun i => (es i, Ys i)
  set lf := List.ofFn fun i => (fs i, Zs i)
  have h1 : (fun B => dirDeriv G B es Ys) = fun B => dD G B le :=
    funext fun B => (dD_ofFn G B es Ys).symm
  have h := SmL_dD G 0 lf le (n := n + m) (j := n) (SmL_of_smoothSlicesAt hG _) (by simp [le])
  rw [SmL_ofFn] at h
  show ContDiffAt ℝ n (sliceX (fun B => dirDeriv G B es Ys) 0 fun i => atLink (fs i) (Zs i)) 0
  rw [h1]
  exact h

theorem ptDiam_append_le {m n k : ℕ} (xs : Fin k → Pt ℤ) (as : Fin m → Pt ℤ) (bs : Fin n → Pt ℤ) :
    ptDiam (Fin.append xs bs) ≤ ptDiam (Fin.append xs (Fin.append as bs)) :=
  ptDiam_mono _ _ fun i => by
    refine Fin.addCases (fun j => ⟨Fin.castAdd _ j, by simp⟩)
      (fun j => ⟨Fin.natAdd _ (Fin.natAdd _ j), by simp⟩) i

theorem append_fst {m n : ℕ} (es : Fin m → Link ℤ) (fs : Fin n → Link ℤ) :
    (fun i => (Fin.append es fs i).1) = Fin.append (fun i => (es i).1) (fun i => (fs i).1) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem prod_norm_append {m n : ℕ} (Ys : Fin m → Lie N) (Zs : Fin n → Lie N) :
    ∏ i, ‖Fin.append Ys Zs i‖ = (∏ i, ‖Ys i‖) * ∏ i, ‖Zs i‖ := by
  rw [Fin.prod_univ_add]
  simp

/-- The bound of the derivative of a derivative. -/
theorem dirDeriv_dirDeriv_bound {G : Field ℤ (Lie N) → ℝ} {x : Pt ℤ} {m n : ℕ} {c C : ℝ}
    (hG : CoeffBound G 0 ![x] (m + n) c C) (hc : 0 ≤ c) (es : Fin m → Link ℤ) (Ys : Fin m → Lie N)
    (fs : Fin n → Link ℤ) (Zs : Fin n → Lie N) :
    |dirDeriv G 0 (Fin.append es fs) (Fin.append Ys Zs)| ≤
      (|C| * ∏ i, ‖Ys i‖) * Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (fs i).1))) *
        ∏ i, ‖Zs i‖ := by
  have h := hG.2 (Fin.append es fs) (Fin.append Ys Zs)
  rw [append_fst, prod_norm_append] at h
  have hd := ptDiam_append_le ![x] (fun i => (es i).1) (fun i => (fs i).1)
  have hexp : Real.exp (-(c * ptDiam (Fin.append ![x]
      (Fin.append (fun i => (es i).1) fun i => (fs i).1)))) ≤
      Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (fs i).1))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc))
    exact_mod_cast hd
  have hP : 0 ≤ (∏ i, ‖Ys i‖) * ∏ i, ‖Zs i‖ :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc _ ≤ _ := h
    _ = C * (Real.exp (-(c * ptDiam (Fin.append ![x]
          (Fin.append (fun i => (es i).1) fun i => (fs i).1)))) *
          ((∏ i, ‖Ys i‖) * ∏ i, ‖Zs i‖)) := by ring
    _ ≤ |C| * (Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (fs i).1))) *
          ((∏ i, ‖Ys i‖) * ∏ i, ‖Zs i‖)) := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hP]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hP) (abs_nonneg _)
    _ = _ := by ring

theorem partE : TaylorRules.PartE N := by
  intro G x hG m es Ys
  have hDE : HasDecayCoeffs (fun B => dirDeriv G B es Ys) x := by
    intro n
    obtain ⟨c, C, hc, hS, hb⟩ := hG (m + n)
    have hS' : SmoothSlicesAt (n + m) G 0 := Nat.add_comm m n ▸ hS
    refine ⟨c, |C| * ∏ i, ‖Ys i‖, hc, smoothSlicesAt_dirDeriv es Ys hS', fun fs Zs => ?_⟩
    rw [dirDeriv_dirDeriv es Ys fs Zs hS']
    exact dirDeriv_dirDeriv_bound ⟨hS, hb⟩ hc.le es Ys fs Zs
  refine ⟨hDE, fun A hA n => ?_⟩
  obtain ⟨c, C, hc, hS, hb⟩ := hG (m + n)
  have hS' : SmoothSlicesAt (n + m) G 0 := Nat.add_comm m n ▸ hS
  obtain ⟨K, a, ha, _, hKb⟩ := wexp_bound hc hA
    (fun fs => dirDeriv_dirDeriv_bound ⟨hS, hb⟩ hc.le es Ys fs fun i => A (fs i))
  refine ⟨summable_of_wexp_bound ha hKb, ?_⟩
  unfold taylorInsert
  congr 1
  exact tsum_congr fun fs => dirDeriv_dirDeriv es Ys fs _ hS'

end YMFlow.M2.Proofs.TaylorRules
