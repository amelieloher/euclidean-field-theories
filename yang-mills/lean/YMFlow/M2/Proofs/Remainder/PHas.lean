module

public import YMFlow.M2.Proofs.Remainder.PartD
public import YMFlow.M2.Proofs.Remainder.PWt
public import YMFlow.M2.Proofs.Remainder.PIdx
public import YMFlow.M2.Proofs.Remainder.PSum
public import YMFlow.M2.Proofs.Remainder.Mx
public import YMFlow.M2.Proofs.Remainder.RemG
public import YMFlow.M2.Proofs.Remainder.EvStmt

/-!
# The torus derivative of `𝓡` is the sum over the fundamental domain (09:23-25)

`𝓡 = β W̃(U) + Ē(U) - Σ_h β^{1-h} W_h(U)`, `U = exp(sA)`. The two kinds of W-blocks are torus sums of local
terms, differentiated term by term (6.4(d), `torusTermwise_W`); `Ē` is the finite sum of the E-terms over
the fundamental domain (`Ebar_eq_sum`). Every torus term is a term of `𝓡_m` on `ℤ⁴` read at the periodic
extension. So the derivative of `𝓡` is the sum, over the fundamental domain `PDom`, of the derivatives of
the terms `A ↦ r_{ι k}(per A)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem dependsOn_remTerm (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    DependsOn (F.remTerm m hm q W i) (remZ F m q i : Set (Link ℤ)) := by
  intro A A' h
  rw [remTerm_eq, remTerm_eq]
  refine remG_dep F m hm q W i _ _ fun f hf => ?_
  simp only [expField, Pi.smul_apply, h f hf]

theorem s_bounds (F : Flow K) (m : ℕ) (hm : F.Def m) :
    0 < F.βs m ^ (-(1 : ℝ) / 2) ∧ F.βs m ^ (-(1 : ℝ) / 2) ≤ 2 := by
  have hβ := (F.adm m hm).three_le
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  have : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  linarith

variable (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
  (W : Fin (q + 1) → LocalAction N c' Cj')

/-- The torus term `A ↦ r_{ι k}(per A)`. -/
def rho (k : PDom F m q) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.remTerm m hm q W (pIota F m q k) (periodic (F.side m) A)

/-- `β_m W̃_m(exp(sA))`. -/
def fW (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))

/-- `Ē_m(exp(sA))`. -/
def fE (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.Ebar m hm (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))

/-- `β_m^{1-h} W_h(exp(sA))`. -/
def fH (h : Fin (q + 1)) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))

theorem remainderR_eq :
    remainderR F m hm W =
      fun A => (fW F m hm A + fE F m hm A) + -∑ h ∈ Finset.univ, fH F m q W h A := by
  funext A
  simp only [remainderR, Flow.Sbar, fW, fE, fH, sub_eq_add_neg]

variable (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N)

include hE hS in
theorem rho_smooth (k : PDom F m q) : SmoothSlices 6 (rho F m hm q W k) := by
  obtain ⟨c0, C0, -, -, hev⟩ := everyFieldRem (K := K) hE hS q c' Cj'
  exact smoothSlices_periodic _ _ (dependsOn_remTerm F m hm q W _) ((hev F m hm W).1 _)

include hE hS in
theorem tW : Data.TorusTermwise (torusDecompOf (F.side m) (wLT F m hm).a (F.βs m)
    (F.βs m ^ (-(1 : ℝ) / 2))) (fW F m hm) := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  refine torusTermwise_W (wLT F m hm) (F.βs m) _ hS hC (s_bounds F m hm).1 (s_bounds F m hm).2 _
    fun A => ?_
  rw [fW, Wt_eq_torusSum, wLT_a]
  unfold torusSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tsum_mul_left]
  rfl

include hE hS hm in
theorem tH (h : Fin (q + 1)) : Data.TorusTermwise (torusDecompOf (F.side m) (W h).a
    (F.βs m ^ ((1 : ℝ) - h)) (F.βs m ^ (-(1 : ℝ) / 2))) (fH F m q W h) := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  refine torusTermwise_W (W h).toLocalTerms _ _ hS hC (s_bounds F m hm).1 (s_bounds F m hm).2 _
    fun A => ?_
  rw [fH, LocalTerms.onTorus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tsum_mul_left]
  rfl

theorem fE_eq : fE F m hm = fun A => ∑ k ∈ Finset.univ, rho F m hm q W (Sum.inr (Sum.inl k)) A :=
  funext fun A => Ebar_eq_sum F m hm q W A

include hE hS in
theorem remainderR_smooth : SmoothSlices 6 (remainderR F m hm W) := by
  rw [remainderR_eq]
  refine smoothSlices_add (smoothSlices_add (tW F m hm hE hS).2.1 ?_)
    (smoothSlices_neg (smoothSlices_sum _ fun h => (tH F m hm q W hE hS h).2.1))
  rw [fE_eq F m hm q W]
  exact smoothSlices_sum _ fun k => rho_smooth F m hm q W hE hS _

theorem rho_inl (t : Pt (Torus (F.side m)) × Finset (Link ℤ)) :
    rho F m hm q W (Sum.inl t) = (torusDecompOf (F.side m) (wLT F m hm).a (F.βs m)
      (F.βs m ^ (-(1 : ℝ) / 2))).term t := by
  funext B
  show F.βs m * F.Wterm m hm t.2 (translate (liftPt t.1)
      (expField (F.βs m ^ (-(1 : ℝ) / 2) • periodic (F.side m) B))) =
    F.βs m * torusTerm ((wLT F m hm).a t.2) t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • B))
  rw [wLT_a]
  rfl

theorem rho_inr_inr (h : Fin (q + 1)) (t : Pt (Torus (F.side m)) × Finset (Link ℤ)) :
    rho F m hm q W (Sum.inr (Sum.inr (h, t))) = fun B => -(torusDecompOf (F.side m) (W h).a
      (F.βs m ^ ((1 : ℝ) - h)) (F.βs m ^ (-(1 : ℝ) / 2))).term t B := by
  funext B
  show -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate (liftPt t.1)
      (expField (F.βs m ^ (-(1 : ℝ) / 2) • periodic (F.side m) B)))) =
    -(F.βs m ^ ((1 : ℝ) - h) * torusTerm ((W h).a t.2) t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • B)))
  rfl

include hE hS in
/-- **The derivative of `𝓡` on the torus is the sum of the derivatives of the terms `r_{ι k} ∘ per`.** -/
theorem hasSum_torus {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 6) (A : Field (Torus (F.side m)) (Lie N))
    (es : Fin j → Link (Torus (F.side m))) (Xs : Fin j → Lie N) :
    HasSum (fun k : PDom F m q => dirDeriv (rho F m hm q W k) A es Xs)
      (dirDeriv (remainderR F m hm W) A es Xs) := by
  have hρ := rho_smooth F m hm q W hE hS
  have sW := (tW F m hm hE hS).2.1
  have sH := fun h => (tH F m hm q W hE hS h).2.1
  have sE : SmoothSlices 6 (fE F m hm) := by
    rw [fE_eq F m hm q W]
    exact smoothSlices_sum _ fun k => hρ _
  have h1 : HasSum (fun t => dirDeriv (rho F m hm q W (Sum.inl t)) A es Xs)
      (dirDeriv (fW F m hm) A es Xs) := by
    have := ((tW F m hm hE hS).2.2.2 j hj1 hj A es Xs).2
    unfold Decomp.FormalDeriv at this
    simp only [rho_inl]
    exact this
  have h2 : HasSum (fun k : EDom F m => dirDeriv (rho F m hm q W (Sum.inr (Sum.inl k))) A es Xs)
      (dirDeriv (fE F m hm) A es Xs) := by
    rw [fE_eq F m hm q W, dirDeriv_sum _ (fun k => hρ _) hj]
    exact hasSum_fintype _
  have h3 : HasSum (fun p : Fin (q + 1) × (Pt (Torus (F.side m)) × Finset (Link ℤ)) =>
      dirDeriv (rho F m hm q W (Sum.inr (Sum.inr p))) A es Xs)
      (∑ h, -dirDeriv (fH F m q W h) A es Xs) := by
    refine hasSum_fin_prod fun h => ?_
    have := ((tH F m hm q W hE hS h).2.2.2 j hj1 hj A es Xs).2
    unfold Decomp.FormalDeriv at this
    simp only [rho_inr_inr, dirDeriv_neg]
    exact this.neg
  have e : (fun k : PDom F m q => dirDeriv (rho F m hm q W k) A es Xs) =
      Sum.elim (fun t => dirDeriv (rho F m hm q W (Sum.inl t)) A es Xs)
        (Sum.elim (fun k => dirDeriv (rho F m hm q W (Sum.inr (Sum.inl k))) A es Xs)
          (fun p => dirDeriv (rho F m hm q W (Sum.inr (Sum.inr p))) A es Xs)) := by
    funext k
    rcases k with t | k | p <;> rfl
  have v : dirDeriv (remainderR F m hm W) A es Xs = dirDeriv (fW F m hm) A es Xs +
      (dirDeriv (fE F m hm) A es Xs + ∑ h, -dirDeriv (fH F m q W h) A es Xs) := by
    rw [remainderR_eq, dirDeriv_add (smoothSlices_add sW sE)
      (smoothSlices_neg (smoothSlices_sum _ fun h => sH h)) hj,
      dirDeriv_add sW sE hj, dirDeriv_neg, dirDeriv_sum _ (fun h => sH h) hj,
      Finset.sum_neg_distrib, add_assoc]
  rw [e, v]
  exact h1.sum (h2.sum h3)

end YMFlow.M2.Proofs.Remainder
