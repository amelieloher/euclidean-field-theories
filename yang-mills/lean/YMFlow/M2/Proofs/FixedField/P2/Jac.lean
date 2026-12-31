module

public import YMFlow.M2.Proofs.FixedField.P1.Dd
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: the first derivative `J` of `log U_*` on `ℤ⁴`

`J(g,e)Y = Σ_α dirDeriv(⟨u_α, log U_*(e^·)_g⟩)(0)[e, Y] u_α` for a fine link `g` and a coarse link `e`, as a continuous
linear map (`Jm`, `Jm_apply`, `inner_Jm`). By x.critcoeff (`BoundZ` at order one, `V₀ = 1`) it decays:
`‖J(g,e)‖ ≤ C e^{-c|cell g - e|}` (`norm_Jm_le`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The derivative of the coordinate along the coarse link `e`, as a linear functional. -/
def lfun (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (g : Link ℤ) (α : LieIdx N) (e : Link ℤ) : Lie N →L[ℝ] ℝ :=
  continuousMultilinearCurryFin1 ℝ (Lie N) ℝ (ddForm (Lib.Taylor.Gα Ustar g α) 1 ![e])

/-- **`J(g,e)`**. -/
def Jm (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (g e : Link ℤ) : Lie N →L[ℝ] Lie N :=
  ∑ α, (lfun Ustar g α e).smulRight (lieBasis N α)

theorem lfun_apply {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {g : Link ℤ} {α : LieIdx N}
    (h : SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (e : Link ℤ) (Y : Lie N) :
    lfun Ustar g α e Y = dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![Y] := by
  unfold lfun
  rw [continuousMultilinearCurryFin1_apply, ddForm_apply h]
  congr 1
  funext i; fin_cases i; rfl

theorem Jm_apply {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {g : Link ℤ}
    (h : ∀ α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (e : Link ℤ) (Y : Lie N) :
    Jm Ustar g e Y = ∑ α, dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![Y] • lieBasis N α := by
  unfold Jm
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, lfun_apply (h _)]

theorem inner_Jm {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {g : Link ℤ}
    (h : ∀ α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (e : Link ℤ) (Y : Lie N) (α : LieIdx N) :
    inner ℝ (lieBasis N α) (Jm Ustar g e Y) = dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![Y] := by
  rw [Jm_apply h, inner_sum]
  simp only [inner_smul_right, YMFlow.Lib.Taylor.inner_basis]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ; simp [Matrix.one_apply_ne' hβ]
  · simp

theorem ptDiam_one_one (a b : Pt ℤ) : pdist a b ≤ ptDiam (Fin.append ![a] fun _ : Fin 1 => b) := by
  unfold ptDiam
  have h := Finset.le_sup (f := fun st : Fin (1 + 1) × Fin (1 + 1) =>
    pdist (Fin.append ![a] (fun _ : Fin 1 => b) st.1) (Fin.append ![a] (fun _ : Fin 1 => b) st.2))
    (Finset.mem_univ (Fin.castAdd 1 0, Fin.natAdd 1 0))
  have e1 : Fin.append ![a] (fun _ : Fin 1 => b) (Fin.castAdd 1 0) = a := Fin.append_left _ _ 0
  have e2 : Fin.append ![a] (fun _ : Fin 1 => b) (Fin.natAdd 1 0) = b := Fin.append_right _ _ 0
  rw [e1, e2] at h
  exact h

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem cfL_bound (hr' : 0 < r') {c₁ C₁ : ℝ} (hB : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (g : Link ℤ) (α : LieIdx N) :
    CoeffBound (Lib.Taylor.Gα Ustar g α) 0 ![cellZ K.b g.1] 1 c₁ C₁ :=
  (hB Ustar Cst Lst hfam 1 (YMFlow.Lib.Taylor.abs_one_lt K hr')).1 g α

theorem smooth_cfL (hr' : 0 < r') {c₁ C₁ : ℝ} (hB : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (g : Link ℤ) (α : LieIdx N) :
    SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0 :=
  (cfL_bound hr' hB hfam g α).1

theorem C₁_nonneg (hr' : 0 < r') {c₁ C₁ : ℝ} (hB : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (α : LieIdx N) : 0 ≤ C₁ := by
  have h := (cfL_bound hr' hB hfam ((0 : Pt ℤ), (0 : Dir)) α).2 ![((0 : Pt ℤ), (0 : Dir))] ![lieBasis N α]
  have h0 := (abs_nonneg _).trans h
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.prod_singleton, YMFlow.Lib.SUChart.norm_lieBasis, mul_one] at h0
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0

theorem abs_dd_le (hr' : 0 < r') {c₁ C₁ : ℝ} (hc₁ : 0 ≤ c₁) (hC₁ : 0 ≤ C₁)
    (hB : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (g : Link ℤ) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    |dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![Y]| ≤ C₁ * Real.exp (-(c₁ * pdist (cellZ K.b g.1) e.1)) * ‖Y‖ := by
  have h := (cfL_bound hr' hB hfam g α).2 ![e] ![Y]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.prod_singleton] at h
  refine h.trans ?_
  have h2 := ptDiam_one_one (cellZ K.b g.1) e.1
  have h3 : (pdist (cellZ K.b g.1) e.1 : ℝ) ≤ ptDiam (Fin.append ![cellZ K.b g.1] fun _ : Fin 1 => e.1) := by
    exact_mod_cast h2
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁) (norm_nonneg _)
  nlinarith

/-- **`‖J(g,e)‖ ≤ |α| C₁ e^{-c₁|cell g - e|}`**. -/
theorem norm_Jm_le (hr' : 0 < r') {c₁ C₁ : ℝ} (hc₁ : 0 ≤ c₁) (hC₁ : 0 ≤ C₁)
    (hB : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (g e : Link ℤ) :
    ‖Jm Ustar g e‖ ≤ Fintype.card (LieIdx N) * C₁ * Real.exp (-(c₁ * pdist (cellZ K.b g.1) e.1)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [Jm_apply (fun α => smooth_cfL hr' hB hfam g α)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α, ‖dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![Y] • lieBasis N α‖
      ≤ ∑ _α : LieIdx N, C₁ * Real.exp (-(c₁ * pdist (cellZ K.b g.1) e.1)) * ‖Y‖ := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul, YMFlow.Lib.SUChart.norm_lieBasis, mul_one, Real.norm_eq_abs]
        exact abs_dd_le hr' hc₁ hC₁ hB hfam g α e Y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end YMFlow.M2.Proofs.FixedField.P2
