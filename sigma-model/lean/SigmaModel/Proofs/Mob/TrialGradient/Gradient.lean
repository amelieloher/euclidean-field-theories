module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The disjoint-cell gradient energy of l.mob.trials/ii, L5535–L5539. -/

public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace SigmaModel.MobTrialGradientProof

noncomputable section

theorem gradient_norm_sq {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F) :
    ‖mobTrialGradient ν F‖ ^ 2 =
      ∫ q, ∑ a : ι × Fin n, ‖fderiv ℝ F (ambient q) (FormCalc.frame q a)‖ ^ 2 ∂ν := by
  classical
  let S := Bg.FiniteGap.scalarTest F hF
  have h := ((Bg.SmoothFormClass.proof ℂ ι n 0 S (fun _ => 1)).2.2 ν).2.1
  have he : S.ext (fun _ => 1) =
      fun q I => fderiv ℝ F (ambient q) (FormCalc.frame q (I 0)) := by
    funext q I
    exact Bg.FiniteGap.scalarTest_ext F hF q I
  rw [he] at h
  change ((mobTrialGradient ν F).val : Config ι n → _) =ᵐ[ν] _ at h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change RCLike.re ⟪(mobTrialGradient ν F).val, (mobTrialGradient ν F).val⟫_ℂ = _
  rw [L2.inner_def]
  have hI : (∫ q, ⟪(mobTrialGradient ν F).val q,
      (mobTrialGradient ν F).val q⟫_ℂ ∂ν) =
      ∫ q, ((∑ a : ι × Fin n,
        ‖fderiv ℝ F (ambient q) (FormCalc.frame q a)‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    apply integral_congr_ae
    filter_upwards [h] with q hq
    rw [show (mobTrialGradient ν F).val q = _ from hq, inner_self_eq_norm_sq_to_K]
    change ((‖FormCalc.arr (𝕜 := ℂ) (fun I : FormCalc.Idx ι n 1 =>
      fderiv ℝ F (ambient q) (FormCalc.frame q (I 0)))‖ : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [FormCalc.arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
      PiLp.toLp_apply]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ι × Fin n))
    intro I
    change ‖(1 : ℂ) * fderiv ℝ F (ambient q) (FormCalc.frame q (I 0))‖ ^ 2 = _
    rw [one_mul]
    rfl
  rw [hI, integral_complex_ofReal]
  rfl

/-- Reading one part of a disjoint finite partition is a continuous linear map. -/
@[expose] def cellRead {ι D X : Type} [Fintype ι] [Fintype X] {n : ℕ}
    (e : D × X ≃ ι) (d : D) : (ι → Amb n) →L[ℝ] (X → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (e (d, x))

theorem cellRead_frame {ι D X : Type} [Fintype ι] [Fintype X] [DecidableEq D] {n : ℕ}
    (e : D × X ≃ ι) (d d' : D) (q : Config ι n) (a : X × Fin n) :
    cellRead e d (FormCalc.frame q (e (d', a.1), a.2)) =
      if d = d' then FormCalc.frame (fun x => q (e (d,x))) a else 0 := by
  classical
  funext x
  by_cases hd : d = d'
  · subst d'
    by_cases hx : x = a.1
    · subst x
      simp [cellRead, FormCalc.frame, FormCalc.ambFrame, ambient]
    · have hn : e (d,x) ≠ e (d,a.1) := fun h => hx (congrArg Prod.snd (e.injective h))
      simp [cellRead, FormCalc.frame, FormCalc.ambFrame, Pi.single_eq_of_ne hx,
        Pi.single_eq_of_ne hn]
  · have hn : e (d,x) ≠ e (d',a.1) := fun h => hd (congrArg Prod.fst (e.injective h))
    simp [cellRead, FormCalc.frame, FormCalc.ambFrame, hd, hn]

private def firstCLM {n : ℕ} (hn : 0 < n) : Amb n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj ⟨0, hn⟩)

private theorem firstCLM_apply {n : ℕ} (hn : 0 < n) (v : Amb n) :
    firstCLM hn v = (firstCoord v : ℂ) := by
  simp [firstCLM, firstCoord, hn]

theorem disjoint_gradient_sum {ι D X : Type} [Fintype ι] [Fintype D] [Fintype X] {n : ℕ}
    (hn : 0 < n) (e : D × X ≃ ι) (y : (X → Amb n) → Amb n)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder y) (w : D → ℂ) (q : Config ι n) :
    let F := fun u : ι → Amb n => ∑ d, w d * (firstCoord (y (cellRead e d u)) : ℂ)
    (∑ a : ι × Fin n, ‖fderiv ℝ F (ambient q) (FormCalc.frame q a)‖ ^ 2) =
      ∑ d : D, ‖w d‖ ^ 2 * ∑ a : X × Fin n,
        (mobJacobian y (fun x => q (e (d,x))) ⟨0, hn⟩ a) ^ 2 := by
  classical
  dsimp only
  let f (d : D) := fun u : ι → Amb n => w d * firstCLM hn (y (cellRead e d u))
  have hf (d : D) : ContDiff ℝ Bg.FiniteGap.SmoothOrder (f d) :=
    contDiff_const.mul ((firstCLM hn).contDiff.comp (hy.comp (cellRead e d).contDiff))
  simp_rw [← firstCLM_apply hn]
  change (∑ a : ι × Fin n, ‖fderiv ℝ (fun u => ∑ d, f d u) (ambient q)
    (FormCalc.frame q a)‖ ^ 2) = _
  rw [fderiv_fun_sum (fun d _ => (hf d).differentiable (by simp) _)]
  let E : (D × (X × Fin n)) ≃ (ι × Fin n) :=
    (Equiv.prodAssoc D X (Fin n)).symm.trans (Equiv.prodCongr e (Equiv.refl _))
  rw [← E.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hfd (d' : D) : fderiv ℝ (f d') (ambient q)
      (FormCalc.frame q (e (d,a.1), a.2)) =
      if d' = d then w d * (mobJacobian y (fun x => q (e (d,x))) ⟨0,hn⟩ a : ℂ)
      else 0 := by
    have h1 := (hy.differentiable (by simp) (cellRead e d' (ambient q))).hasFDerivAt.comp
      (ambient q) (cellRead e d').hasFDerivAt
    have h2 := ((firstCLM hn).hasFDerivAt.comp (ambient q) h1).const_mul (w d')
    have he := h2.fderiv
    change fderiv ℝ (f d') (ambient q) = _ at he
    rw [he]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      cellRead_frame]
    split_ifs with hd
    · subst d'
      rfl
    · simp
  change ‖(∑ d' : D, fderiv ℝ (f d') (ambient q))
      (FormCalc.frame q (e (d,a.1), a.2))‖ ^ 2 = _
  rw [_root_.sum_apply]
  simp_rw [hfd]
  simp [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end

end SigmaModel.MobTrialGradientProof
