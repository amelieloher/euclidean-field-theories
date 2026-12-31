module

public import SigmaModel.Statements.Euclid.Response
public import Mathlib.Analysis.Calculus.MeanValue

/-! Coordinate drift estimates for EuclidParamFlowExists, P2:L2625–2635. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set
open scoped NNReal

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}

omit [DecidableEq κ] in
theorem grad_smooth (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (κ → ℝ) × EuclidCoords ι d =>
      euclidGrad (W p.1) p.2) (U ×ˢ univ) := by
  have ho : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
  rw [contDiffOn_pi]
  intro c
  have hD := hW.fderiv_of_isOpen ho (m := (⊤ : ℕ∞)) (by simp)
  have hD' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => fderiv ℝ (Function.uncurry W) p (0, Pi.single c 1)) (U ×ˢ univ) :=
    hD.clm_apply contDiffOn_const
  refine hD'.congr ?_
  intro p hp
  have hd := (hW.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hin : HasFDerivAt (fun z : EuclidCoords ι d => (p.1,z))
      (ContinuousLinearMap.inr ℝ (κ → ℝ) (EuclidCoords ι d)) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hf := hd.hasFDerivAt.comp p.2 hin
  change Bg.coordDeriv c (W p.1) p.2 = _
  have h' : HasFDerivAt (W p.1) _ p.2 := hf
  rw [Bg.coordDeriv, h'.fderiv]
  rfl

theorem grad_lipschitz {V : EuclidCoords ι d → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) {K : ℝ≥0}
    (hK : ∀ z c e, |euclidHess V z c e| ≤ K) :
    LipschitzWith (Fintype.card (EuclidCoord ι d) * K) (euclidGrad V) := by
  have hg : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (Bg.coordDeriv c V) := fun c =>
    (hV.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd : Differentiable ℝ (euclidGrad V) := differentiable_pi.mpr
    (fun c => (hg c).differentiable (by simp))
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) hd
  intro z
  change ‖fderiv ℝ (euclidGrad V) z‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound
  · exact NNReal.coe_nonneg _
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg v))).mpr
  intro c
  have heq : fderiv ℝ (euclidGrad V) z v c =
      fderiv ℝ (Bg.coordDeriv c V) z v := by
    have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) c)
      |>.hasFDerivAt.comp z (hd z).hasFDerivAt
    exact congrArg (fun L : EuclidCoords ι d →L[ℝ] ℝ => L v) hh.fderiv.symm
  rw [heq]
  have hv : v = ∑ e, v e • Pi.single e 1 := by
    ext e
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    ‖∑ e, v e * euclidHess V z c e‖ ≤ ∑ e, ‖v e * euclidHess V z c e‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : EuclidCoord ι d, ‖v‖ * (K : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_mul, Real.norm_eq_abs (euclidHess V z c e)]
      exact mul_le_mul (norm_le_pi_norm v e) (hK z c e) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end

end SigmaModel.EuclidParamFlowTools
