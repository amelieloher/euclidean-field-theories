module

public import SigmaModel.Proofs.Spin.Divergence.ChartField
public import SigmaModel.Proofs.Spin.Divergence.ProjectedTrace

/-!
# Derivative of the input cutoff

L3360–L3364. All cutoff factors lie between zero and one, and the
differential of their product has a site-sum bound.
-/

public section

open scoped RealInnerProductSpace Topology NNReal
open Filter

namespace SigmaModel.SpinDivergence.ChartTransfer

open Bg LiftFlatScore LiftPushforward

noncomputable section

theorem cutoff_factor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (σ : ℝ), 1 ≤ σ →
      ∀ z v : Amb n,
        DifferentiableAt ℝ (fun x : Amb n => descendingCutoff 1 2 (‖x‖/σ^16)) z ∧
        |fderiv ℝ (fun x : Amb n => descendingCutoff 1 2 (‖x‖/σ^16)) z v| ≤ C*‖v‖ := by
  obtain ⟨C,hC,h⟩ := RescaledCutoff.proof 1
  obtain ⟨hs,hr,hone,_,hder⟩ := h 1 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n σ hσ z v
  let f := fun x : Amb n => descendingCutoff 1 2 (‖x‖/σ^16)
  have hσ' : 0 < σ^16 := by positivity
  have hdiff : Differentiable ℝ (descendingCutoff 1 2) := hs.differentiable (by simp)
  have hL : LipschitzWith ⟨C,hC.le⟩ (descendingCutoff 1 2) := by
    apply lipschitzWith_of_nnnorm_deriv_le hdiff
    intro x
    change |deriv (descendingCutoff 1 2) x| ≤ C
    simpa [iteratedDeriv_one, show (2 : ℝ)-1 = 1 by norm_num] using hder x
  have hnorm : LipschitzWith 1 (fun x : Amb n => ‖x‖/σ^16) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hσ']
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hσ)).trans
      (by simpa [dist_eq_norm] using abs_norm_sub_norm_le x y)
  have hf : LipschitzWith ⟨C,hC.le⟩ f := by
    have hh := hL.comp hnorm
    let Cn : NNReal := ⟨C,hC.le⟩
    change LipschitzWith (Cn*1) f at hh
    rw [mul_one] at hh
    exact hh
  have hdf : DifferentiableAt ℝ f z := by
    by_cases hz : z = 0
    · apply differentiableAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq
      have hn : ∀ᶠ w : Amb n in 𝓝 z, ‖w‖ < σ^16 :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const
          (by rw [hz,norm_zero]; exact hσ')
      filter_upwards [hn] with w hw
      exact hone _ ((div_le_iff₀ hσ').mpr (by simpa using hw.le))
    · have hn : ContDiffAt ℝ 1 (fun x : Amb n => ‖x‖/σ^16) z :=
        (contDiffAt_id.norm ℝ hz).div_const _
      exact hdiff.differentiableAt.comp z (hn.differentiableAt one_ne_zero)
  refine ⟨hdf,?_⟩
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

theorem cutoff_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {X G : Type} [Fintype X] {n : ℕ}
      (D : ChartTransfer X G n) (z v : X × Fin n → ℝ),
      |fderiv ℝ D.cutoff z v| ≤ C*∑ x : X, ‖siteVector x v‖ := by
  obtain ⟨C,hC,h⟩ := cutoff_factor_bound
  refine ⟨C,hC,?_⟩
  classical
  intro X G _ n D z v
  let f := fun x (w : X × Fin n → ℝ) => descendingCutoff 1 2 (‖siteVector x w‖/D.σ^16)
  have hF (x : X) := h D.σ (by linarith [D.sigma_ge]) (siteVector x z) (siteVector x v)
  have hd (x : X) : DifferentiableAt ℝ (f x) z :=
    (hF x).1.comp z (siteVector x).differentiableAt
  have hb (x : X) : |fderiv ℝ (f x) z v| ≤ C*‖siteVector x v‖ := by
    have he := (hF x).1.hasFDerivAt.comp z (siteVector x).hasFDerivAt
    change HasFDerivAt (f x) _ z at he
    rw [he.fderiv,ContinuousLinearMap.comp_apply]
    exact (hF x).2
  obtain ⟨_,_,hcut⟩ := RescaledCutoff.proof 0
  have hr (x : X) : 0 ≤ f x z ∧ f x z ≤ 1 := (hcut 1 2 (by norm_num)).2.1 _
  change |fderiv ℝ (fun w => ∏ x, f x w) z v| ≤ _
  rw [fderiv_finsetProd (fun x _ => hd x),_root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [_root_.smul_apply, smul_eq_mul,abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun y _ => (hr y).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀
    (fun y _ => (hr y).1) (fun y _ => (hr y).2))).trans (hb x)

end

end SigmaModel.SpinDivergence.ChartTransfer
