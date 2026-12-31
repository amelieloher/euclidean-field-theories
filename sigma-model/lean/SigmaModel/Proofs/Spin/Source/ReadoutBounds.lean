module

public import SigmaModel.Proofs.Spin.Contraction.SourceDifferential
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.Linear.Selected

/-!
# Global estimates for the harmonic chart readout
L3472–L3475. The clipped chart has bounded spin readouts and velocities
on the entire coordinate space, including the Gaussian tail.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction SpinLinearBounds

/-- An ambient site norm is bounded in terms of the supremum of its coordinates. -/
theorem site_coord_norm_le {X : Type} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (z : X × Fin n → ℝ) (x : X) :
    ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ (n : ℝ) * ‖z‖ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg z))]
  apply Real.sqrt_le_sqrt
  calc
    ∑ j : Fin n, ‖z (x,j)‖ ^ 2 ≤ ∑ _ : Fin n, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z (x,j)) _
    _ = (n : ℝ) * ‖z‖ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by norm_num)) (sq_nonneg _)
    _ = ((n : ℝ) * ‖z‖) ^ 2 := by ring

/-- Uniform norm and directional derivative bounds for a test of a finite weighted row. -/
theorem chart_readout_global (n l : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {X : Type} [Fintype X] (e : Sph n) (g σ : ℝ), 0 < σ →
        |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ p : X → ℝ, (∑ x, |p x|) ≤ K →
        let F := fun z => spinLinear (n := n) l p
          (fun x => spinChartReadAmbient e g σ z x)
        ContDiff ℝ 1 F ∧ ∀ z h, ‖F z‖ ≤ 1 ∧
          ‖fderiv ℝ F z h‖ ≤ B * |g| * ‖h‖ := by
  obtain ⟨D, hD, HD⟩ := selected_deriv_bound (n := n) l hn K
  obtain ⟨V, hV, HV⟩ := site_velocity_bound n
  refine ⟨1 + D * K * V * n, by linarith [show 0 ≤ D * K * V * n by positivity], ?_⟩
  intro X _ e g σ hσ hg p hp F
  let R := fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)
  have hR : ContDiff ℝ 1 R := by
    have heq : R = fun z => ambientChartReadout g σ ((e : Amb n), z) :=
      funext fun z => (ambientChartReadout_agrees e hσ (hg.trans_lt (by norm_num)) z).symm
    rw [heq]
    exact (ambientChartReadout_smooth hσ (hg.trans_lt (by norm_num))).comp
      (contDiff_const.prodMk contDiff_id)
  have hF : ContDiff ℝ 1 F := (spinLinear_smooth (n := n) (l := l) hn p).comp hR
  refine ⟨hF, fun z h => ⟨?_, ?_⟩⟩
  · unfold F spinLinear
    rw [norm_smul, Real.norm_of_nonneg (SelectorFlatDeriv.proof.2.1 _).1]
    exact (mul_le_mul_of_nonneg_left (norm_harmonic_le _ _)
      (SelectorFlatDeriv.proof.2.1 _).1).trans (by simpa using (SelectorFlatDeriv.proof.2.1 _).2)
  · let A : (X → Amb n) →L[ℝ] Amb n := ∑ i, p i • ContinuousLinearMap.proj i
    have hA (q : X → Amb n) : A q = ∑ x, p x • q x := by
      simp [A]
    have hcomp : spinLinear (n := n) l p = selectedHarmonic l ∘ A := by
      funext q
      simp [Function.comp_apply, hA, selectedHarmonic, spinLinear]
    have hd := source_derivative_readout e hσ hg (spinLinear (n := n) l p)
      (spinLinear_smooth hn p) id z h
    dsimp only [id_eq] at hd
    rw [hd, hcomp, fderiv_comp _ ((selected_smooth l hn).differentiable one_ne_zero _)
      A.differentiableAt, A.fderiv, ContinuousLinearMap.comp_apply]
    have hm : ‖A (R z)‖ ≤ K := by
      rw [hA]
      exact (norm_sum_le _ _).trans
        (by simpa [R, ambientConfig, norm_smul, Real.norm_eq_abs] using hp)
    have hv : ‖A (siteReadoutVelocity e g σ z h)‖ ≤ K * (V * |g| * (n * ‖h‖)) := by
      rw [hA]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ ∑ x, |p x| * (V * |g| * (n * ‖h‖)) := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left ((HV e g σ hσ hg z h x).2.trans
            (mul_le_mul_of_nonneg_left (site_coord_norm_le (by omega : 1 ≤ n) h x)
              (by positivity))) (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.sum_mul]; gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (HD _ hm) hv (norm_nonneg _) hD.le).trans (by
        nlinarith only [mul_nonneg (abs_nonneg g) (norm_nonneg h)]))

end SigmaModel.SpinSource
