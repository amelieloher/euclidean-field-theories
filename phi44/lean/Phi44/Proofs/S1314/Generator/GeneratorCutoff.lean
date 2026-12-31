module

public import Phi44.Proofs.S1314.Generator.CylinderCoordinates
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact cutoff approximation of the generator graph at paper line 4495. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Phi44.Proofs.Generator

private def cutoffBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := by norm_num

private def cutoffScale (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private theorem cutoffScale_pos (k : ℕ) : 0 < cutoffScale k := by unfold cutoffScale; positivity

private theorem cutoffScale_le (k : ℕ) : cutoffScale k ≤ 1 := by
  unfold cutoffScale
  rw [inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private def cutoffMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    E →L[ℝ] E :=
  cutoffScale k • ContinuousLinearMap.id ℝ E

private theorem cutoffMap_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ‖cutoffMap E k‖ ≤ 1 := by
  calc
    ‖cutoffMap E k‖ = |cutoffScale k| * ‖ContinuousLinearMap.id ℝ E‖ := norm_smul _ _
    _ ≤ |cutoffScale k| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ ≤ 1 := by rw [mul_one, abs_of_pos (cutoffScale_pos k)]; exact cutoffScale_le k

/-- Compactly supported smooth tests in the spins of (S) are in the fixed cylinder class. -/
public theorem compact_spinVec_cylinder {S : Finset Site} {f : EuclideanSpace ℝ S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsBoundedSmoothCylinder (f ∘ spinVec S) S := by
  let e := (Fintype.equivFin S).symm
  let L : (Fin (Fintype.card S) → ℝ) ≃L[ℝ] EuclideanSpace ℝ S :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : S => ℝ) e).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm
  have hfs := hf.comp L.contDiff
  have hcs := hc.comp_homeomorph L.toHomeomorph
  refine ⟨Fintype.card S, fun i => (e i).val, f ∘ L, fun i => (e i).property, hfs,
    fun k _ => ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := hcs.exists_bound_iteratedFDeriv hfs k
    exact ⟨C, hC k le_rfl⟩
  funext φ
  apply congrArg f
  apply WithLp.ofLp_injective 2
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  change φ (e j).val = (Equiv.piCongrLeft (fun _ : S => ℝ) e (fun i => φ (e i).val)) (e j)
  rw [Equiv.piCongrLeft_apply_apply]

private theorem itoDrift_continuous (S : Finset Site) (m g : ℝ) {f : EuclideanSpace ℝ S → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (itoCylinderDrift S m g f) := by
  have hP : Continuous (spinVec S) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (i : Site))
  have hd : Continuous (fun φ => spinVec S (langevinDrift m g φ)) := by
    refine hP.comp (continuous_pi fun i => ?_)
    unfold langevinDrift latticeLaplacian
    fun_prop
  unfold itoCylinderDrift
  have hD := (hf.continuous_fderiv (by norm_num)).comp hP
  have hD₂ := ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp hP
  exact (hD.clm_apply hd).add (continuous_finsetSum _ fun _ _ =>
    (hD₂.clm_apply continuous_const).clm_apply continuous_const)

private theorem itoDrift_le (S : Finset Site) (m g : ℝ) {f : EuclideanSpace ℝ S → ℝ}
    (φ : Field) {B : ℝ} (_hB : 0 ≤ B)
    (h₁ : ‖iteratedFDeriv ℝ 1 f (spinVec S φ)‖ ≤ B)
    (h₂ : ‖iteratedFDeriv ℝ 2 f (spinVec S φ)‖ ≤ B) :
    ‖itoCylinderDrift S m g f φ‖ ≤ B * (‖spinVec S (langevinDrift m g φ)‖ + S.card) := by
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  let e := EuclideanSpace.basisFun S ℝ
  have he (i : S) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have hh (i : S) :
      ‖fderiv ℝ (fderiv ℝ f) (spinVec S φ) (e i) (e i)‖ ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (spinVec S φ) (e i)‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (spinVec S φ)‖ * ‖e i‖) * ‖e i‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ B := by simpa only [he, mul_one] using h₂
  unfold itoCylinderDrift
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (mul_add _ _ _).symm
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  · calc
      _ ≤ ∑ i : S, ‖fderiv ℝ (fderiv ℝ f) (spinVec S φ) (e i) (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : S, B := Finset.sum_le_sum fun i _ => hh i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]

private theorem eLpNorm_limit_from_envelope {μ : Measure Field} (a : ℕ → Field → ℝ) (b : Field → ℝ)
    (hm : ∀ k, AEStronglyMeasurable (a k) μ) (hmb : AEStronglyMeasurable b μ)
    (W : Field → ℝ) (hW : MemLp W 2 μ)
    (ha : ∀ k φ, ‖a k φ‖ ≤ W φ) (hb : ∀ φ, ‖b φ‖ ≤ W φ)
    (hlim : ∀ φ, ∀ᶠ k in atTop, a k φ = b φ) :
    Tendsto (fun k => eLpNorm (a k - b) 2 μ) atTop (𝓝 0) := by
  let h (k : ℕ) (φ : Field) := ‖a k φ - b φ‖ₑ ^ (2 : ℝ)
  let D (φ : Field) := ENNReal.ofReal ((2 * W φ) ^ 2)
  have hD : ∫⁻ φ, D φ ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.const_mul 2).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hme (k : ℕ) : AEMeasurable (h k) μ :=
    ((hm k).sub hmb).enorm.pow_const _
  have hdom (k : ℕ) : ∀ᵐ φ ∂μ, h k φ ≤ D φ := ae_of_all _ fun φ => by
    have H := (norm_sub_le (a k φ) (b φ)).trans (add_le_add (ha k φ) (hb φ))
    change ‖a k φ - b φ‖ₑ ^ (2 : ℝ) ≤ _
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [H]) _)
  have hconv : ∀ᵐ φ ∂μ, Tendsto (fun k => h k φ) atTop (𝓝 0) := ae_of_all _ fun φ =>
    tendsto_const_nhds.congr' ((hlim φ).mono fun k hk => by simp only [h, hk, sub_self, enorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hI := tendsto_lintegral_of_dominated_convergence' D hme hdom hD hconv
  rw [lintegral_zero] at hI
  have hpow : Tendsto (fun k => (∫⁻ φ, h k φ ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hI
  refine hpow.congr fun k => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ((hm k).sub hmb)]
  norm_num [h, Pi.sub_apply]

end Phi44.Proofs.Generator
