module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial jets of finite-time integrals
Used in the weak inverse identification, P2:L2584, L2616–2624.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

variable {I : Type*} [Fintype I]

/-- Integrating smooth functions over a bounded time interval preserves polynomial
jet bounds, provided the bounds are uniform in time. -/
theorem finite_time_integral_jets
    (F : ℝ → (I → ℝ) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ z, Measurable (fun t => F t z))
    (hs : ∀ t ∈ Set.Icc 0 R, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (F t))
    (hb : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z t, t ∈ Set.Icc 0 R → ‖iteratedFDeriv ℝ r (F t) z‖ ≤ C * (1 + ‖z‖) ^ k) :
    let ν := volume.restrict (Set.Ioc 0 R)
    let V := fun z => ∫ t, F t z ∂ν
    Bg.HasPolynomialJets V ∧
    ∀ z r, Integrable (fun t => iteratedFDeriv ℝ r (F t) z) ν ∧
      iteratedFDeriv ℝ r V z = ∫ t, iteratedFDeriv ℝ r (F t) z ∂ν := by
  dsimp only
  let ν := volume.restrict (Set.Ioc 0 R)
  let V := fun z => ∫ t, F t z ∂ν
  change Bg.HasPolynomialJets V ∧ _
  choose C k hC h using hb
  have H (z : I → ℝ) (r : ℕ) :
      ContDiffOn ℝ r V (Metric.ball z 1) ∧
      ∀ j ≤ r, Integrable (fun t => iteratedFDeriv ℝ j (F t) z) ν ∧
        iteratedFDeriv ℝ j V z = ∫ t, iteratedFDeriv ℝ j (F t) z ∂ν := by
    let B := ∑ j ∈ range (r+1), C j * (2 + ‖z‖) ^ k j
    have hB : Integrable (fun _ : ℝ => B) ν := integrable_const _
    have hs' : ∀ᵐ t ∂ν, ContDiffOn ℝ r (F t) (Metric.ball z 1) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact ((hs t ⟨ht.1.le, ht.2⟩).of_le (by simp)).contDiffOn
    have hm' := Bg.IteratedFDerivMeasurable.proof ν r (Metric.ball z 1)
      (fun u t => F t u) Metric.isOpen_ball
      (fun u _ => (hm u).aestronglyMeasurable) hs'
    have hB' : ∀ᵐ t ∂ν, ContDiffOn ℝ r (F t) (Metric.ball z 1) ∧
        ∀ u ∈ Metric.ball z 1, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (F t) u‖ ≤ B := by
      filter_upwards [hs', ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
      refine ⟨ht, fun u hu j hj => ?_⟩
      have hu' : ‖u-z‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact (show dist u z < 1 from hu).le
      have hnorm : ‖u‖ ≤ 1 + ‖z‖ := (norm_le_norm_sub_add u z).trans
        (add_le_add_left hu' _)
      calc
        _ ≤ C j * (1 + ‖u‖) ^ k j := h j u t ⟨ht'.1.le, ht'.2⟩
        _ ≤ C j * (2 + ‖z‖) ^ k j := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (hC j)
        _ ≤ B := single_le_sum (f := fun j => C j * (2 + ‖z‖) ^ k j)
          (fun i _ => mul_nonneg (hC i) (by positivity))
          (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hjet := Bg.ParametricIntegralJet.proof ν r (Metric.ball z 1) (fun u t => F t u)
      (fun _ => B) Metric.isOpen_ball hB hm' hB'
    exact ⟨hjet.1, (hjet.2 z (Metric.mem_ball_self zero_lt_one)).1⟩
  have hInt : ∀ z r, Integrable (fun t => iteratedFDeriv ℝ r (F t) z) ν ∧
      iteratedFDeriv ℝ r V z = ∫ t, iteratedFDeriv ℝ r (F t) z ∂ν :=
    fun z r => (H z r).2 r le_rfl
  refine ⟨⟨?_, ?_⟩, hInt⟩
  · apply contDiff_iff_forall_nat_le.mpr
    intro r _
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (H z r).1.contDiffAt (Metric.ball_mem_nhds _ zero_lt_one)
  · intro r
    refine ⟨R * C r, k r, mul_nonneg hR (hC r), fun z => ?_⟩
    rw [(hInt z r).2]
    calc
      _ ≤ ∫ t, ‖iteratedFDeriv ℝ r (F t) z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _t : ℝ, C r * (1 + ‖z‖) ^ k r ∂ν := by
        apply integral_mono_ae (hInt z r).1.norm (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact h r z t ⟨ht.1.le, ht.2⟩
      _ = _ := by
        rw [integral_const, measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal hR, smul_eq_mul, mul_assoc]

variable [DecidableEq I]

theorem coordDeriv_eq_iterated (f : (I → ℝ) → ℝ) (z : I → ℝ) (c : I) :
    Bg.coordDeriv c f z =
      iteratedFDeriv ℝ 1 f z (fun _ => Pi.single c 1) :=
  by
    unfold Bg.coordDeriv
    rw [iteratedFDeriv_one_apply]

theorem coordDeriv2_eq_iterated (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (z : I → ℝ) (c : I) :
    Bg.coordDeriv c (Bg.coordDeriv c f) z =
      iteratedFDeriv ℝ 2 f z (fun _ => Pi.single c 1) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  unfold Bg.coordDeriv
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hfd.differentiable (by norm_num) z)
    (differentiableAt_const (Pi.single c (1 : ℝ) : I → ℝ))]
  simp [Fin.init]

/-- Integration commutes with the first two coordinate derivatives under the
finite-time jet hypotheses. -/
theorem coordDeriv_integral {ν : Measure ℝ} {F : ℝ → (I → ℝ) → ℝ}
    {V : (I → ℝ) → ℝ}
    (h : ∀ z r, Integrable (fun t => iteratedFDeriv ℝ r (F t) z) ν ∧
      iteratedFDeriv ℝ r V z = ∫ t, iteratedFDeriv ℝ r (F t) z ∂ν) (z : I → ℝ) (c : I) :
    Integrable (fun t => Bg.coordDeriv c (F t) z) ν ∧
    Bg.coordDeriv c V z = ∫ t, Bg.coordDeriv c (F t) z ∂ν := by
  simp_rw [coordDeriv_eq_iterated]
  refine ⟨?_, ?_⟩
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => I → ℝ)
      ℝ (fun _ => Pi.single c 1)).integrable_comp (h z 1).1
  · rw [(h z 1).2, ContinuousMultilinearMap.integral_apply (h z 1).1]

theorem coordDeriv2_integral {ν : Measure ℝ} {F : ℝ → (I → ℝ) → ℝ}
    {V : (I → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (hF : ∀ᵐ t ∂ν, ContDiff ℝ 2 (F t))
    (h : ∀ z r, Integrable (fun t => iteratedFDeriv ℝ r (F t) z) ν ∧
      iteratedFDeriv ℝ r V z = ∫ t, iteratedFDeriv ℝ r (F t) z ∂ν) (z : I → ℝ) (c : I) :
    Integrable (fun t => Bg.coordDeriv c (Bg.coordDeriv c (F t)) z) ν ∧
    Bg.coordDeriv c (Bg.coordDeriv c V) z =
      ∫ t, Bg.coordDeriv c (Bg.coordDeriv c (F t)) z ∂ν := by
  have heq : (fun t => iteratedFDeriv ℝ 2 (F t) z (fun _ => Pi.single c 1)) =ᵐ[ν]
      (fun t => Bg.coordDeriv c (Bg.coordDeriv c (F t)) z) := by
    filter_upwards [hF] with t ht using (coordDeriv2_eq_iterated _ ht _ _).symm
  refine ⟨?_, ?_⟩
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => I → ℝ)
      ℝ (fun _ => Pi.single c 1)).integrable_comp (h z 2).1).congr heq
  · rw [coordDeriv2_eq_iterated V hV, (h z 2).2,
      ContinuousMultilinearMap.integral_apply (h z 2).1]
    exact integral_congr_ae heq

end
end SigmaModel.EuclidVectorHeatTools
