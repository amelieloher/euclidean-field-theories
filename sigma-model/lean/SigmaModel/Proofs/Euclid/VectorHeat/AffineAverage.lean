module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Euclid.Covariance.HeatTools
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Averaging a smooth function of an affine random input
For EuclidVectorHeatEquation, P2:L2581–2584, L2635.
Polynomial bounds on every derivative and finite moments of the random
translation provide uniform bounds on the averaged jets.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

variable {E F G Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The integrated jets of a polynomial-growth smooth map evaluated at a
bounded linear image plus random translation obey polynomial growth.
The target may be a Banach space of continuous paths. -/
theorem affine_average_jets (H : F → G) (L : E →L[ℝ] F) (a : Ω → F)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hJ : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ y, ‖iteratedFDeriv ℝ r H y‖ ≤ C * (1+‖y‖)^k)
    (hm : ∀ z, AEStronglyMeasurable (fun ξ => H (L z + a ξ)) μ)
    (m : Ω → ℝ) (hm0 : ∀ ξ, 0 ≤ m ξ) (ha : ∀ ξ, ‖a ξ‖ ≤ m ξ)
    (hmem : ∀ k : ℕ, MemLp m (k : ℝ≥0∞) μ) :
    let V := fun z => ∫ ξ, H (L z + a ξ) ∂μ
    (∀ z, Integrable (fun ξ => H (L z + a ξ)) μ) ∧
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        ∀ z, ‖iteratedFDeriv ℝ r V z‖ ≤ C*(1+‖z‖)^k := by
  dsimp only
  let A (z : E) (ξ : Ω) := H (L z + a ξ)
  let V z := ∫ ξ, A z ξ ∂μ
  have hA (ξ : Ω) : ContDiff ℝ (⊤ : ℕ∞) (A · ξ) :=
    hH.comp (L.contDiff.add contDiff_const)
  choose C k hC hbound using hJ
  let D (r : ℕ) := C r * (1+‖L‖)^k r * ‖L‖^r
  have hD (r : ℕ) : 0 ≤ D r := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (hC r) (by positivity)) (by positivity)
  have hgrowth (r : ℕ) (z : E) (ξ : Ω) :
      ‖iteratedFDeriv ℝ r (A · ξ) z‖ ≤ D r*(1+‖z‖)^k r*(1+m ξ)^k r := by
    change ‖iteratedFDeriv ℝ r ((fun y => H (y + a ξ)) ∘ L) z‖ ≤ _
    have hHa : ContDiff ℝ (⊤ : ℕ∞) (fun y => H (y + a ξ)) :=
      hH.comp (contDiff_id.add contDiff_const)
    rw [L.iteratedFDeriv_comp_right hHa z (by simp),
      iteratedFDeriv_comp_add_right]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    have hnorm : 1 + ‖L z + a ξ‖ ≤ (1+‖L‖)*(1+‖z‖)*(1+m ξ) := by
      have h := (norm_add_le (L z) (a ξ)).trans (add_le_add (L.le_opNorm z) (ha ξ))
      have hbase : 1+‖L‖*‖z‖+m ξ ≤ (1+‖L‖)*(1+‖z‖)*(1+m ξ) := by
        have h1 : 1 ≤ (1+‖L‖)*(1+‖z‖) := one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right h1 (hm0 ξ)
        nlinarith [norm_nonneg L, norm_nonneg z]
      linarith only [h, hbase]
    calc
      _ ≤ (C r * (1+‖L z+a ξ‖)^k r) * ‖L‖^r :=
        mul_le_mul_of_nonneg_right (hbound r _) (by positivity)
      _ ≤ (C r * ((1+‖L‖)*(1+‖z‖)*(1+m ξ))^k r) * ‖L‖^r := by
        gcongr
        exact hC r
      _ = _ := by dsimp [D]; rw [mul_pow, mul_pow]; ring
  have hpow (r : ℕ) : Integrable (fun ξ => (1+m ξ)^k r) μ :=
    EuclidCovariance.integrable_shifted_power hmem hm0 1 zero_le_one _
  have hi (z : E) : Integrable (A z) μ := by
    apply ((hpow 0).const_mul (D 0 * (1+‖z‖)^k 0)).mono' (hm z)
    exact ae_of_all _ fun ξ => by simpa only [norm_iteratedFDeriv_zero] using hgrowth 0 z ξ
  have hlocal (z : E) (r : ℕ) :
      ContDiffOn ℝ r V (Metric.ball z 1) ∧
      (Integrable (fun ξ => iteratedFDeriv ℝ r (A · ξ) z) μ ∧
        iteratedFDeriv ℝ r V z = ∫ ξ, iteratedFDeriv ℝ r (A · ξ) z ∂μ) := by
    let B ξ := ∑ j ∈ range (r+1), D j*(2+‖z‖)^k j*(1+m ξ)^k j
    have hB : Integrable B μ := integrable_finsetSum _ fun j _ => (hpow j).const_mul _
    have hs : ∀ᵐ ξ ∂μ, ContDiffOn ℝ r (A · ξ) (Metric.ball z 1) :=
      ae_of_all _ fun ξ => ((hA ξ).of_le (by simp)).contDiffOn
    have hm' := Bg.IteratedFDerivMeasurable.proof μ r (Metric.ball z 1) A
      Metric.isOpen_ball (fun x _ => hm x) hs
    have hb' : ∀ᵐ ξ ∂μ, ContDiffOn ℝ r (A · ξ) (Metric.ball z 1) ∧
        ∀ y ∈ Metric.ball z 1, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (A · ξ) y‖ ≤ B ξ := by
      filter_upwards [hs] with ξ hξ
      refine ⟨hξ,fun y hy j hj => ?_⟩
      have hy' : ‖y-z‖ ≤ 1 := by rw [← dist_eq_norm]; exact (show dist y z < 1 from hy).le
      have hyb := (norm_le_norm_sub_add y z).trans (add_le_add_left hy' ‖z‖)
      calc
        _ ≤ _ := hgrowth j y ξ
        _ ≤ D j*(2+‖z‖)^k j*(1+m ξ)^k j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (hD j))
            (pow_nonneg (add_nonneg zero_le_one (hm0 ξ)) _)
        _ ≤ B ξ := single_le_sum (f := fun j => D j*(2+‖z‖)^k j*(1+m ξ)^k j)
          (fun j _ => mul_nonneg (mul_nonneg (hD j) (by positivity))
            (pow_nonneg (add_nonneg zero_le_one (hm0 ξ)) _)) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have h := Bg.ParametricIntegralJet.proof μ r (Metric.ball z 1) A B
      Metric.isOpen_ball hB hm' hb'
    exact ⟨h.1, (h.2 z (Metric.mem_ball_self zero_lt_one)).1 r le_rfl⟩
  refine ⟨hi, ?_, fun r => ?_⟩
  · apply contDiff_iff_forall_nat_le.mpr
    intro r _
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (hlocal z r).1.contDiffAt (Metric.ball_mem_nhds _ zero_lt_one)
  · let M := ∫ ξ, (1+m ξ)^k r ∂μ
    have hM : 0 ≤ M := integral_nonneg fun ξ => pow_nonneg (add_nonneg zero_le_one (hm0 ξ)) _
    refine ⟨D r*M,k r,mul_nonneg (hD r) hM,fun z => ?_⟩
    change ‖iteratedFDeriv ℝ r V z‖ ≤ _
    rw [(hlocal z r).2.2]
    calc
      _ ≤ ∫ ξ, ‖iteratedFDeriv ℝ r (A · ξ) z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, D r*(1+‖z‖)^k r*(1+m ξ)^k r ∂μ :=
        integral_mono (hlocal z r).2.1.norm ((hpow r).const_mul _) (hgrowth r z)
      _ = _ := by rw [integral_const_mul]; dsimp [M]; ring

end
end SigmaModel.EuclidVectorHeatTools
