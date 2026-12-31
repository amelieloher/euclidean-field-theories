module

public import Phi44.Proofs.S1314.Generator.Pairing
import all Phi44.Proofs.S1314.Generator.Pairing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Continuity of the Laplace pairing with respect to the two scalar (L^2) arguments. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace Topology

namespace Phi44.Proofs.Generator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {φ : ℝ → Ω → Field} {μ : Measure Field}

/-- The time pairing integrated against the decaying exponential. -/
@[expose] public def laplacePairing {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field)
    (P : Measure Ω) (s : ℝ) (G F : Field → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-s * t) * timePairing φ P G F t

variable (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
  (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0))

include hφ

/-- The subtracted initial observables give the difference of the pairings. -/
private theorem pairing_sub_initial (F G H : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P (G - H : L2 μ) F t = timePairing φ P G F t - timePairing φ P H F t := by
  rw [timePairing, timePairing, timePairing, ← integral_sub
    (product_integrable hφ F G ht) (product_integrable hφ F H ht)]
  apply integral_congr_ae
  filter_upwards [law_ae (hφ 0 le_rfl) (Lp.coeFn_sub G H)] with w hw
  rw [Pi.sub_apply] at hw
  rw [hw, sub_mul]

/-- Pullbacks of almost-everywhere equal observables agree in the time pairing. -/
public theorem time_pairing_congr_law {t : ℝ} (ht : 0 ≤ t)
    {G G' F F' : Field → ℝ} (hG : G =ᵐ[μ] G') (hF : F =ᵐ[μ] F') :
    timePairing φ P G F t = timePairing φ P G' F' t := by
  apply integral_congr_ae
  filter_upwards [law_ae (hφ 0 le_rfl) hG, law_ae (hφ t ht) hF] with w h₁ h₂
  rw [h₁, h₂]

/-- Scalar multiplication in the time-dependent observable. -/
public theorem time_pairing_smul_l2 (G F : L2 μ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P G (a • F : L2 μ) t = a * timePairing φ P G F t := by
  rw [timePairing, timePairing, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [law_ae (hφ t ht) (Lp.coeFn_smul a F)] with w hw
  rw [hw, Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtraction in the time-dependent observable. -/
public theorem time_pairing_sub_l2 (F H G : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P G (F - H : L2 μ) t =
      timePairing φ P G F t - timePairing φ P G H t :=
  pairing_sub hφ F H G ht

variable [IsProbabilityMeasure P] [IsFiniteMeasure μ]

include hc

/-- A stationary continuous process has continuous time pairings on the positive half-line. -/
public theorem time_pairing_continuous_l2 (F G : L2 μ) :
    ContinuousOn (timePairing φ P G F) (Ici 0) :=
  pairing_continuous hφ hc F G

/-- The Laplace pairing is bounded by the product of the two norms divided by the decay rate. -/
public theorem laplace_pairing_norm_le (s : ℝ) (hs : 0 < s) (F G : L2 μ) :
    ‖laplacePairing φ P s G F‖ ≤ (‖G‖ * ‖F‖) / s := by
  have hI := (laplace_pairing_integrable hφ hc F G s hs).2
  have hJ := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const (‖G‖ * ‖F‖)
  unfold laplacePairing
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hI.norm hJ ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := 0))] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pairing_bound hφ F G ht.le) (Real.exp_nonneg _)
  · rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hs) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring

/-- The Laplace pairing is continuous in the initial observable. -/
public theorem laplace_pairing_continuous_initial (s : ℝ) (hs : 0 < s) (F : L2 μ) :
    Continuous (fun G : L2 μ => laplacePairing φ P s G F) := by
  have he (G H : L2 μ) : laplacePairing φ P s (G - H : L2 μ) F =
      laplacePairing φ P s G F - laplacePairing φ P s H F := by
    unfold laplacePairing
    rw [← integral_sub (laplace_pairing_integrable hφ hc F G s hs).2
      (laplace_pairing_integrable hφ hc F H s hs).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := 0))] with t ht
    change _ = Real.exp (-s * t) * timePairing φ P G F t -
      Real.exp (-s * t) * timePairing φ P H F t
    rw [pairing_sub_initial hφ F G H ht.le, mul_sub]
  apply (LipschitzWith.of_dist_le_mul (K := (‖F‖ / s).toNNReal) fun G H => ?_).continuous
  rw [dist_eq_norm, ← he, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (laplace_pairing_norm_le hφ hc s hs F (G - H)).trans_eq (by ring)

/-- The Laplace pairing is continuous in the time-dependent observable. -/
public theorem laplace_pairing_continuous_final (s : ℝ) (hs : 0 < s) (G : L2 μ) :
    Continuous (fun F : L2 μ => laplacePairing φ P s G F) := by
  have he (F H : L2 μ) : laplacePairing φ P s G (F - H : L2 μ) =
      laplacePairing φ P s G F - laplacePairing φ P s G H := by
    unfold laplacePairing
    rw [← integral_sub (laplace_pairing_integrable hφ hc F G s hs).2
      (laplace_pairing_integrable hφ hc H G s hs).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := 0))] with t ht
    change _ = Real.exp (-s * t) * timePairing φ P G F t -
      Real.exp (-s * t) * timePairing φ P G H t
    rw [pairing_sub hφ F H G ht.le, mul_sub]
  apply (LipschitzWith.of_dist_le_mul (K := (‖G‖ / s).toNNReal) fun F H => ?_).continuous
  rw [dist_eq_norm, ← he, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (laplace_pairing_norm_le hφ hc s hs (F - H) G).trans_eq (by ring)

end Phi44.Proofs.Generator
