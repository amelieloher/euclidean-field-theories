module

public import Phi44.Proofs.P1.Couple.CostEnvelope
import Mathlib.Topology.Order.LiminfLimsup

/-! The finite-dimensional covariance convergence supplies the uniform
first moments for the tightness argument, paper line 3354. -/

namespace Phi44.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private theorem abs_lintegral_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hfi : Integrable (fun z => f z ^ 2) μ)
    {A : ℝ} (hA : (∫ z, f z ^ 2 ∂μ) ≤ A) :
    (∫⁻ z, ENNReal.ofReal |f z| ∂μ) ≤ ENNReal.ofReal (1 + A) := by
  have hh (z : Ω) : |f z| ≤ 1 + f z ^ 2 := by
    nlinarith only [sq_nonneg (|f z| - 1 / 2), sq_abs (f z)]
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hh z)).trans ?_
  have hi : Integrable (fun z => 1 + f z ^ 2) μ := (integrable_const (1 : ℝ)).add hfi
  have he := integral_add (integrable_const (1 : ℝ) (μ := μ)) hfi
  change (∫ z, 1 + f z ^ 2 ∂μ) = (∫ _ : Ω, (1 : ℝ) ∂μ) + ∫ z, f z ^ 2 ∂μ at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity), he,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right hA 1)

/-- The coordinate second moments of the Gaussian field are its
diagonal covariance entries. -/
public theorem coupling_gaussian_coordinate_second_moment {μ : Measure Field} {K : Site → Site → ℝ}
    (hG : IsCenteredGaussianField μ K) (x : Site) :
    Integrable (fun φ => φ x ^ 2) μ ∧ (∫ φ, φ x ^ 2 ∂μ) = K x x := by
  obtain ⟨_, _, h⟩ := hG
  obtain ⟨hpos, hlaw⟩ := h (Finsupp.single x (1 : ℝ))
  have he : finsuppPairing (Finsupp.single x 1) = fun φ => φ x := by
    funext φ
    simp [finsuppPairing, Finsupp.sum_single_index]
  have hq : gaussianQuadratic K (Finsupp.single x 1) = K x x := by
    simp [gaussianQuadratic, Finsupp.sum_single_index]
  rw [he, hq] at hlaw
  rw [hq] at hpos
  have hx : Measurable (fun φ : Field => φ x) := measurable_pi_apply x
  have hInt : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 (K x x).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hEq : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (K x x).toNNReal) = K x x := by
    have hh := variance_id_gaussianReal (μ := 0) (v := (K x x).toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at hh
    simp only [id_eq, integral_id_gaussianReal, sub_zero, Real.coe_toNNReal _ hpos] at hh
    exact hh
  have hf : Continuous (fun z : ℝ => z ^ 2) := continuous_id.pow 2
  have hi := (integrable_map_measure (μ := μ)
    hf.aestronglyMeasurable hx.aemeasurable).mp (hlaw.symm ▸ hInt)
  have he := integral_map (μ := μ) hx.aemeasurable hf.aestronglyMeasurable
  rw [hlaw] at he
  exact ⟨hi, he.symm.trans hEq⟩

/-- Bounded spin variances and convergence of the matching Gaussian
covariances give the moment envelopes required for the weak limit. -/
public theorem coupling_pair_limit_of_second_moments (P : ℕ → ProbabilityMeasure (Field × Field))
    (μ : Measure Field) [IsProbabilityMeasure μ] (K : ℕ → Site → Site → ℝ)
    (Klim : Site → Site → ℝ)
    (hμ : ConvergesLocallyWithMoments (fun n => (P n).toMeasure.map Prod.fst) μ)
    (hG : ∀ n, IsCenteredGaussianField ((P n).toMeasure.map Prod.snd) (K n))
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y)))
    (hshift : ∀ n y, (P n).toMeasure.map
      (fun p => (shiftField y p.1, shiftField y p.2)) = (P n).toMeasure)
    (hspin : ∀ n x, Integrable (fun t : Field × Field => t.1 x ^ 2) (P n).toMeasure ∧
      (∫ t, t.1 x ^ 2 ∂(P n).toMeasure) = K n x x)
    (R : (Site →₀ ℝ) → ℝ≥0∞)
    (hcost : ∀ v, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∫⁻ p, ENNReal.ofReal (finsuppPairing v (p.1 - p.2) ^ 2) ∂(P n).toMeasure) ≤ R v + ENNReal.ofReal ε) :
    ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
      Q.map Prod.fst = μ ∧ IsCenteredGaussianField (Q.map (fun t => t.2.2)) Klim ∧
      (∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤ R v) := by
  classical
  choose B hB using fun x => (hK x x).bddAbove_range
  let A (x : Site) : ℝ≥0 := (1 + B x).toNNReal
  refine coupling_pair_limit_of_eventual_upper P μ K Klim hμ hG hK hshift A A ?_ ?_ R hcost
  · intro n x
    have hh := (hspin n x).2.trans_le (hB x ⟨n, rfl⟩)
    exact abs_lintegral_le_of_sq (hspin n x).1 hh
  · intro n x
    obtain ⟨hi, he⟩ := coupling_gaussian_coordinate_second_moment (hG n) x
    have hf : Measurable (fun φ : Field => φ x ^ 2) := (measurable_pi_apply x).pow_const 2
    have hI := (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hi
    have hE := (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm.trans he
    exact abs_lintegral_le_of_sq hI
      (hE.trans_le (hB x ⟨n, rfl⟩))

end Phi44.Proofs
