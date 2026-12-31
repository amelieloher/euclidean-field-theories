module

public import Phi44Eps.Proofs.S10.Stationary.Growth
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Products and images of convergent measures

Paper `paper/phi44eps.tex`, lines 1801–1815 and 3542. The jumps and the joins of the flow are images of product measures under linear maps. Convergence against continuous functions of polynomial growth is
preserved by both operations. Weak convergence of products is Mathlib's theorem for probability measures, applied to the normalized measures; the moments of a product are bounded by products of moments.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.FixedStationary

variable {κ E E' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E] [BorelSpace E']
  {l : Filter κ} {μ : κ → Measure E} {ν : Measure E} {μ' : κ → Measure E'} {ν' : Measure E'}

/-! ### Products -/

section Product

variable [SecondCountableTopology E] [SecondCountableTopology E']

omit [MeasurableSpace E] [MeasurableSpace E'] [BorelSpace E] [BorelSpace E'] [SecondCountableTopology E] [SecondCountableTopology E'] in
private theorem weight_prod_le (z : E × E') (p : ℕ) : (1 + ‖z‖) ^ p ≤ (1 + ‖z.1‖) ^ p * (1 + ‖z.2‖) ^ p := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  have h1 := norm_nonneg z.1
  have h2 := norm_nonneg z.2
  have h3 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := max_le (by linarith) (by linarith)
  nlinarith [mul_nonneg h1 h2]

private theorem moment_prod {ρ : Measure E} {ρ' : Measure E'} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (p : ℕ) (h : Integrable (fun z : E => (1 + ‖z‖) ^ p) ρ)
    (h' : Integrable (fun z : E' => (1 + ‖z‖) ^ p) ρ') :
    Integrable (fun z : E × E' => (1 + ‖z‖) ^ p) (ρ.prod ρ') ∧ ∫ z, (1 + ‖z‖) ^ p ∂(ρ.prod ρ') ≤ (∫ z, (1 + ‖z‖) ^ p ∂ρ) * ∫ z, (1 + ‖z‖) ^ p ∂ρ' := by
  have h1 := h.mul_prod h'
  have h2 : Integrable (fun z : E × E' => (1 + ‖z‖) ^ p) (ρ.prod ρ') :=
    h1.mono' (continuous_weight p).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact weight_prod_le z p)
  refine ⟨h2, ?_⟩
  rw [← integral_prod_mul]
  exact integral_mono h2 h1 fun z => weight_prod_le z p

private noncomputable def asFinite (ρ : Measure E) : FiniteMeasure E := open Classical in if h : IsFiniteMeasure ρ then ⟨ρ, h⟩ else 0

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
private theorem coe_asFinite (ρ : Measure E) [h : IsFiniteMeasure ρ] : (asFinite ρ : Measure E) = ρ := by
  simp only [asFinite, h, ↓reduceDIte, FiniteMeasure.toMeasure_mk]

omit [SecondCountableTopology E] in
private theorem polyConv_weak (h : PolyConv l μ ν) : Tendsto (fun k => asFinite (μ k)) l (𝓝 (asFinite ν)) := by
  have := h.finite_limit
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro G
  rw [coe_asFinite]
  refine (h G G.continuous (.of_bounded (B := ‖G‖) fun z => G.norm_coe_le_norm z)).2.2.congr' (h.finite.mono fun k hk => ?_)
  simp only [coe_asFinite]

omit [BorelSpace E] [SecondCountableTopology E] in
private theorem eq_mass_smul (ρ : Measure E) [IsFiniteMeasure ρ] : ρ = (asFinite ρ).mass • ((asFinite ρ).normalize : Measure E) := by
  conv_lhs => rw [← coe_asFinite ρ, FiniteMeasure.self_eq_mass_smul_normalize (asFinite ρ)]
  rfl

omit [BorelSpace E] [BorelSpace E'] [SecondCountableTopology E] [SecondCountableTopology E'] in
private theorem integral_prod_mass (ρ : Measure E) (ρ' : Measure E') [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (G : E × E' → ℝ) :
    ∫ z, G z ∂(ρ.prod ρ') = (asFinite ρ).mass * ((asFinite ρ').mass * ∫ z, G z ∂((asFinite ρ).normalize.prod (asFinite ρ').normalize : ProbabilityMeasure (E × E'))) := by
  conv_lhs => rw [eq_mass_smul ρ, eq_mass_smul ρ']
  rw [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

/-- The convergence of products. -/
theorem PolyConv.prod (h : PolyConv l μ ν) (h' : PolyConv l μ' ν') : PolyConv l (fun k => (μ k).prod (μ' k)) (ν.prod ν') := by
  have := h.finite_limit
  have := h'.finite_limit
  have hm (p : ℕ) := h _ (continuous_weight p) (polyGrowth_weight p)
  have hm' (p : ℕ) := h' _ (continuous_weight p) (polyGrowth_weight p)
  refine .of_weak ?_ (fun p => (moment_prod p (hm p).1 (hm' p).1).1) (fun p => ?_) fun G hG hB => ?_
  · filter_upwards [h.finite, h'.finite] with k h1 h2
    infer_instance
  · refine ⟨(∫ z, (1 + ‖z‖) ^ p ∂ν) * (∫ z, (1 + ‖z‖) ^ p ∂ν') + 1, ?_⟩
    filter_upwards [h.finite, h'.finite, (hm p).2.1, (hm' p).2.1, ((hm p).2.2.mul (hm' p).2.2).eventually (gt_mem_nhds (lt_add_one _))] with k h1 h2 h3 h4 h5
    obtain ⟨h6, h7⟩ := moment_prod p h3 h4
    exact ⟨h6, h7.trans h5.le⟩
  · obtain ⟨B, hB⟩ := hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have w := polyConv_weak h
    have w' := polyConv_weak h'
    have m := (NNReal.continuous_coe.tendsto _).comp w.mass
    have m' := (NNReal.continuous_coe.tendsto _).comp w'.mass
    rw [integral_prod_mass]
    refine Tendsto.congr' ?_ (f₁ := fun k => ((asFinite (μ k)).mass : ℝ) * ((asFinite (μ' k)).mass *
      ∫ z, G z ∂((asFinite (μ k)).normalize.prod (asFinite (μ' k)).normalize : ProbabilityMeasure (E × E')))) ?_
    · filter_upwards [h.finite, h'.finite] with k h1 h2
      exact (integral_prod_mass _ _ G).symm
    by_cases h0 : asFinite ν = 0 ∨ asFinite ν' = 0
    · have hz : ((asFinite ν).mass : ℝ) * ((asFinite ν').mass : ℝ) = 0 := by
        rcases h0 with h0 | h0 <;> simp [h0]
      rw [← mul_assoc, hz, zero_mul]
      have hz' := (m.mul m').mul_const B
      rw [hz, zero_mul] at hz'
      refine squeeze_zero_norm (fun k => ?_) hz'
      rw [← mul_assoc, norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => hB z)).trans_eq (by simp)
    · push Not at h0
      have w1 := FiniteMeasure.tendsto_normalize_of_tendsto w h0.1
      have w2 := FiniteMeasure.tendsto_normalize_of_tendsto w' h0.2
      have w3 := (ProbabilityMeasure.continuous_prod.tendsto (_, _)).comp (w1.prodMk_nhds w2)
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at w3
      exact m.mul (m'.mul (w3 (BoundedContinuousFunction.ofNormedAddCommGroup G hG B hB)))

end Product

/-! ### Images -/

/-- The convergence of images under a continuous map of polynomial growth. -/
theorem PolyConv.map (h : PolyConv l μ ν) {φ : E → E'} (hφ : Continuous φ) {B : ℝ} {q : ℕ} (hq : ∀ z, ‖φ z‖ ≤ B * (1 + ‖z‖) ^ q) :
    PolyConv l (fun k => (μ k).map φ) (ν.map φ) := by
  intro F hF hg
  obtain ⟨h1, h2, h3⟩ := h (fun z => F (φ z)) (hF.comp hφ) (hg.comp hq)
  have hm {ρ : Measure E} : AEStronglyMeasurable F (ρ.map φ) := hF.aestronglyMeasurable
  refine ⟨(integrable_map_measure hm hφ.aemeasurable).2 h1, h2.mono fun k h => (integrable_map_measure hm hφ.aemeasurable).2 h, ?_⟩
  simp only [integral_map hφ.aemeasurable hm]
  exact h3

end Phi44Eps.Proofs.FixedStationary
