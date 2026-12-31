module

public import Phi44.Statements.S1314.Generator
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Continuity and absolute integrability of the pairings in Lemma 13.2. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace BoundedContinuousFunction Topology

namespace Phi44.Proofs.Generator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {φ : ℝ → Ω → Field} {μ : Measure Field}

private noncomputable def pull {X : Ω → Field} (h : HasLaw X μ P) (F : L2 μ) : Lp ℝ 2 P :=
  (h.memLp_comp (Lp.memLp F)).toLp (F ∘ X)

private theorem law_eLpNorm {X : Ω → Field} (h : HasLaw X μ P) {f : Field → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (f ∘ X) 2 P = eLpNorm f 2 μ := by
  rw [← h.map_eq] at hf ⊢
  exact (eLpNorm_map_measure hf h.aemeasurable).symm

private theorem norm_pull {X : Ω → Field} (h : HasLaw X μ P) (F : L2 μ) :
    ‖pull h F‖ = ‖F‖ := by
  rw [pull, Lp.norm_toLp, law_eLpNorm h (Lp.aestronglyMeasurable F), Lp.norm_def]

private theorem product_integrable (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (F G : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun w => G (φ 0 w) * F (φ t w)) P :=
  ((hφ 0 le_rfl).memLp_comp (Lp.memLp G)).integrable_mul
    ((hφ t ht).memLp_comp (Lp.memLp F))

private theorem pairing_bound (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (F G : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖timePairing φ P G F t‖ ≤ ‖G‖ * ‖F‖ := by
  let h0 := hφ 0 le_rfl
  let ht' := hφ t ht
  have he : timePairing φ P G F t = ⟪pull h0 G, pull ht' F⟫_ℝ := by
    rw [timePairing, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h0.memLp_comp (Lp.memLp G)).coeFn_toLp,
      (ht'.memLp_comp (Lp.memLp F)).coeFn_toLp] with w hG hF
    change _ = ⟪pull h0 G w, pull ht' F w⟫_ℝ
    rw [show pull h0 G w = G (φ 0 w) from hG, show pull ht' F w = F (φ t w) from hF,
      RCLike.inner_apply', RCLike.conj_to_real]
  rw [he, ← norm_pull h0 G, ← norm_pull ht' F]
  exact norm_inner_le_norm _ _

private theorem pairing_continuous_bounded [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0))
    (f : Field →ᵇ ℝ) (G : L2 μ) :
    ContinuousOn (timePairing φ P G f) (Ici 0) := by
  intro t ht
  have hG := ((hφ 0 le_rfl).memLp_comp (Lp.memLp G)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  unfold timePairing
  apply continuousWithinAt_of_dominated (bound := fun w => ‖G (φ 0 w)‖ * ‖f‖)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hG.aestronglyMeasurable.mul
      (f.continuous.measurable.comp_aemeasurable (hφ u hu).aemeasurable).aestronglyMeasurable
  · filter_upwards with u
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  · exact hG.norm.mul_const _
  · filter_upwards [hc] with w hw
    exact (f.continuous.continuousAt.comp_continuousWithinAt (hw t ht)).const_mul _

private theorem law_ae {X : Ω → Field} (h : HasLaw X μ P) {q : Field → Prop}
    (hq : ∀ᵐ x ∂μ, q x) : ∀ᵐ w ∂P, q (X w) := by
  rw [← h.map_eq] at hq
  exact ae_of_ae_map h.aemeasurable hq

private theorem pairing_toLp [IsFiniteMeasure μ] (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (f : Field →ᵇ ℝ) (G : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P G (BoundedContinuousFunction.toLp 2 μ ℝ f) t =
      timePairing φ P G f t := by
  apply integral_congr_ae
  have hh := BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) f
  filter_upwards [law_ae (hφ t ht) hh] with w hw
  exact congrArg (G (φ 0 w) * ·) hw

private theorem pairing_sub (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (F f G : L2 μ) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P G (F - f : L2 μ) t =
      timePairing φ P G F t - timePairing φ P G f t := by
  rw [timePairing, timePairing, timePairing, ← integral_sub
    (product_integrable hφ F G ht) (product_integrable hφ f G ht)]
  apply integral_congr_ae
  have hh := Lp.coeFn_sub F f
  filter_upwards [law_ae (hφ t ht) hh] with w hw
  rw [Pi.sub_apply] at hw
  rw [hw, mul_sub]

private theorem pairing_continuous [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0))
    (F G : L2 μ) :
    ContinuousOn (timePairing φ P G F) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ := ε / (3 * (‖G‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨f, hf⟩ :=
    Metric.denseRange_iff.mp
      (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ENNReal) ≠ ⊤)) F δ hδ
  let A : L2 μ := BoundedContinuousFunction.toLp 2 μ ℝ f
  change dist F A < δ at hf
  have he (u : ℝ) (hu : 0 ≤ u) :
      dist (timePairing φ P G F u) (timePairing φ P G f u) ≤ ‖G‖ * dist F A := by
    rw [← pairing_toLp hφ f G hu, dist_eq_norm, ← pairing_sub hφ F A G hu, dist_eq_norm]
    exact pairing_bound hφ (F - A) G hu
  obtain ⟨r, hr, hloc⟩ := Metric.continuousWithinAt_iff.mp
    (pairing_continuous_bounded hφ hc f G t ht) (ε / 3) (by positivity)
  have he' : ‖G‖ * dist F A < ε / 3 := by
    calc
      ‖G‖ * dist F A < (‖G‖ + 1) * δ :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hf dist_nonneg (by positivity)
      _ = ε / 3 := by dsimp [δ]; field_simp
  refine ⟨r, hr, fun u hu hr' => ?_⟩
  have h₁ := (he u hu).trans_lt he'
  have h₂ := (he t ht).trans_lt he'
  have h₃ := hloc hu hr'
  have h₄ := dist_triangle4 (timePairing φ P G F u) (timePairing φ P G f u)
    (timePairing φ P G f t) (timePairing φ P G F t)
  rw [dist_comm (timePairing φ P G f t)] at h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- Stationary continuous paths give absolutely integrable Laplace pairings. -/
public theorem laplace_pairing_integrable [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (hφ : ∀ t, 0 ≤ t → HasLaw (φ t) μ P)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0))
    (F G : L2 μ) (s : ℝ) (hs : 0 < s) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun w => G (φ 0 w) * F (φ t w)) P) ∧
    IntegrableOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Ioi 0) := by
  refine ⟨fun _ ht => product_integrable hφ F G ht, ?_⟩
  have hd := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const (‖G‖ * ‖F‖)
  refine hd.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((pairing_continuous hφ hc F G).mono Ioi_subset_Ici_self)
    exact (hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pairing_bound hφ F G ht.le) (Real.exp_nonneg _)

/-- The nonnegative-time marginals of a stationary process have its initial law. -/
public theorem stationary_marginal (hφ : IsStationaryProcess φ P)
    (h₀ : HasLaw (φ 0) μ P) {t : ℝ} (ht : 0 ≤ t) : HasLaw (φ t) μ P := by
  let e : (Fin 1 → Field) → Field := fun z => z 0
  have he : Measurable e := measurable_pi_apply _
  have h := hφ.2 t ht 1 (fun _ => 0) (fun _ => le_rfl)
  have heq := congrArg (Measure.map e) h
  rw [AEMeasurable.map_map_of_aemeasurable, AEMeasurable.map_map_of_aemeasurable] at heq
  · have hh : P.map (φ t) = P.map (φ 0) := by
      change P.map (φ (0 + t)) = P.map (φ 0) at heq
      rwa [zero_add] at heq
    exact ⟨hφ.1 t ht, hh.trans h₀.map_eq⟩
  · exact he.aemeasurable
  · exact AEMeasurable.of_eval fun _ => h₀.aemeasurable
  · exact he.aemeasurable
  · exact AEMeasurable.of_eval fun _ => hφ.1 _ (by simpa only [zero_add] using ht)

end Phi44.Proofs.Generator
