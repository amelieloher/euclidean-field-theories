module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Semigroup
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.NoiseEnergy
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Linearization

/-!
# Linearization along the height flow

The spatial increment of the conditional mean in (2.5), divided by the square root
of the time step, is approximated in second moment by the derivative applied to the
normalized noise increment.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

private theorem eventual_time_window {r : ℝ} (hr : 0 < r) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < r :=
  have h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  h.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr))

private theorem tendsto_sub_time (u : ℝ) (hu : 0 < u) :
    Tendsto (fun τ : ℝ => u - τ) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0] u) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous (fun τ : ℝ => u - τ) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact (eventual_time_window hu).mono fun _ h => sub_nonneg.2 h.2.le

private theorem mixed_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℝ → E → E →L[ℝ] ℝ) {u : ℝ} (hu : 0 < u) (x : E)
    (hN : Tendsto (fun p : ℝ × E => ‖N p.1 p.2 - N p.1 x‖)
      (𝓝[Ici 0] u ×ˢ 𝓝 x) (𝓝 0)) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y, ‖y - x‖ < δ → ‖N (u - τ) y - N (u - τ) x‖ ≤ e := by
  let S : Set (ℝ × E) := {p | ‖N p.1 p.2 - N p.1 x‖ < e}
  have hS : S ∈ (𝓝[Ici 0] u ×ˢ 𝓝 x) := hN.eventually_lt_const he
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hS
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨δ, hδ, ((tendsto_sub_time u hu).eventually hA).mono fun τ hτ y hy => ?_⟩
  have hm : (u - τ, y) ∈ A ×ˢ B :=
    ⟨hτ, hδB (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)⟩
  have hh : (u - τ, y) ∈ S := hAB hm
  exact le_of_lt (show ‖N (u - τ) y - N (u - τ) x‖ < e from hh)

private theorem fixed_direction_limit {E : Type*} [TopologicalSpace E]
    {f : ℝ × E → ℝ} (hf : ContinuousOn f (Ici 0 ×ˢ univ))
    (x : E) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun τ : ℝ => f (u - τ, x)) (𝓝[>] 0) (𝓝 (f (u, x))) := by
  have ht : Tendsto (fun τ : ℝ => (u - τ, x)) (𝓝[>] 0) (𝓝[Ici 0] u ×ˢ 𝓝 x) :=
    (tendsto_sub_time u hu).prodMk (tendsto_const_nhds (x := x))
  rw [← nhdsWithin_univ x, ← nhdsWithin_prod_eq] at ht
  exact (hf (u, x) ⟨hu.le, mem_univ _⟩).tendsto.comp ht

/-- The normalized error in (2.5) tends to zero in second moment for every interior time. -/
public theorem flow_increment_remainder_sq
    (h1 : Foundations.SmoothStart.Stmt) (h2 : Foundations.SemigroupDerivative.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} (hΦ : ContDiff ℝ 1 (onTorus l Φ))
    {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ)) {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    let H (q : ℝ) := periodicFlow η d v ξ q h
    let U := average η d v P ξ Φ
    let N := averageDeriv η d v P ξ Φ
    Tendsto (fun τ : ℝ => ∫⁻ ω,
      ‖(U (t - r - τ) (H (r + τ) ω) - U (t - r - τ) (H r ω) -
        N (t - r) (H r ω) (stripNoise η d v ξ hl hlt r (r + τ) ω)) / Real.sqrt τ‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  let H (q : ℝ) := periodicFlow η d v ξ q h
  let U := average η d v P ξ Φ
  let N := averageDeriv η d v P ξ Φ
  let W (τ : ℝ) := stripNoise η d v ξ hl hlt r (r + τ)
  let Z := stripNoise η d v ξ hl hlt 0 1
  let ν := (P.map (H r)).prod (P.map Z)
  have htr := sub_pos.2 hrt
  have hne := eventual_time_window htr
  obtain ⟨hDU, hN, hU, hcont, hmix⟩ :=
    average_derivative_properties h2 hd hv hdl hlt hξ hΦ hK
  obtain ⟨C, hC, hCb⟩ := flow_drift_increment_sq (η := η) hd hv hdl hlt hξ hp hr
  have hmZ : Measurable Z :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise 0 1
  have hZm : MemLp Z 2 P := memLp_unit_stripNoise h1 hd hv hdl hlt hξ
  have hZ₂ : ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂ν < ⊤ := by
    have hZ₀ : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ⊤ := by
      have := ((memLp_two_iff_integrable_sq_norm hZm.aestronglyMeasurable).1 hZm).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)] at this
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using this
    rw [show ν = (P.map (H r)).prod (P.map Z) from rfl, lintegral_prod]
    · simp only [lintegral_const, measure_univ, mul_one]
      rwa [lintegral_map (measurable_enorm.pow_const 2) hmZ]
    · exact (measurable_snd.enorm.pow_const _).aemeasurable
  have hNm : Measurable (fun p : PeriodicHeight l × PeriodicHeight l => N (t - r) p.1 p.2) := by
    apply (continuous_eval_family (N (t - r)) (hN _ htr.le) (fun z => ?_)).measurable
    have hC : Continuous (fun x : PeriodicHeight l => ((t - r), x)) :=
      continuous_const.prodMk continuous_id
    exact (hcont z).comp_continuous hC fun _ => ⟨htr.le, mem_univ _⟩
  refine lintegral_increment_remainder_sq (H r) (fun τ => H (r + τ)) W
    (fun τ => U (t - r - τ)) (fun τ => N (t - r - τ)) (N (t - r)) K.coe_nonneg
    (hne.mono fun τ hτ => hDU _ (sub_nonneg.2 hτ.2.le))
    (hne.mono fun τ hτ x y => (hU _ (sub_nonneg.2 hτ.2.le)).norm_sub_le y x)
    (hN _ htr.le) (fun x e he => mixed_near N htr x (hmix _ htr.le x) he)
    (fun x z => fixed_direction_limit (hcont z) x htr)
    (hne.mono fun τ hτ => (hU _ (sub_nonneg.2 hτ.2.le)).continuous)
    hNm (measurable_periodicFlow hd hv hdl hlt hξ h hr.le) ?_ ν hZ₂ ?_ hC ?_
  · exact Eventually.of_forall fun τ =>
      measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r (r + τ)
  · filter_upwards [hne] with τ hτ
    have h := periodicFlow_normalizedNoise_law (η := η) hd hv hdl hlt hξ hp hr.le
      (lt_add_of_pos_right r hτ.1)
    simpa only [H, W, ν, Z, add_sub_cancel_left] using h
  · filter_upwards [hne] with τ hτ
    simpa only [H, W, periodicFlow, add_sub_cancel_left] using
      hCb r (r + τ) le_rfl (le_add_of_nonneg_right hτ.1.le)

end KPZ.HelfferSjostrand.Energy
