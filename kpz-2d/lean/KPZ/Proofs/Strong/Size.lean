module

public import KPZ.Defs.Strong.Units
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Strong.Units

/-!
# Paper 2: the size `A(T)` and the velocity do not depend on the white noise

Helper lemmas for the statements of paper 2 in units of `R_*`.

* `twoEndedGrowthSize_eq_one`: `A^∞(T) = 1` for `T ≤ 2` (the active set `[1, T-1]` is null), for
  every white noise. A copy, for every `T ≤ 2`, of the private `growthSize_at_two` of
  `Proofs/Sec10/BoundedRadii/Scale.lean`.
* `twoEndedGrowthSize_congr`, `meanHeight_congr`, `velocity_congr`: the size, the mean and the
  velocity are the same for any two white noises on the plane (`Foundations.TwoEndedLaw` with one
  point); the argument for the variance is copied from the private `variance_eq_of_law` of
  `Proofs/Foundations/Law/Size.lean`.
* `size_eq_twoEndedGrowthSize`, `size_eq_max`: Definition 1.1 of paper 2 is `A^∞` at the cutoff
  `e^{-2π/v}`, for every `T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Strong

variable {η : Mollifier} {d v : ℝ}

/-- `A^∞(T) = 1` for `T ≤ 2`: the active set `[1, T - 1]` of the two-ended mass is null. -/
theorem twoEndedGrowthSize_eq_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : T ≤ 2) : twoEndedGrowthSize η d v P ξ T = 1 := by
  have hnull : volume (Set.Icc (0 + 1) (T - 1) ∩ Set.Icc 0 T) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (Real.volume_Icc (a := (1 : ℝ)) (b := 1) ▸
      by simp : volume (Set.Icc (1 : ℝ) 1) = 0)
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have he : twoEndedHeight η d v ξ 0 T 0 0 =ᵐ[P] 0 := by
    filter_upwards [Rough.noise_zero_ae hξ] with ω hω
    have h (x y : Plane) : twoEndedMass η d v ξ 0 T x y ω = 1 := by
      unfold twoEndedMass
      rw [Rough.log_mass_null hnull]
      simp [hω]
    simp [twoEndedHeight, h]
  rw [twoEndedGrowthSize, variance_congr he]
  simp

/-- The two-ended height at one point is measurable (for `t ≥ s + 2`). -/
theorem measurable_twoEndedHeight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 2 ≤ T) :
    Measurable (twoEndedHeight η d v ξ 0 T 0 0) :=
  (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith)).2.1 0 0

/-- The law of `G_T = 𝔉_{0,T}(0,0)` is the same for any two white noises on the plane. -/
theorem map_twoEndedHeight_congr (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {T : ℝ} (hT : 2 ≤ T) :
    P.map (twoEndedHeight η d v ξ 0 T 0 0) = P'.map (twoEndedHeight η d v ξ' 0 T 0 0) := by
  have hlaw := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω' P' ξ' hξ' 1
    (fun _ => 0) (fun _ => T) (fun _ => 0) (fun _ => 0) (fun _ => by linarith)
  have hm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      P.map (twoEndedHeight η d v ξ 0 T 0 0) =
        (P.map fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 T 0 0 ω).map (fun f => f 0) := by
    rw [Measure.map_map (measurable_pi_apply 0)
      (Measurable.of_eval fun _ => measurable_twoEndedHeight hξ hd hv hT)]
    rfl
  rw [hm hξ, hm hξ', hlaw]

/-- The law of `𝔉_{s,t}(x,y)` is the same for any two white noises on the plane
(`t ≥ s + 2`). -/
theorem map_twoEndedHeight_congr_of (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) :
    P.map (twoEndedHeight η d v ξ s t x y) = P'.map (twoEndedHeight η d v ξ' s t x y) := by
  have hlaw := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω' P' ξ' hξ' 1
    (fun _ => s) (fun _ => t) (fun _ => x) (fun _ => y) (fun _ => hst)
  have hm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      P.map (twoEndedHeight η d v ξ s t x y) =
        (P.map fun ω (_ : Fin 1) => twoEndedHeight η d v ξ s t x y ω).map (fun f => f 0) := by
    rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.1 x y)]
    rfl
  rw [hm hξ, hm hξ', hlaw]

/-- `A^∞(T)` is the same for any two white noises on the plane (`T ≥ 2`). -/
theorem twoEndedGrowthSize_congr (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {T : ℝ} (hT : 2 ≤ T) :
    twoEndedGrowthSize η d v P ξ T = twoEndedGrowthSize η d v P' ξ' T := by
  have hvar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      variance (twoEndedHeight η d v ξ 0 T 0 0) P =
        variance id (P.map (twoEndedHeight η d v ξ 0 T 0 0)) := by
    rw [variance_map aemeasurable_id (measurable_twoEndedHeight hξ hd hv hT).aemeasurable]
    rfl
  unfold twoEndedGrowthSize
  rw [hvar hξ, hvar hξ', map_twoEndedHeight_congr hd hv hξ hξ' hT]

/-- `E[G_T]` is the same for any two white noises on the plane (`T ≥ 2`). -/
theorem meanHeight_congr (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {T : ℝ} (hT : 2 ≤ T) :
    meanHeight η d v P ξ T = meanHeight η d v P' ξ' T := by
  have hint {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      meanHeight η d v P ξ T = ∫ x, x ∂(P.map (twoEndedHeight η d v ξ 0 T 0 0)) := by
    exact (integral_map (measurable_twoEndedHeight hξ hd hv hT).aemeasurable
      aestronglyMeasurable_id).symm
  rw [hint hξ, hint hξ', map_twoEndedHeight_congr hd hv hξ hξ' hT]

/-- The velocity `γ = lim E[G_T]/T` is the same for any two white noises on the plane. -/
theorem velocity_congr (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') :
    velocity η d v P ξ = velocity η d v P' ξ' := by
  have h : (fun t : ℝ => meanHeight η d v P ξ t / t) =ᶠ[atTop]
      fun t => meanHeight η d v P' ξ' t / t := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [meanHeight_congr hd hv hξ hξ' ht]
  unfold velocity limUnder
  rw [map_congr h]

/-- Definition 1.1 of paper 2 is `A^∞` at the cutoff `e^{-2π/v}`, for every `T`. -/
theorem size_eq_twoEndedGrowthSize {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (T : ℝ) :
    size η v P ξ T = twoEndedGrowthSize η (starCutoff v) v P ξ T := by
  unfold size
  split_ifs with hT
  · exact (twoEndedGrowthSize_eq_one hξ hT.le).symm
  · rfl

/-- `A(T) = A^∞(max T 2)`. -/
theorem size_eq_max {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (T : ℝ) :
    size η v P ξ T = twoEndedGrowthSize η (starCutoff v) v P ξ (max T 2) := by
  unfold size
  split_ifs with hT
  · rw [max_eq_right hT.le, twoEndedGrowthSize_eq_one hξ le_rfl]
  · rw [max_eq_left (not_lt.1 hT)]

/-- `A(T)` is the same for any two white noises on the plane. -/
theorem size_congr (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') (T : ℝ) :
    size η v P ξ T = size η v P' ξ' T := by
  rw [size_eq_max hξ, size_eq_max hξ',
    twoEndedGrowthSize_congr (starCutoff_pos v) hv hξ hξ' (le_max_right _ _)]

end KPZ.Strong
