module

public import KPZ.Statements.Transform
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Common.Noise
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proposition 4.1 of the SHF paper, Step 6: the delayed noise `W'`

`paper-shf/sections/04-stationary.tex:176-180`: "let `W'` be the noise that equals `W` up to the
time `s`, is an independent copy of it during `(s, s+ς)`, and is `W` delayed by `ς` after the time
`s+ς`: `W'_{u+ς} - W'_{s+ς} = W_u - W_s` for `u ≥ s`."

Here `W'` is built on the same sample space as `W`, by a measure-preserving rearrangement of time
(`delayTime`): `[s, t)` is moved to `[s+ς, t+ς)` and `[t, t+ς)` to `[s, s+ς)`, and the other times
stay. So on `(s, s+ς)` the noise `W'` is the noise of `W` during `(t, t+ς)`, which is independent of
everything the argument uses; only the times up to `t + ς` matter. The image noise
`delayNoise s t ς ξ = mapNoise (delayMap s t ς) 1 ξ` (`KPZ.mapNoise`) is a regular white noise
(`KPZ.mapNoise_isWhiteNoise`), and its noise in a region `A` is a function of the noise of `ξ` in
the preimage of `A` (`delayNoise_spec`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- The rearrangement of time of the delayed noise: `r ↦ r + ς` on `[s, t)`,
`r ↦ r - (t - s)` on `[t, t + ς)`, and the identity elsewhere. -/
@[expose] public noncomputable def delayTime (s t ς : ℝ) (r : ℝ) : ℝ :=
  open Classical in
  if r ∈ Ico s t then r + ς else if r ∈ Ico t (t + ς) then r + -(t - s) else r

/-- The rearrangement of space-time `(r, z) ↦ (delayTime s t ς r, z)`. -/
@[expose] public noncomputable def delayMap (s t ς : ℝ) : ℝ × Plane → ℝ × Plane :=
  fun p => (delayTime s t ς p.1, p.2)

/-- The delayed noise `W'`: `(delayNoise s t ς ξ)(h) = ξ(h ∘ delayMap s t ς)`. -/
@[expose] public noncomputable def delayNoise {l : ℝ≥0∞} {Ω : Type*} (s t ς : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) : NoiseSpace l → Ω → ℝ :=
  mapNoise (l' := l) (delayMap s t ς) 1 ξ

public theorem delayTime_of_lt {s t ς r : ℝ} (hst : s ≤ t) (hr : r < s) :
    delayTime s t ς r = r := by
  have h1 : r ∉ Ico s t := fun h => absurd h.1 (not_le.2 hr)
  have h2 : r ∉ Ico t (t + ς) := fun h => absurd (hst.trans h.1) (not_le.2 hr)
  rw [delayTime, ite_eq_right h1, ite_eq_right h2]

public theorem delayTime_of_mem {s t ς r : ℝ} (hr : r ∈ Ico s t) : delayTime s t ς r = r + ς := by
  rw [delayTime, ite_eq_left hr]

public theorem delayTime_of_mem' {s t ς r : ℝ} (hr : r ∈ Ico t (t + ς)) :
    delayTime s t ς r = r + -(t - s) := by
  have h1 : r ∉ Ico s t := fun h => absurd hr.1 (not_le.2 h.2)
  rw [delayTime, ite_eq_right h1, ite_eq_left hr]

public theorem delayTime_of_ge {s t ς r : ℝ} (hr : t + ς ≤ r) (hς : 0 ≤ ς) :
    delayTime s t ς r = r := by
  have h1 : r ∉ Ico s t := fun h => by linarith [h.2]
  have h2 : r ∉ Ico t (t + ς) := fun h => by linarith [h.2]
  rw [delayTime, ite_eq_right h1, ite_eq_right h2]

public theorem delayTime_of_not {s t ς r : ℝ} (h1 : r ∉ Ico s t) (h2 : r ∉ Ico t (t + ς)) :
    delayTime s t ς r = r := by
  rw [delayTime, ite_eq_right h1, ite_eq_right h2]

public theorem measurable_delayTime (s t ς : ℝ) : Measurable (delayTime s t ς) := by
  unfold delayTime
  exact Measurable.ite measurableSet_Ico (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ico (measurable_id.add_const _) measurable_id)

/-- **The rearrangement of time preserves the Lebesgue measure.** -/
public theorem measurePreserving_delayTime {s t ς : ℝ} (hst : s ≤ t) (hς : 0 ≤ ς) :
    MeasurePreserving (delayTime s t ς) volume volume := by
  refine ⟨measurable_delayTime s t ς, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_delayTime s t ς) hA]
  have e1 : delayTime s t ς ⁻¹' A ∩ Ico s t = (fun r => r + ς) ⁻¹' (A ∩ Ico (s + ς) (t + ς)) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h, h1, h2⟩
      rw [delayTime_of_mem ⟨h1, h2⟩] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩
      have hm : r ∈ Ico s t := ⟨by linarith, by linarith⟩
      rw [delayTime_of_mem hm]
      exact ⟨h, hm.1, hm.2⟩
  have e2 : (delayTime s t ς ⁻¹' A \ Ico s t) ∩ Ico t (t + ς) =
      (fun r => r + -(t - s)) ⁻¹' (A ∩ Ico s (s + ς)) := by
    ext r
    simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨⟨h, -⟩, h1, h2⟩
      rw [delayTime_of_mem' ⟨h1, h2⟩] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩
      have hm : r ∈ Ico t (t + ς) := ⟨by linarith, by linarith⟩
      rw [delayTime_of_mem' hm]
      exact ⟨⟨h, fun h' => by linarith [h'.2]⟩, hm.1, hm.2⟩
  have e3 : (delayTime s t ς ⁻¹' A \ Ico s t) \ Ico t (t + ς) = A \ Ico s (t + ς) := by
    ext r
    simp only [mem_sdiff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨⟨h, h1⟩, h2⟩
      rw [delayTime_of_not (by rwa [mem_Ico]) (by rwa [mem_Ico])] at h
      refine ⟨h, fun h' => ?_⟩
      by_cases hrt : r < t
      · exact h1 ⟨h'.1, hrt⟩
      · exact h2 ⟨not_lt.1 hrt, h'.2⟩
    · rintro ⟨h, h1⟩
      have h1' : ¬(s ≤ r ∧ r < t) := fun h' => h1 ⟨h'.1, by linarith [h'.2]⟩
      have h2' : ¬(t ≤ r ∧ r < t + ς) := fun h' => h1 ⟨by linarith [h'.1], h'.2⟩
      rw [delayTime_of_not (by rwa [mem_Ico]) (by rwa [mem_Ico])]
      exact ⟨⟨h, h1'⟩, h2'⟩
  have e4 : A ∩ Ico s (t + ς) ∩ Ico s (s + ς) = A ∩ Ico s (s + ς) := by
    rw [inter_assoc, Ico_inter_Ico, max_self, min_eq_right (by linarith)]
  have e5 : (A ∩ Ico s (t + ς)) \ Ico s (s + ς) = A ∩ Ico (s + ς) (t + ς) := by
    ext r
    simp only [mem_inter_iff, mem_sdiff, mem_Ico]
    constructor
    · rintro ⟨⟨h, h1, h2⟩, h3⟩
      exact ⟨h, not_lt.1 fun h' => h3 ⟨h1, h'⟩, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨h, by linarith, h2⟩, fun h' => by linarith [h'.2]⟩
  rw [← measure_inter_add_sdiff (delayTime s t ς ⁻¹' A) (measurableSet_Ico (a := s) (b := t)),
    ← measure_inter_add_sdiff (delayTime s t ς ⁻¹' A \ Ico s t) (measurableSet_Ico (a := t) (b := t + ς)),
    e1, e2, e3, measure_preimage_add_right, measure_preimage_add_right,
    ← measure_inter_add_sdiff A (measurableSet_Ico (a := s) (b := t + ς)),
    ← measure_inter_add_sdiff (A ∩ Ico s (t + ς)) (measurableSet_Ico (a := s) (b := s + ς)), e4,
    e5]
  ring

/-- **The rearrangement of space-time preserves the measure of `ℝ × 𝕋_l`.** -/
public theorem delayMap_spec (l : ℝ≥0∞) {s t ς : ℝ} (hst : s ≤ t) (hς : 0 ≤ ς) :
    Measurable (delayMap s t ς) ∧
      (spaceTimeMeasure l).map (delayMap s t ς) = spaceTimeMeasure l := by
  have hp := MeasurePreserving.skew_product (μa := (volume : Measure ℝ))
    (μc := volume.restrict (cell l)) (μd := volume.restrict (cell l))
    (g := fun _ z => z) (measurePreserving_delayTime hst hς) measurable_snd
    (Filter.Eventually.of_forall fun _ => Measure.map_id)
  rw [KPZ.spaceTimeMeasure_eq]
  exact ⟨hp.measurable, hp.map_eq⟩

/-- **The delayed noise is a regular white noise**, and its noise in a region `A` is a function
of the noise of `ξ` in the preimage of `A`. -/
public theorem delayNoise_spec {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t ς : ℝ} (hst : s ≤ t) (hς : 0 ≤ ς) :
    IsRegularWhiteNoise l (delayNoise s t ς ξ) P ∧
      ∀ A : Set (ℝ × Plane),
        noiseSigma (delayNoise s t ς ξ) A ≤ noiseSigma ξ (delayMap s t ς ⁻¹' A) := by
  obtain ⟨hm, hmap⟩ := delayMap_spec l hst hς
  have hmap' : (spaceTimeMeasure l).map (delayMap s t ς) =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by
    rw [hmap]
    simp
  obtain ⟨-, hreg, hsig⟩ := mapNoise_isWhiteNoise l l (delayMap s t ς) 1 hm one_ne_zero hmap' Ω P ξ
    hξ.toIsWhiteNoise
  exact ⟨hreg hξ, hsig⟩

end KPZ.SHF.StationaryProof
