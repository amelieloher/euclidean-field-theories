module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedNoise
public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.SHF.LimitProps.Pathwise
import KPZ.Proofs.Common.Bridge
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Proposition 4.1 of the SHF paper, Step 6: the kernels of the delayed noise

`paper-shf/sections/04-stationary.tex:176-180`: "the height up to the time `s` is the same for
both, and the kernels of `W'` after the time `s+ς` are those of `W` delayed by `ς`". At every
sample point (`delayNoise`, `DelayedNoise.lean`):

* `kernel_delay_left`: on `[a, b]` with `b ≤ s` the kernel of `W'` is that of `W`;
* `kernel_delay_right`: the kernel of `W'` on `[b + ς, t + ς]` is the kernel of `W` on `[b, t]`,
  for `s ≤ b < t`.

Both come from `pullback_delay`: the profile `f_X` of a path, pulled back by the rearrangement of
time, is the profile of the rearranged path, as an element of `L²` (the two functions differ only
at finitely many times). The bridges are moved by `bridge_map_delay`, a copy of
`KPZ.SHF.LimitProps.bridge_map_shift` without translation in space.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- A property of almost every time holds at almost every point of space-time. -/
public theorem ae_time {l : ℝ≥0∞} {p : ℝ → Prop} (h : ∀ᵐ r ∂(volume : Measure ℝ), p r) :
    ∀ᵐ q ∂spaceTimeMeasure l, p q.1 := by
  rw [spaceTimeMeasure_eq]
  exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h

/-- Almost every time is neither `a` nor `b`. -/
public theorem ae_ne_two (a b : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ a ∧ r ≠ b := by
  have h : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({a, b} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  filter_upwards [h] with r hr
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr
  exact hr

/-- The delay of paths by `τ`, `X ↦ X(· + τ)`, as a measurable equivalence. -/
noncomputable def pathDelay (τ : ℝ) : Path ≃ᵐ Path where
  toFun := Path.shift (-τ) 0
  invFun := Path.shift τ 0
  left_inv X := by
    ext ρ
    simp [Path.shift]
  right_inv X := by
    ext ρ
    simp [Path.shift]
  measurable_toFun := LimitProps.measurable_shift _ _
  measurable_invFun := LimitProps.measurable_shift _ _

theorem pathDelay_apply (τ : ℝ) (X : Path) (r : ℝ) : pathDelay τ X r = X (r + τ) := by
  change X (r - -τ) + (0 : C(ℝ, Plane)) (r - -τ) = X (r + τ)
  simp

/-- The bridges, delayed (a copy of `LimitProps.bridge_map_shift` with no translation in
space). -/
theorem bridge_map_delay (τ S T : ℝ) (x y : Plane) :
    (bridge S T x y).map (pathDelay τ) = bridge (S - τ) (T - τ) x y := by
  change (bridge S T x y).map (Path.shift (-τ) 0) = _
  rw [bridge, bridge, Measure.map_map (LimitProps.measurable_shift _ _)
    (measurable_bridgePath_fixed S T x y)]
  congr 1
  funext b
  ext ρ
  simp only [Function.comp_apply, Path.shift, bridgePath, ContinuousMap.coe_mk, sub_neg_eq_add,
    ContinuousMap.zero_apply, add_zero]
  have h1 : (ρ + τ - S) / (T - S) = (ρ - (S - τ)) / (T - τ - (S - τ)) := by
    congr 1 <;> ring
  have h2 : T - τ - (S - τ) = T - S := by ring
  rw [h1, h2]

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}

/-- **The pulled-back profile.** If, for almost every time `r`, the rearranged time
`delayTime s t ς r` is in `I'` exactly when `r ∈ I`, and then `X` at the rearranged time is
`Y r`, the pull-back of the profile `f_X` of `I'` is the profile `f_Y` of `I`. -/
public theorem pullback_delay (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {s t ς : ℝ} (hst : s ≤ t)
    (hς : 0 ≤ ς) {I I' : Set ℝ} (hI : MeasurableSet I) (hIb : volume I < ⊤)
    (hI' : MeasurableSet I') (hI'b : volume I' < ⊤) {X Y : Path}
    (h : ∀ᵐ r ∂volume, (delayTime s t ς r ∈ I' ↔ r ∈ I) ∧
      (r ∈ I → X (delayTime s t ς r) = Y r)) :
    noisePullback l l (delayMap s t ς) 1 (pathProfile η d v l I' X) =
      pathProfile η d v l I Y := by
  obtain ⟨hm, hmap⟩ := delayMap_spec l hst hς
  refine WeightAux.noisePullback_eq_of_ae hm (k := 1) (by rw [hmap, one_smul]) _ _
    (pathProfileFun η d v l I' X) (Foundations.Profile.ae_profile_eq η hd hv hl hI' hI'b X) ?_
  refine Filter.EventuallyEq.trans ?_ (Foundations.Profile.ae_profile_eq η hd hv hl hI hIb Y).symm
  filter_upwards [ae_time h] with q hq
  obtain ⟨h1, h2⟩ := hq
  simp only [pathProfileFun, delayMap, one_mul]
  by_cases hr : q.1 ∈ I
  · rw [indicator_of_mem (h1.2 hr), indicator_of_mem hr, h2 hr]
    rfl
  · rw [indicator_of_notMem (fun h => hr (h1.1 h)), indicator_of_notMem hr]
    simp

/-- **The weights of the delayed noise**, under the hypothesis of `pullback_delay` and with
`|I'| = |I|`. -/
public theorem weight_delay {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {s t ς : ℝ} (hst : s ≤ t) (hς : 0 ≤ ς) {I I' : Set ℝ} (hI : MeasurableSet I)
    (hIb : volume I < ⊤) (hI' : MeasurableSet I') (hI'b : volume I' < ⊤) {X Y : Path}
    (h : ∀ᵐ r ∂volume, (delayTime s t ς r ∈ I' ↔ r ∈ I) ∧
      (r ∈ I → X (delayTime s t ς r) = Y r))
    (hvol : volume I' = volume I) (ω : Ω) :
    weight η d v (delayNoise s t ς ξ) I' X ω = weight η d v ξ I Y ω := by
  simp only [weight, delayNoise, mapNoise]
  rw [pullback_delay η hd hv hl hst hς hI hIb hI' hI'b h, hvol]

/-- **Before the time `s`, the kernels of the delayed noise are those of the noise**, at every
sample point. -/
public theorem kernel_delay_left {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {s t ς : ℝ} (hst : s < t) (hς : 0 < ς) {a b : ℝ} (hbs : b ≤ s) (x y : Plane)
    (ω : Ω) :
    transitionKernel η d v (delayNoise s t ς ξ) (Icc a b) a b x y ω =
      transitionKernel η d v ξ (Icc a b) a b x y ω := by
  simp only [transitionKernel, inter_self]
  congr 1
  refine lintegral_congr fun X => ?_
  rw [weight_delay η ξ hd hv hl hst.le hς.le measurableSet_Icc measure_Icc_lt_top
    measurableSet_Icc measure_Icc_lt_top ?_ rfl ω]
  filter_upwards [ae_ne_two s t] with r hr
  rcases lt_or_gt_of_ne hr.1 with hrs | hrs
  · rw [delayTime_of_lt hst.le hrs]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  · have hnot : r ∉ Icc a b := fun h => by linarith [h.2]
    refine ⟨⟨fun h => ?_, fun h => absurd h hnot⟩, fun h => absurd h hnot⟩
    exfalso
    by_cases h1 : r ∈ Ico s t
    · rw [delayTime_of_mem h1] at h
      linarith [h.2]
    · by_cases h2 : r ∈ Ico t (t + ς)
      · rw [delayTime_of_mem' h2] at h
        have : t < r := lt_of_le_of_ne h2.1 (Ne.symm hr.2)
        linarith [h.2]
      · rw [delayTime_of_not h1 h2] at h
        linarith [h.2]

/-- **After the time `s + ς`, the kernels of the delayed noise are those of the noise delayed by
`ς`**, at every sample point: the kernel of `W'` on `[b + ς, t + ς]` is the kernel of `W` on
`[b, t]`, for `s ≤ b < t`. -/
public theorem kernel_delay_right {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {s t ς : ℝ} (hς : 0 < ς) {b c : ℝ} (hsb : s ≤ b) (hbt : b < t)
    (hc : c = b + ς) (x y : Plane) (ω : Ω) :
    transitionKernel η d v (delayNoise s t ς ξ) (Icc c (t + ς)) c (t + ς) x y ω =
      transitionKernel η d v ξ (Icc b t) b t x y ω := by
  subst hc
  have hst : s ≤ t := hsb.trans hbt.le
  have hb := bridge_map_delay ς (b + ς) (t + ς) x y
  simp only [add_sub_cancel_right] at hb
  simp only [transitionKernel, inter_self]
  rw [show t + ς - (b + ς) = t - b by ring, ← hb]
  congr 1
  rw [lintegral_map_equiv]
  refine lintegral_congr fun X => ?_
  have hvol : volume (Icc (b + ς) (t + ς)) = volume (Icc b t) := by
    rw [Real.volume_Icc, Real.volume_Icc]
    congr 1
    ring
  rw [weight_delay η ξ hd hv hl hst hς.le measurableSet_Icc measure_Icc_lt_top
    measurableSet_Icc measure_Icc_lt_top (Y := pathDelay ς X) ?_ hvol ω]
  filter_upwards [ae_ne_two t (t + ς)] with r hr
  by_cases hrs : r < s
  · rw [delayTime_of_lt hst hrs]
    have hnot : r ∉ Icc b t := fun h => by linarith [h.1]
    refine ⟨⟨fun h => absurd (h.1) (by linarith), fun h => absurd h hnot⟩,
      fun h => absurd h hnot⟩
  by_cases h1 : r ∈ Ico s t
  · rw [delayTime_of_mem h1]
    refine ⟨⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩, fun _ => ?_⟩
    rw [pathDelay_apply]
  have hrt : t < r := by
    rcases lt_or_ge r t with h | h
    · exact absurd ⟨not_lt.1 hrs, h⟩ h1
    · exact lt_of_le_of_ne h (Ne.symm hr.1)
  have hnot : r ∉ Icc b t := fun h => by linarith [h.2]
  refine ⟨⟨fun h => ?_, fun h => absurd h hnot⟩, fun h => absurd h hnot⟩
  exfalso
  by_cases h2 : r ∈ Ico t (t + ς)
  · rw [delayTime_of_mem' h2] at h
    linarith [h.1, h2.2]
  · rw [delayTime_of_not h1 h2] at h
    have : t + ς < r := lt_of_le_of_ne (not_lt.1 fun h' => h2 ⟨hrt.le, h'⟩) (Ne.symm hr.2)
    linarith [h.2]

end KPZ.SHF.StationaryProof
