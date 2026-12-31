module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Active sets at the two ends of the interval

The removed windows of Section 9.4 leave the middle unit-trimmed
interval, up to its boundary points. Outside, the two weights only use their
respective clamped path pieces.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OneIntervalProof

open Foundations.Additivity Foundations.Measurability

public theorem measurableEndsRemoved (t a b : ℝ) : MeasurableSet (endsRemovedSet t a b) := by
  refine measurableSet_Icc.diff (MeasurableSet.biUnion ?_ fun r _ => measurableSet_Icc)
  exact ((Set.finite_singleton b).insert a).countable.mono inter_subset_left

public theorem endsRemoved_subset {t a b : ℝ} : endsRemovedSet t a b ⊆ Icc (0 : ℝ) t :=
  fun _ hr => ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩

private theorem middle_eq_ae {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    endsRemovedSet t a b ∩ Icc a b =ᵐ[volume] Icc (a + 1) (b - 1) ∩ Icc a b := by
  have hn (r : ℝ) : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ r := by
    simpa only [ae_iff, not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton r : (volume : Measure ℝ) {r} = 0)
  filter_upwards [hn (a + 1), hn (b - 1)] with u hna hnb
  apply propext
  simp only [endsRemovedSet, mem_inter_iff, Set.mem_sdiff, mem_iUnion, exists_prop, mem_insert_iff,
    mem_singleton_iff, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hremove⟩, hua, hub⟩
    refine ⟨⟨?_, ?_⟩, hua, hub⟩
    · rcases ha.eq_or_lt with rfl | ha'
      · linarith
      · by_contra! h
        exact hremove ⟨a, ⟨Or.inl rfl, ha', hab.trans_le hb⟩, by linarith, h.le⟩
    · rcases hb.eq_or_lt with rfl | hb'
      · linarith
      · by_contra! h
        exact hremove ⟨b, ⟨Or.inr rfl, ha.trans_lt hab, hb'⟩, h.le, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, hua, hub⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, hua, hub⟩
    rintro ⟨r, ⟨rfl | rfl, _, _⟩, hr₁, hr₂⟩
    · exact hna (le_antisymm hr₂ h1)
    · exact hnb (le_antisymm h2 hr₁)

/-- On the fixed full bridge, the restored weight is the free weight times the middle weight. -/
public theorem restored_weight_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (η : Mollifier) {d v t a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂bridge 0 t 0 0,
      ENNReal.ofReal (weight η d v ξ (endsRemovedSet t a b) X ω) =
        ENNReal.ofReal (weight η d v ξ (intervalFreeSet t a b) X ω) *
        ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) (Path.clamp a b X) ω) := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hν (ω : Ω) : (bridgeKernel 0 t ∘ₖ ν) ω = bridge 0 t 0 0 := by
    ext S hS
    rw [Kernel.comp_apply' _ _ _ hS, Kernel.const_apply, lintegral_dirac, bridgeKernel_apply]
  have hE := endsRemoved_subset (t := t) (a := a) (b := b)
  have he := Removal.weight_split hξ η hd hv (by simp : (0 : ℝ≥0∞) < ⊤)
    (ha.trans_lt (hab.trans_le hb)) (measurableEndsRemoved t a b) (measurableSet_Icc (a := a) (b := b)) ν
  simp only [hν, inter_eq_left.2 hE, inter_eq_left.2 (sdiff_subset.trans hE),
    inter_eq_left.2 (inter_subset_left.trans hE)] at he
  filter_upwards [he] with ω hω
  filter_upwards [hω] with X hX
  rw [hX, weight_clamp η (inter_subset_right : Icc (a + 1) (b - 1) ∩ Icc a b ⊆ _) X ω]
  apply congrArg (ENNReal.ofReal (weight η d v ξ (intervalFreeSet t a b) X ω) * ·)
  apply congrArg ENNReal.ofReal
  exact weight_eq_of_ae η hd hv (by simp) ((measurableEndsRemoved t a b).inter measurableSet_Icc)
    (measurableSet_Icc.inter measurableSet_Icc)
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
    (middle_eq_ae ha hab hb) X ω

/-- The free weight factors into the two exterior clamped weights. -/
public theorem exterior_weight_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (η : Mollifier) {d v t a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂bridge 0 t 0 0,
      ENNReal.ofReal (weight η d v ξ (intervalFreeSet t a b) X ω) =
        ENNReal.ofReal (weight η d v ξ (endsRemovedSet t a b ∩ Iio a) (Path.clamp 0 a X) ω) *
        ENNReal.ofReal (weight η d v ξ (endsRemovedSet t a b ∩ Ioi b) (Path.clamp b t X) ω) := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hν (ω : Ω) : (bridgeKernel 0 t ∘ₖ ν) ω = bridge 0 t 0 0 := by
    ext S hS
    rw [Kernel.comp_apply' _ _ _ hS, Kernel.const_apply, lintegral_dirac, bridgeKernel_apply]
  have hE := endsRemoved_subset (t := t) (a := a) (b := b)
  have hF : intervalFreeSet t a b ⊆ Icc 0 t := sdiff_subset.trans hE
  have hleft : intervalFreeSet t a b ∩ Iio a = endsRemovedSet t a b ∩ Iio a := by
    ext u
    simp only [intervalFreeSet, mem_inter_iff, Set.mem_sdiff, mem_Iio, mem_Icc]
    constructor
    · tauto
    · rintro ⟨h, hu⟩
      exact ⟨⟨h, fun hw => hu.not_ge hw.1⟩, hu⟩
  have hright : intervalFreeSet t a b \ Iio a = endsRemovedSet t a b ∩ Ioi b := by
    ext u
    simp only [intervalFreeSet, mem_inter_iff, Set.mem_sdiff, mem_Iio, mem_Ioi, mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨h, hn⟩, hu⟩
      exact ⟨h, lt_of_not_ge fun hw => hn ⟨hu, hw⟩⟩
    · rintro ⟨h, hu⟩
      exact ⟨⟨h, fun hw => hu.not_ge hw.2⟩, hab.le.trans hu.le⟩
  have he := Removal.weight_split hξ η hd hv (by simp : (0 : ℝ≥0∞) < ⊤)
    (ha.trans_lt (hab.trans_le hb)) (I := intervalFreeSet t a b)
    ((measurableEndsRemoved t a b).diff (measurableSet_Icc (a := a) (b := b)))
    (measurableSet_Iio (a := a)) ν
  simp only [hν, inter_eq_left.2 hF, hleft, hright,
    inter_eq_left.2 (inter_subset_left.trans hE : endsRemovedSet t a b ∩ Iio a ⊆ _),
    inter_eq_left.2 (inter_subset_left.trans hE : endsRemovedSet t a b ∩ Ioi b ⊆ _)] at he
  filter_upwards [he] with ω hω
  filter_upwards [hω] with X hX
  rw [hX, weight_clamp η (show endsRemovedSet t a b ∩ Iio a ⊆ Icc 0 a from
    fun _ hu => ⟨(hE hu.1).1, hu.2.le⟩) X ω,
    weight_clamp η (show endsRemovedSet t a b ∩ Ioi b ⊆ Icc b t from
    fun _ hu => ⟨hu.2.le, (hE hu.1).2⟩) X ω, mul_comm]

end KPZ.OneIntervalProof
