module

public import SigmaModel.Statements.Entropy.Moments
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Matching finite subpartitions, P2:L5424.
Adapted from the formalization of the four-dimensional model, lean/Phi44/Proofs/P1/DynExist/MatchCoupling.lean.
Unassigned mass is included in the residual measures. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.EntropyMoments

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The coupling `m⁻¹ • (α ⊗ β)` of two finite measures of the same mass `m`. -/
private noncomputable def eqCoupling (α : Measure X) (β : Measure Y) : Measure (X × Y) :=
  (α Set.univ)⁻¹ • α.prod β

private theorem eqCoupling_fst (α : Measure X) (β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α Set.univ = β Set.univ) : (eqCoupling α β).map Prod.fst = α := by
  unfold eqCoupling
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul, ← h]
  rcases eq_or_ne (α Set.univ) 0 with h0 | h0
  · have : α = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [this]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]

private theorem eqCoupling_snd (α : Measure X) (β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α Set.univ = β Set.univ) : (eqCoupling α β).map Prod.snd = β := by
  unfold eqCoupling
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul, h]
  rcases eq_or_ne (β Set.univ) 0 with h0 | h0
  · have : β = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [this]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]

private theorem lintegral_eqCoupling_le (α : Measure X) (β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α Set.univ = β Set.univ)
    (c : X × Y → ℝ≥0∞) (D : ℝ≥0∞) (hc : ∀ᵐ z ∂(α.prod β), c z ≤ D) :
    ∫⁻ z, c z ∂(eqCoupling α β) ≤ D * α Set.univ := by
  unfold eqCoupling
  rw [lintegral_smul_measure]
  have hu : (α.prod β) Set.univ = α Set.univ * β Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
  calc (α Set.univ)⁻¹ * ∫⁻ z, c z ∂(α.prod β)
      ≤ (α Set.univ)⁻¹ * ∫⁻ _, D ∂(α.prod β) := mul_le_mul' le_rfl (lintegral_mono_ae hc)
    _ = (α Set.univ)⁻¹ * (D * (α Set.univ * α Set.univ)) := by
        rw [lintegral_const, hu, ← h]
    _ = D * ((α Set.univ)⁻¹ * α Set.univ) * α Set.univ := by ring
    _ ≤ D * α Set.univ := by
        rcases eq_or_ne (α Set.univ) 0 with h0 | h0
        · simp [h0]
        · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), mul_one]

private theorem ae_ne_zero_smul_withDensity (μ : Measure X) {f : X → ℝ≥0∞}
    (hf : Measurable f) (c : ℝ≥0∞) :
    ∀ᵐ x ∂(c • μ.withDensity f), f x ≠ 0 :=
  Measure.ae_smul_measure ((ae_withDensity_iff hf).2 (Filter.Eventually.of_forall fun _ h => h)) c

private theorem ae_pair_ne_zero (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (c d : ℝ≥0∞) :
    ∀ᵐ z ∂((c • μ.withDensity f).prod (d • ν.withDensity g)), f z.1 ≠ 0 ∧ g z.2 ≠ 0 := by
  have hs : MeasurableSet {z : X × Y | f z.1 ≠ 0 ∧ g z.2 ≠ 0} :=
    ((hf.comp measurable_fst) (measurableSet_singleton 0).compl).inter
      ((hg.comp measurable_snd) (measurableSet_singleton 0).compl)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
  filter_upwards [ae_ne_zero_smul_withDensity μ hf c] with x hx
  filter_upwards [ae_ne_zero_smul_withDensity ν hg d] with y hy
  exact ⟨hx, hy⟩

/-- Match the common mass of each pair of subpartition weights and couple the
remaining measures by their normalized product. -/
theorem exists_matching_coupling [Countable ι] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ι → X → ℝ≥0∞) (σ : ι → Y → ℝ≥0∞)
    (hρ : ∀ i, Measurable (ρ i)) (hσ : ∀ i, Measurable (σ i))
    (hsρ : ∀ x, ∑' i, ρ i x ≤ 1) (hsσ : ∀ y, ∑' i, σ i y ≤ 1) :
    ∃ (π : Measure (X × Y)) (μr : Measure X) (νr : Measure Y),
      Bg.IsCoupling μ ν π ∧ μr ≤ μ ∧ νr ≤ ν ∧
      μr Set.univ = 1 - ∑' i, min (∫⁻ x, ρ i x ∂μ) (∫⁻ y, σ i y ∂ν) ∧
      νr Set.univ = 1 - ∑' i, min (∫⁻ x, ρ i x ∂μ) (∫⁻ y, σ i y ∂ν) ∧
      ∀ (D : ℝ≥0∞) (c : X × Y → ℝ≥0∞) (G : X → ℝ≥0∞) (H : Y → ℝ≥0∞),
        Measurable G → Measurable H →
        (∀ i x y, ρ i x ≠ 0 → σ i y ≠ 0 → c (x, y) ≤ D) →
        (∀ x y, c (x, y) ≤ G x + H y) →
        ∫⁻ p, c p ∂π ≤ D + ∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr := by
  classical
  let a (i : ι) := ∫⁻ x, ρ i x ∂μ
  let b (i : ι) := ∫⁻ y, σ i y ∂ν
  let m (i : ι) := min (a i) (b i)
  have ha_sum : ∑' i, a i ≤ 1 := by
    simp only [a]
    rw [← lintegral_tsum (fun i => (hρ i).aemeasurable)]
    exact (lintegral_mono hsρ).trans_eq (by simp)
  have hb_sum : ∑' i, b i ≤ 1 := by
    simp only [b]
    rw [← lintegral_tsum (fun i => (hσ i).aemeasurable)]
    exact (lintegral_mono hsσ).trans_eq (by simp)
  have ha_le (i : ι) : a i ≤ 1 := (ENNReal.le_tsum i).trans ha_sum
  have hb_le (i : ι) : b i ≤ 1 := (ENNReal.le_tsum i).trans hb_sum
  have hma (i : ι) : m i ≤ a i := min_le_left _ _
  have hmb (i : ι) : m i ≤ b i := min_le_right _ _
  let M := ∑' i, m i
  have hM : M ≤ 1 := (ENNReal.tsum_le_tsum hma).trans ha_sum
  let c (i : ι) := m i / a i
  let d (i : ι) := m i / b i
  have hratio {v w : ℝ≥0∞} (hv : v ≤ w) (hw : w ≤ 1) : v / w * w = v := by
    rcases eq_or_ne w 0 with h0 | h0
    · have : v = 0 := le_antisymm (h0 ▸ hv) bot_le
      simp [h0, this]
    · exact ENNReal.div_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hw)
  have hc1 (i : ι) : c i ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hma i)
  have hd1 (i : ι) : d i ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hmb i)
  let α (i : ι) := c i • μ.withDensity (ρ i)
  let β (i : ι) := d i • ν.withDensity (σ i)
  have hα (i : ι) : α i Set.univ = m i := by
    simp only [α, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using hratio (hma i) (ha_le i)
  have hβ (i : ι) : β i Set.univ = m i := by
    simp only [β, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using hratio (hmb i) (hb_le i)
  have hαle : Measure.sum α ≤ μ := by
    calc
      _ ≤ Measure.sum (fun i => μ.withDensity (ρ i)) :=
        by
          apply Measure.le_iff.2
          intro s hs
          rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
          exact ENNReal.tsum_le_tsum fun i => by
            simp only [α, Measure.smul_apply, smul_eq_mul]
            exact mul_le_of_le_one_left' (hc1 i)
      _ = μ.withDensity (∑' i, ρ i) := (withDensity_tsum hρ).symm
      _ ≤ μ.withDensity (fun _ => 1) := withDensity_mono (Filter.Eventually.of_forall fun x => by
        rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
        exact hsρ x)
      _ = μ := by simp
  have hβle : Measure.sum β ≤ ν := by
    calc
      _ ≤ Measure.sum (fun i => ν.withDensity (σ i)) :=
        by
          apply Measure.le_iff.2
          intro s hs
          rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
          exact ENNReal.tsum_le_tsum fun i => by
            simp only [β, Measure.smul_apply, smul_eq_mul]
            exact mul_le_of_le_one_left' (hd1 i)
      _ = ν.withDensity (∑' i, σ i) := (withDensity_tsum hσ).symm
      _ ≤ ν.withDensity (fun _ => 1) := withDensity_mono (Filter.Eventually.of_forall fun y => by
        rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
        exact hsσ y)
      _ = ν := by simp
  let : IsFiniteMeasure (Measure.sum α) := isFiniteMeasure_of_le μ hαle
  let : IsFiniteMeasure (Measure.sum β) := isFiniteMeasure_of_le ν hβle
  let μr := μ - Measure.sum α
  let νr := ν - Measure.sum β
  have hμdec : Measure.sum α + μr = μ := by
    rw [add_comm]; exact Measure.sub_add_cancel_of_le hαle
  have hνdec : Measure.sum β + νr = ν := by
    rw [add_comm]; exact Measure.sub_add_cancel_of_le hβle
  have hμr : μr Set.univ = 1 - M := by
    rw [Measure.sub_apply MeasurableSet.univ hαle, measure_univ,
      Measure.sum_apply _ MeasurableSet.univ]
    simp only [hα, M]
  have hνr : νr Set.univ = 1 - M := by
    rw [Measure.sub_apply MeasurableSet.univ hβle, measure_univ,
      Measure.sum_apply _ MeasurableSet.univ]
    simp only [hβ, M]
  have hμr_le : μr ≤ μ := hμdec ▸ Measure.le_add_left le_rfl
  have hνr_le : νr ≤ ν := hνdec ▸ Measure.le_add_left le_rfl
  have : ∀ i, IsFiniteMeasure (α i) := fun i =>
    ⟨by rw [hα]; exact (hma i).trans_lt ((ha_le i).trans_lt ENNReal.one_lt_top)⟩
  have : ∀ i, IsFiniteMeasure (β i) := fun i =>
    ⟨by rw [hβ]; exact (hmb i).trans_lt ((hb_le i).trans_lt ENNReal.one_lt_top)⟩
  have : IsFiniteMeasure μr := isFiniteMeasure_of_le μ hμr_le
  have : IsFiniteMeasure νr := isFiniteMeasure_of_le ν hνr_le
  have hαβ (i : ι) : α i Set.univ = β i Set.univ := (hα i).trans (hβ i).symm
  have hrr : μr Set.univ = νr Set.univ := hμr.trans hνr.symm
  refine ⟨Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr,
    μr, νr, ⟨?_, ?_⟩, hμr_le, hνr_le, hμr, hνr, ?_⟩
  · change (Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr).fst = μ
    rw [Measure.fst_add, Measure.fst_sum]
    simp only [show ∀ i, (eqCoupling (α i) (β i)).fst = α i from
      fun i => eqCoupling_fst _ _ (hαβ i)]
    rw [show (eqCoupling μr νr).fst = μr from eqCoupling_fst _ _ hrr]
    exact hμdec
  · change (Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr).snd = ν
    rw [Measure.snd_add, Measure.snd_sum]
    simp only [show ∀ i, (eqCoupling (α i) (β i)).snd = β i from
      fun i => eqCoupling_snd _ _ (hαβ i)]
    rw [show (eqCoupling μr νr).snd = νr from eqCoupling_snd _ _ hrr]
    exact hνdec
  · intro D cost G H hG hH hD hGH
    rw [lintegral_add_measure, lintegral_sum_measure]
    have hae (i : ι) : ∀ᵐ z ∂((α i).prod (β i)), cost z ≤ D := by
      filter_upwards [ae_pair_ne_zero μ ν (hρ i) (hσ i) (c i) (d i)] with z hz
      exact hD i z.1 z.2 hz.1 hz.2
    have h1 : ∑' i, ∫⁻ z, cost z ∂(eqCoupling (α i) (β i)) ≤ D := calc
      _ ≤ ∑' i, D * m i :=
        ENNReal.tsum_le_tsum fun i =>
          (lintegral_eqCoupling_le (α i) (β i) (hαβ i) cost D (hae i)).trans (by rw [hα])
      _ = D * M := ENNReal.tsum_mul_left
      _ ≤ D * 1 := by gcongr
      _ = D := mul_one _
    have h2 : ∫⁻ z, cost z ∂(eqCoupling μr νr) ≤ ∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr := by
      refine (lintegral_mono fun z : X × Y => hGH z.1 z.2).trans ?_
      rw [lintegral_add_left (f := fun z : X × Y => G z.1) (hG.comp measurable_fst),
        ← lintegral_map hG measurable_fst, ← lintegral_map hH measurable_snd,
        eqCoupling_fst _ _ hrr, eqCoupling_snd _ _ hrr]
    exact (add_le_add h1 h2).trans_eq (add_assoc _ _ _).symm

end SigmaModel.EntropyMoments


