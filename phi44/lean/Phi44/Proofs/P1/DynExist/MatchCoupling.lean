module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# A matching coupling for two probability measures with a common partition of unity

Let `μ` on `X` and `ν` on `Y` be probability measures and let `ρ_i`, `σ_i` be partitions of unity (countably many measurable
`[0,∞]`-valued functions with `∑ᵢ ρ_i = 1`). The masses `a_i = ∫ ρ_i dμ`, `b_i = ∫ σ_i dν` are matched cell by cell: the
mass `min (a_i) (b_i)` of cell `i` is coupled inside the cell, the rest by the product coupling. The cost of the coupling
is at most the cost on the matched pairs plus the cost on the unmatched mass. This is the elementary half of Skorokhod's
representation, used for the initial fields of the tori in Lemma 13.1.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.DynExist

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The coupling `m⁻¹ • (α ⊗ β)` of two finite measures of the same mass `m`. -/
noncomputable def eqCoupling (α : Measure X) (β : Measure Y) : Measure (X × Y) :=
  (α Set.univ)⁻¹ • α.prod β

theorem eqCoupling_fst (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α Set.univ = β Set.univ) : (eqCoupling α β).map Prod.fst = α := by
  unfold eqCoupling
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul, ← h]
  rcases eq_or_ne (α Set.univ) 0 with h0 | h0
  · have : α = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [this]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]

theorem eqCoupling_snd (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α Set.univ = β Set.univ) : (eqCoupling α β).map Prod.snd = β := by
  unfold eqCoupling
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul, h]
  rcases eq_or_ne (β Set.univ) 0 with h0 | h0
  · have : β = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [this]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]

theorem lintegral_eqCoupling_le (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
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

private theorem ae_ne_zero_smul_withDensity (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    ∀ᵐ x ∂(c • μ.withDensity f), f x ≠ 0 :=
  Measure.ae_smul_measure ((ae_withDensity_iff hf).2 (Filter.Eventually.of_forall fun _ h => h)) c

private theorem ae_pair_ne_zero (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (c d : ℝ≥0∞) :
    ∀ᵐ z ∂((c • μ.withDensity f).prod (d • ν.withDensity g)), f z.1 ≠ 0 ∧ g z.2 ≠ 0 := by
  have hs : MeasurableSet {z : X × Y | f z.1 ≠ 0 ∧ g z.2 ≠ 0} :=
    ((hf.comp measurable_fst) (measurableSet_singleton 0).compl).inter
      ((hg.comp measurable_snd) (measurableSet_singleton 0).compl)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
  filter_upwards [ae_ne_zero_smul_withDensity μ hf c] with x hx
  filter_upwards [ae_ne_zero_smul_withDensity ν hg d] with y hy
  exact ⟨hx, hy⟩

/-- **The matching coupling.** Two probability measures with partitions of unity `ρ`, `σ` have a coupling `π` whose cost is
bounded by the cost `D` on the matched pairs plus the integrals of the dominating functions `G`, `H` against the unmatched
parts `μr ≤ μ`, `νr ≤ ν`, of mass `1 − ∑ᵢ min (∫ρᵢ dμ) (∫σᵢ dν)`. -/
theorem exists_matching_coupling [Countable ι] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ι → X → ℝ≥0∞) (σ : ι → Y → ℝ≥0∞) (hρ : ∀ i, Measurable (ρ i)) (hσ : ∀ i, Measurable (σ i))
    (hsρ : ∀ x, ∑' i, ρ i x = 1) (hsσ : ∀ y, ∑' i, σ i y = 1) :
    ∃ (π : Measure (X × Y)) (μr : Measure X) (νr : Measure Y),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ μr ≤ μ ∧ νr ≤ ν ∧
      μr Set.univ = 1 - ∑' i, min (∫⁻ x, ρ i x ∂μ) (∫⁻ y, σ i y ∂ν) ∧
      νr Set.univ = 1 - ∑' i, min (∫⁻ x, ρ i x ∂μ) (∫⁻ y, σ i y ∂ν) ∧
      ∀ (D : ℝ≥0∞) (c : X × Y → ℝ≥0∞) (G : X → ℝ≥0∞) (H : Y → ℝ≥0∞),
        Measurable G → Measurable H →
        (∀ i x y, ρ i x ≠ 0 → σ i y ≠ 0 → c (x, y) ≤ D) → (∀ x y, c (x, y) ≤ G x + H y) →
        ∫⁻ p, c p ∂π ≤ D + ∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr := by
  classical
  set a : ι → ℝ≥0∞ := fun i => ∫⁻ x, ρ i x ∂μ with ha_def
  set b : ι → ℝ≥0∞ := fun i => ∫⁻ y, σ i y ∂ν with hb_def
  set m : ι → ℝ≥0∞ := fun i => min (a i) (b i) with hm_def
  have ha_sum : ∑' i, a i = 1 := by
    simp only [ha_def]
    rw [← lintegral_tsum (fun i => (hρ i).aemeasurable)]
    simp [hsρ]
  have hb_sum : ∑' i, b i = 1 := by
    simp only [hb_def]
    rw [← lintegral_tsum (fun i => (hσ i).aemeasurable)]
    simp [hsσ]
  have ha_le : ∀ i, a i ≤ 1 := fun i => (ENNReal.le_tsum i).trans ha_sum.le
  have hb_le : ∀ i, b i ≤ 1 := fun i => (ENNReal.le_tsum i).trans hb_sum.le
  have hma : ∀ i, m i ≤ a i := fun i => min_le_left _ _
  have hmb : ∀ i, m i ≤ b i := fun i => min_le_right _ _
  set M : ℝ≥0∞ := ∑' i, m i with hM_def
  have hM_le : M ≤ 1 := ha_sum ▸ ENNReal.tsum_le_tsum hma
  -- the fractions of each cell that are matched
  set c : ι → ℝ≥0∞ := fun i => m i / a i with hc_def
  set d : ι → ℝ≥0∞ := fun i => m i / b i with hd_def
  have hca : ∀ i, c i * a i = m i := by
    intro i
    rcases eq_or_ne (a i) 0 with h0 | h0
    · have : m i = 0 := le_antisymm (h0 ▸ hma i) bot_le
      simp [h0, this]
    · exact ENNReal.div_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (ha_le i))
  have hdb : ∀ i, d i * b i = m i := by
    intro i
    rcases eq_or_ne (b i) 0 with h0 | h0
    · have : m i = 0 := le_antisymm (h0 ▸ hmb i) bot_le
      simp [h0, this]
    · exact ENNReal.div_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (hb_le i))
  have hc1 : ∀ i, c i ≤ 1 := fun i => by
    rw [hc_def]; exact ENNReal.div_le_of_le_mul (by simpa using hma i)
  have hd1 : ∀ i, d i ≤ 1 := fun i => by
    rw [hd_def]; exact ENNReal.div_le_of_le_mul (by simpa using hmb i)
  -- the cells
  set μi : ι → Measure X := fun i => μ.withDensity (ρ i) with hμi
  set νi : ι → Measure Y := fun i => ν.withDensity (σ i) with hνi
  have hμi_univ : ∀ i, μi i Set.univ = a i := fun i => by
    simp [hμi, ha_def, withDensity_apply _ MeasurableSet.univ]
  have hνi_univ : ∀ i, νi i Set.univ = b i := fun i => by
    simp [hνi, hb_def, withDensity_apply _ MeasurableSet.univ]
  have hμsum : Measure.sum μi = μ := by
    have h1 := withDensity_tsum (μ := μ) hρ
    have h2 : (∑' i, ρ i) = fun _ => (1 : ℝ≥0∞) := funext fun x => by
      rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]; exact hsρ x
    rw [h2, withDensity_const, one_smul] at h1
    exact h1.symm
  have hνsum : Measure.sum νi = ν := by
    have h1 := withDensity_tsum (μ := ν) hσ
    have h2 : (∑' i, σ i) = fun _ => (1 : ℝ≥0∞) := funext fun x => by
      rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]; exact hsσ x
    rw [h2, withDensity_const, one_smul] at h1
    exact h1.symm
  -- matched and unmatched parts
  set α : ι → Measure X := fun i => c i • μi i with hα
  set β : ι → Measure Y := fun i => d i • νi i with hβ
  have hα_univ : ∀ i, α i Set.univ = m i := fun i => by
    simp only [hα, Measure.smul_apply, smul_eq_mul, hμi_univ, hca]
  have hβ_univ : ∀ i, β i Set.univ = m i := fun i => by
    simp only [hβ, Measure.smul_apply, smul_eq_mul, hνi_univ, hdb]
  set μr : Measure X := Measure.sum fun i => (1 - c i) • μi i with hμr
  set νr : Measure Y := Measure.sum fun i => (1 - d i) • νi i with hνr
  have hμdec : Measure.sum α + μr = μ := by
    rw [hμr, Measure.sum_add_sum, ← hμsum]
    congr 1
    funext i
    rw [hα]
    simp only
    rw [← add_smul, add_tsub_cancel_of_le (hc1 i), one_smul]
  have hνdec : Measure.sum β + νr = ν := by
    rw [hνr, Measure.sum_add_sum, ← hνsum]
    congr 1
    funext i
    rw [hβ]
    simp only
    rw [← add_smul, add_tsub_cancel_of_le (hd1 i), one_smul]
  have hM_ne : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le
  have hμr_univ : μr Set.univ = 1 - M := by
    have h1 : (Measure.sum α + μr) Set.univ = 1 := by rw [hμdec]; exact measure_univ
    rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ] at h1
    simp only [hα_univ] at h1
    exact ENNReal.eq_sub_of_add_eq hM_ne (by rw [add_comm]; exact h1)
  have hνr_univ : νr Set.univ = 1 - M := by
    have h1 : (Measure.sum β + νr) Set.univ = 1 := by rw [hνdec]; exact measure_univ
    rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ] at h1
    simp only [hβ_univ] at h1
    exact ENNReal.eq_sub_of_add_eq hM_ne (by rw [add_comm]; exact h1)
  have hμr_le : μr ≤ μ := hμdec ▸ Measure.le_add_left le_rfl
  have hνr_le : νr ≤ ν := hνdec ▸ Measure.le_add_left le_rfl
  have : ∀ i, IsFiniteMeasure (α i) := fun i =>
    ⟨by rw [hα_univ]; exact (hma i).trans_lt ((ha_le i).trans_lt ENNReal.one_lt_top)⟩
  have : ∀ i, IsFiniteMeasure (β i) := fun i =>
    ⟨by rw [hβ_univ]; exact (hmb i).trans_lt ((hb_le i).trans_lt ENNReal.one_lt_top)⟩
  have : IsFiniteMeasure μr := isFiniteMeasure_of_le μ hμr_le
  have : IsFiniteMeasure νr := isFiniteMeasure_of_le ν hνr_le
  have hαβ : ∀ i, α i Set.univ = β i Set.univ := fun i => (hα_univ i).trans (hβ_univ i).symm
  have hrr : μr Set.univ = νr Set.univ := hμr_univ.trans hνr_univ.symm
  refine ⟨Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr, μr, νr, ?_, ?_, hμr_le, hνr_le,
    hμr_univ, hνr_univ, ?_⟩
  · change (Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr).fst = μ
    rw [Measure.fst_add, Measure.fst_sum]
    have : ∀ i, (eqCoupling (α i) (β i)).fst = α i := fun i => eqCoupling_fst _ _ (hαβ i)
    simp only [this]
    rw [show (eqCoupling μr νr).fst = μr from eqCoupling_fst _ _ hrr]
    exact hμdec
  · change (Measure.sum (fun i => eqCoupling (α i) (β i)) + eqCoupling μr νr).snd = ν
    rw [Measure.snd_add, Measure.snd_sum]
    have : ∀ i, (eqCoupling (α i) (β i)).snd = β i := fun i => eqCoupling_snd _ _ (hαβ i)
    simp only [this]
    rw [show (eqCoupling μr νr).snd = νr from eqCoupling_snd _ _ hrr]
    exact hνdec
  · intro D c' G H hG hH hD hGH
    rw [lintegral_add_measure, lintegral_sum_measure]
    have hae : ∀ i, ∀ᵐ z ∂((α i).prod (β i)), c' z ≤ D := fun i => by
      filter_upwards [ae_pair_ne_zero μ ν (hρ i) (hσ i) (c i) (d i)] with z hz
      exact hD i z.1 z.2 hz.1 hz.2
    have h1 : ∑' i, ∫⁻ z, c' z ∂(eqCoupling (α i) (β i)) ≤ D := calc
      ∑' i, ∫⁻ z, c' z ∂(eqCoupling (α i) (β i)) ≤ ∑' i, D * m i :=
          ENNReal.tsum_le_tsum fun i =>
            (lintegral_eqCoupling_le (α i) (β i) (hαβ i) c' D (hae i)).trans (by rw [hα_univ])
      _ = D * M := ENNReal.tsum_mul_left
      _ ≤ D * 1 := by gcongr
      _ = D := mul_one _
    have h2 : ∫⁻ z, c' z ∂(eqCoupling μr νr) ≤ ∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr := by
      unfold eqCoupling
      rw [lintegral_smul_measure]
      by_cases hr0 : μr Set.univ = 0
      · have : μr = 0 := Measure.measure_univ_eq_zero.mp hr0
        simp [this]
      have hrt : μr Set.univ ≠ ⊤ := measure_ne_top _ _
      calc (μr Set.univ)⁻¹ * ∫⁻ z, c' z ∂(μr.prod νr)
          ≤ (μr Set.univ)⁻¹ * ∫⁻ z, (G z.1 + H z.2) ∂(μr.prod νr) :=
            mul_le_mul' le_rfl (lintegral_mono fun z => hGH z.1 z.2)
        _ = (μr Set.univ)⁻¹ * (νr Set.univ * ∫⁻ x, G x ∂μr + μr Set.univ * ∫⁻ y, H y ∂νr) := by
            rw [lintegral_add_left (f := fun z : X × Y => G z.1) (hG.comp measurable_fst)]
            have e1 : ∫⁻ z, G z.1 ∂(μr.prod νr) = νr Set.univ * ∫⁻ x, G x ∂μr := by
              rw [← lintegral_map hG measurable_fst, Measure.map_fst_prod, lintegral_smul_measure, smul_eq_mul]
            have e2 : ∫⁻ z, H z.2 ∂(μr.prod νr) = μr Set.univ * ∫⁻ y, H y ∂νr := by
              rw [← lintegral_map hH measurable_snd, Measure.map_snd_prod, lintegral_smul_measure, smul_eq_mul]
            rw [e1, e2]
        _ = ∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr := by
            rw [← hrr, mul_add, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul, one_mul]
    calc _ ≤ D + (∫⁻ x, G x ∂μr + ∫⁻ y, H y ∂νr) := add_le_add h1 h2
      _ = _ := by ring

end Phi44.Proofs.DynExist
