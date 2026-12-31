module

public import KPZ.Proofs.Foundations.Information.Characterization
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Data processing with measurable side information

For each value of the side information, the conditional law is pushed forward
by a fixed map on the corresponding event. Apply the data processing inequality
for KL from Mathlib, as used in Section 9.1 and the proof of Lemma 9.5.
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace KPZ

private theorem condLawDiscrete_map_with_side {Ω α β γ : Type}
    {mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Z : Ω → β} (g : α × β → γ)
    (hX : Measurable[mΩ] X) (hm : m ≤ mΩ) (hZ : Measurable[m] Z) :
    ∀ᵐ ω ∂μ, condLawDiscrete μ m (fun u => g (X u, Z u)) ω =
      (condLawDiscrete μ m X ω).map (fun x => g (x, Z ω)) := by
  let Y : Ω → γ := fun ω => g (X ω, Z ω)
  have hY : Measurable[mΩ] Y :=
    (measurable_of_countable g).comp (hX.prodMk (hZ.mono hm le_rfl))
  obtain ⟨_, hXm, hXi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  obtain ⟨_, hYm, hYi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ γ Y hY m hm
  have hatom (z : β) (y : γ) :
      ∀ᵐ ω ∂μ, Z ω = z →
        condLawDiscrete μ m Y ω {y} =
          condLawDiscrete μ m X ω ((fun x => g (x, z)) ⁻¹' {y}) := by
    let E := Z ⁻¹' {z}
    let S := (fun x => g (x, z)) ⁻¹' {y}
    have hE : MeasurableSet[m] E := hZ (measurableSet_singleton z)
    have hE' : MeasurableSet[mΩ] E := hm E hE
    let p : Ω → ℝ≥0∞ := E.indicator (fun ω => condLawDiscrete μ m Y ω {y})
    let q : Ω → ℝ≥0∞ := E.indicator (fun ω => condLawDiscrete μ m X ω S)
    have hp : Measurable[m] p := (hYm {y}).indicator hE
    have hq : Measurable[m] q := (hXm S).indicator hE
    have heq : p =ᵐ[μ] q := by
      refine ae_of_ae_trim hm (μ := μ) (P := fun ω => p ω = q ω) ?_
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hp hq fun B hB _ => ?_
      rw [setLIntegral_trim hm hp hB, setLIntegral_trim hm hq hB]
      simp only [p, q, lintegral_indicator hE', Measure.restrict_restrict hE']
      rw [hYi {y} (E ∩ B) (hE.inter hB), hXi S (E ∩ B) (hE.inter hB)]
      congr 1
      ext ω
      constructor
      · rintro ⟨⟨he, hb⟩, hy⟩
        have hz : Z ω = z := he
        exact ⟨⟨he, hb⟩, by simpa only [Y, S, mem_preimage, hz] using hy⟩
      · rintro ⟨⟨he, hb⟩, hx⟩
        have hz : Z ω = z := he
        exact ⟨⟨he, hb⟩, by simpa only [Y, S, mem_preimage, hz] using hx⟩
    filter_upwards [heq] with ω hω hz
    have he : ω ∈ E := hz
    simpa only [p, q, indicator_of_mem he] using hω
  have hall := ae_all_iff.2 fun z => ae_all_iff.2 fun y => hatom z y
  filter_upwards [hall] with ω hω
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  exact hω (Z ω) y rfl

public theorem condMutualInfoMapLe : CondMutualInfoMapLe.Stmt := by
  intro Ω mΩ μ hμ α β γ mα cα sα mβ cβ sβ mγ cγ sγ X Z g hX 𝒜 𝒢 h𝒜 h𝒢 hZ
  have hsup : 𝒜 ⊔ 𝒢 ≤ mΩ := sup_le h𝒜 h𝒢
  obtain ⟨hP, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX (𝒜 ⊔ 𝒢) hsup
  obtain ⟨hQ, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX 𝒢 h𝒢
  unfold condMutualInfo
  apply lintegral_mono_ae
  filter_upwards [hP, hQ, condLawDiscrete_map_with_side (mΩ := mΩ) (m := 𝒜 ⊔ 𝒢) g hX hsup (hZ.mono le_sup_right le_rfl),
    condLawDiscrete_map_with_side (mΩ := mΩ) (m := 𝒢) g hX h𝒢 hZ] with ω hp hq hmapP hmapQ
  rw [hmapP, hmapQ]
  exact klDiv_map_le _ _ (measurable_of_countable _)

end KPZ
