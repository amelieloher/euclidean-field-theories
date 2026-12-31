module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The random density on successful pairs

The selection and normalization in the proof of Lemma 9.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω Z ι : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  [Fintype ι] {μ : Measure Z} [SigmaFinite μ]

theorem concentration_select_pairs (i₀ : ι) (G : ι → Set (Z × Ω)) (B : ι → Set Z)
    (hG : ∀ i, MeasurableSet (G i)) (hB : ∀ i, MeasurableSet (B i))
    (hsub : ∀ i z ω, (z, ω) ∈ G i → z ∈ B i)
    (hfinite : μ (⋃ i, B i) ≠ ⊤)
    {τ : ℝ} (hτB : τ ≤ μ.real (B i₀)) :
    let E := ⋃ i, {ω | τ < μ.real {z | (z, ω) ∈ G i}}
    ∃ S : Set (Z × Ω), MeasurableSet S ∧
      (∀ ω, τ ≤ μ.real {z | (z, ω) ∈ S}) ∧
      (∀ z ω, (z, ω) ∈ S → z ∈ ⋃ i, B i) ∧
      (∀ z ω, ω ∉ E → ((z, ω) ∈ S ↔ z ∈ B i₀)) ∧
      (∀ z ω, ω ∈ E → (z, ω) ∈ S → ∃ i, (z, ω) ∈ G i) := by
  dsimp only
  classical
  let E := ⋃ i, {ω | τ < μ.real {z | (z, ω) ∈ G i}}
  have hE : MeasurableSet E := by
    refine MeasurableSet.iUnion fun i => measurableSet_lt measurable_const ?_
    exact (measurable_measure_prodMk_right (μ := μ) (hG i)).ennreal_toReal
  let S := ((⋃ i, G i) ∩ Prod.snd ⁻¹' E) ∪ (B i₀ ×ˢ Eᶜ)
  have hS : MeasurableSet S := ((MeasurableSet.iUnion hG).inter (measurable_snd hE)).union
    ((hB i₀).prod hE.compl)
  have hh (z ω) : (z, ω) ∈ S ↔
      ((∃ i, (z, ω) ∈ G i) ∧ ω ∈ E) ∨ (z ∈ B i₀ ∧ ω ∉ E) := by
    simp only [S, mem_union, mem_inter_iff, mem_iUnion, mem_preimage, mem_prod, mem_compl_iff]
  have hSK (z ω) (hz : (z, ω) ∈ S) : z ∈ ⋃ i, B i := by
    rcases (hh z ω).mp hz with ⟨⟨i, hi⟩, _⟩ | ⟨hi, _⟩
    · exact mem_iUnion.2 ⟨i, hsub i z ω hi⟩
    · exact mem_iUnion.2 ⟨i₀, hi⟩
  have hoff (z ω) (hω : ω ∉ E) : (z, ω) ∈ S ↔ z ∈ B i₀ := by simp [hh, hω]
  refine ⟨S, hS, ?_, hSK, hoff, ?_⟩
  · intro ω
    by_cases hω : ω ∈ E
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hω
      have hmono : μ.real {z | (z, ω) ∈ G i} ≤ μ.real {z | (z, ω) ∈ S} :=
        measureReal_mono (fun z hz => (hh z ω).mpr (Or.inl ⟨⟨i, hz⟩, hω⟩))
          (ne_of_lt ((measure_mono fun z hz => hSK z ω hz).trans_lt (lt_top_iff_ne_top.mpr hfinite)))
      exact (le_of_lt (show τ < μ.real {z | (z, ω) ∈ G i} from hi)).trans hmono
    · have hset : {z | (z, ω) ∈ S} = B i₀ := Set.ext fun z => hoff z ω hω
      rw [hset]
      exact hτB
  · intro z ω hω hz
    exact ((hh z ω).mp hz).elim And.left (fun h => False.elim (h.2 hω))

theorem concentration_uniform_density (S : Set (Z × Ω)) (K : Set Z)
    (hS : MeasurableSet S) (hSK : ∀ z ω, (z, ω) ∈ S → z ∈ K) (hK : μ K ≠ ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hmass : ∀ ω, τ ≤ μ.real {z | (z, ω) ∈ S}) :
    let D : Z × Ω → ℝ := fun p => S.indicator
      (fun p => (μ.real {z | (z, p.2) ∈ S})⁻¹) p
    Measurable D ∧ (∀ p, 0 ≤ D p) ∧
      (∀ ω, Integrable (fun z => D (z, ω)) μ ∧ ∫ z, D (z, ω) ∂μ = 1) ∧
      (∀ p, D p ≤ τ⁻¹) ∧
      (∀ p, p ∉ S → D p = 0) := by
  dsimp only
  let mass : Ω → ℝ := fun ω => μ.real {z | (z, ω) ∈ S}
  let D : Z × Ω → ℝ := S.indicator (fun p => (mass p.2)⁻¹)
  have hm : Measurable mass := (measurable_measure_prodMk_right (μ := μ) hS).ennreal_toReal
  have hpos ω : 0 < mass ω := hτ.trans_le (hmass ω)
  refine ⟨((hm.comp measurable_snd).inv).indicator hS, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp, inv_nonneg]
      exact (hpos p.2).le
    · simp only [indicator_of_notMem hp, le_rfl]
  · intro ω
    let T := {z | (z, ω) ∈ S}
    have hT : MeasurableSet T := measurable_prodMk_right hS
    have hTfin : μ T ≠ ⊤ :=
      ne_of_lt ((measure_mono (fun z hz => hSK z ω hz)).trans_lt (lt_top_iff_ne_top.mpr hK))
    have hD : (fun z => D (z, ω)) = T.indicator (fun _ => (mass ω)⁻¹) := by
      funext z
      by_cases hz : (z, ω) ∈ S <;> simp [D, T, hz]
    rw [hD, integral_indicator hT, setIntegral_const, smul_eq_mul]
    exact ⟨integrable_indicator_iff hT |>.2
        (integrable_const_iff (μ := μ.restrict T).2 (Or.inr ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩)),
      mul_inv_cancel₀ (hpos ω).ne'⟩
  · intro p
    by_cases hp : p ∈ S
    · exact (indicator_of_mem hp _).trans_le (inv_anti₀ hτ (hmass p.2))
    · simpa only [D, indicator_of_notMem hp] using inv_nonneg.mpr hτ.le
  · intro p hp
    exact indicator_of_notMem hp _

end KPZ
