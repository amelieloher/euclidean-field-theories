module

public import SigmaModel.Statements.Prob.Sphere
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Domination of the laws along the three arcs, for `GapTerminalPathLaw` (P2:L6217–6224)

`map_le_of_density`: a fixed map which preserves the reference measure, along which the density
does not drop by more than a constant. `glue_le_of_density`: the old values on a set of sites are
integrated out.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapTerminalPathLaw

/-- On the end arcs a fixed rotation preserves the reference measure, P2:L6217. -/
theorem map_le_of_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {ρ σ : Ω → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ)
    {C : ℝ≥0∞} (h : ∀ᵐ q ∂μ.withDensity ρ, ρ q ≤ C * σ (T q)) :
    (μ.withDensity ρ).map T ≤ C • μ.withDensity σ := by
  refine Measure.le_iff.2 fun E hE => ?_
  have h' := (ae_withDensity_iff hρ).1 h
  rw [Measure.map_apply hT.measurable hE, withDensity_apply _ (hT.measurable hE),
    Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE,
    ← hT.setLIntegral_comp_preimage hE hσ, ← lintegral_const_mul C (hσ.fun_comp hT.measurable)]
  refine setLIntegral_mono_ae ((hσ.comp hT.measurable).const_mul C).aemeasurable ?_
  filter_upwards [h'] with q hq _
  by_cases h0 : ρ q = 0
  · simp [h0]
  · exact hq h0

/-- A law obtained from independent random maps, each dominated by the same measure. -/
theorem map_prod_le {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] {P : Measure A} [SFinite P] {M : Measure Ω'} [IsProbabilityMeasure M]
    {Y : A × Ω' → Ω} (hY : Measurable Y) {ν : Measure Ω}
    (h : ∀ᵐ o ∂M, P.map (fun a => Y (a, o)) ≤ ν) : (P.prod M).map Y ≤ ν := by
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.map_apply hY hE, Measure.prod_apply_symm (hY hE)]
  calc ∫⁻ o, P ((fun a => (a, o)) ⁻¹' (Y ⁻¹' E)) ∂M ≤ ∫⁻ _, ν E ∂M := by
        refine lintegral_mono_ae (h.mono fun o ho => ?_)
        have hm : Measurable (fun a => Y (a, o)) := hY.comp measurable_prodMk_right
        have := Measure.le_iff'.1 ho E
        rwa [Measure.map_apply hm hE] at this
    _ = ν E := by simp

section Glue

variable {X S : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace S]

/-- Replace the values of `q` on `I` by `ζ`. -/
@[expose] def glueOn (I : Finset X) (z : (X → S) × (I → S)) : X → S :=
  fun x => if h : x ∈ I then z.2 ⟨x, h⟩ else z.1 x

omit [Fintype X] in
theorem measurable_glueOn (I : Finset X) : Measurable (glueOn (S := S) I) := by
  refine Measurable.of_eval fun x => ?_
  unfold glueOn
  by_cases h : x ∈ I
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_fst

/-- Fresh independent values on `I` do not change a product law. -/
theorem measurePreserving_glueOn (I : Finset X) (s : Measure S) [IsProbabilityMeasure s] :
    MeasurePreserving (glueOn I)
      ((Measure.pi fun _ : X => s).prod (Measure.pi fun _ : I => s))
      (Measure.pi fun _ : X => s) := by
  classical
  refine ⟨measurable_glueOn I, (Measure.pi_eq fun t ht => ?_).symm⟩
  have hpre : glueOn I ⁻¹' Set.univ.pi t =
      (Set.univ.pi fun x => if x ∈ I then Set.univ else t x) ×ˢ
        (Set.univ.pi fun i : I => t i.1) := by
    ext ⟨q, ζ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, glueOn]
    constructor
    · refine fun h => ⟨fun x => ?_, fun i => ?_⟩
      · by_cases hx : x ∈ I
        · simp [hx]
        · simpa [hx] using h x
      · simpa [i.2] using h i.1
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x ∈ I
      · simpa [hx] using h2 ⟨x, hx⟩
      · simpa [hx] using h1 x
  rw [Measure.map_apply (measurable_glueOn I) (MeasurableSet.univ_pi ht), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have h2 : ∏ i : I, s (t i.1) = ∏ x : X, (if x ∈ I then s (t x) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    exact Finset.prod_coe_sort I fun x => s (t x)
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- In the middle arc the old interior is integrated out, P2:L6219–6222. -/
theorem glue_le_of_density (I : Finset X) (s : Measure S) [IsProbabilityMeasure s]
    {ρ σ : (X → S) → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) {A V : Set (X → S)}
    (hA : MeasurableSet A) (hV : MeasurableSet V) {C : ℝ≥0∞}
    (hae : ∀ᵐ q ∂(Measure.pi fun _ : X => s).withDensity ρ, q ∈ A)
    (h : ∀ q ∈ A, ∀ v ∈ V, (∀ x ∉ I, q x = v x) → ρ q ≤ C * σ v)
    {E : Set (X → S)} (hE : MeasurableSet E) :
    ((((Measure.pi fun _ : X => s).withDensity ρ).prod (Measure.pi fun _ : I => s)).map
        (glueOn I)) (E ∩ V) ≤
      C * ((Measure.pi fun _ : X => s).withDensity σ) E := by
  set μ := Measure.pi fun _ : X => s with hμ
  set μI := Measure.pi fun _ : I => s with hμI
  set W : Set ((X → S) × (I → S)) := Prod.fst ⁻¹' A ∩ glueOn I ⁻¹' (E ∩ V) with hW
  have hWm : MeasurableSet W :=
    (measurable_fst hA).inter (measurable_glueOn I (hE.inter hV))
  rw [Measure.map_apply (measurable_glueOn I) (hE.inter hV)]
  have h1 : ((μ.withDensity ρ).prod μI) (glueOn I ⁻¹' (E ∩ V)) ≤
      ((μ.withDensity ρ).prod μI) W := by
    refine measure_mono_ae ?_
    have : ∀ᵐ z ∂(μ.withDensity ρ).prod μI, z.1 ∈ A :=
      Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [this] with z hz hzE
    exact ⟨hz, hzE⟩
  refine h1.trans ?_
  rw [prod_withDensity_left hρ, withDensity_apply _ hWm, withDensity_apply _ hE,
    ← (measurePreserving_glueOn I s).setLIntegral_comp_preimage hE hσ,
    ← lintegral_const_mul C (hσ.fun_comp (measurable_glueOn I))]
  refine (setLIntegral_mono ((hσ.comp (measurable_glueOn I)).const_mul C) fun z hz => ?_).trans
    (lintegral_mono_set fun z hz => (hz.2 : glueOn I z ∈ E ∩ V).1)
  refine h z.1 hz.1 _ hz.2.2 fun x hx => ?_
  simp [glueOn, hx]

end Glue

end SigmaModel.GapTerminalPathLaw
