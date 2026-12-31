module

public import SigmaModel.Proofs.Prob.Disintegration.JointDisintegration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Common fibres for pairs of submeasures

Tools for `DelSliceReduction.Stmt`, P2:L3927–3932.

* `map_piecewise_prod`: a product of probability measures splits into the coordinates
  off a finite set and the coordinates on it.
* `exists_fibre_pairs`: a pair measure with both marginals below a mixture of
  unnormalized fibre measures, and with a common base point, is a mixture of pair
  measures whose marginals are below the fibre measures.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelSliceReduction

/-- Two independent samples of a product law, glued along a finite set of coordinates,
have the product law. -/
theorem map_piecewise_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : Finset ι) :
    ((Measure.pi μ).prod (Measure.pi μ)).map (fun z => P.piecewise z.2 z.1) =
      Measure.pi μ := by
  have hm : Measurable fun z : (∀ i, α i) × (∀ i, α i) => P.piecewise z.2 z.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ P
    · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun z : (∀ i, α i) × (∀ i, α i) => P.piecewise z.2 z.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ P then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if i ∈ P then s i else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> have hi := h i <;> by_cases hP : i ∈ P <;>
        simp_all [Finset.piecewise]
    · intro h i
      have h1 := h.1 i
      have h2 := h.2 i
      by_cases hP : i ∈ P <;> simp_all [Finset.piecewise]
  rw [Measure.map_apply hm (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ P <;> simp [h]

/-- Fibres of a pair measure over a common base point. The fibre measures `L a` need not
be normalized; `hdis` says that `lam` is their mixture and that `r` reads the base point. -/
theorem exists_fibre_pairs {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountableOrCountablyGenerated A X]
    (μ : Measure A) [IsFiniteMeasure μ] (L : A → Measure X) (hL : Measurable L)
    (lam : Measure X) [IsFiniteMeasure lam] (r : X → A) (hr : Measurable r)
    (hdis : ∀ T : Set (A × X), MeasurableSet T →
      lam ((fun x => (r x, x)) ⁻¹' T) = ∫⁻ a, L a (Prod.mk a ⁻¹' T) ∂μ)
    (pair : Measure (X × X)) (h₁ : pair.map Prod.fst ≤ lam) (h₂ : pair.map Prod.snd ≤ lam)
    (hag : ∀ᵐ z ∂pair, r z.1 = r z.2) :
    ∃ ν : A → Measure (X × X),
      (∀ c : X × X → ℝ≥0∞, Measurable c →
        ∫⁻ z, c z ∂pair = ∫⁻ a, ∫⁻ z, c z ∂ν a ∂μ) ∧
      (∀ W : Set (A × (X × X)), MeasurableSet W → (∀ᵐ z ∂pair, (r z.1, z) ∈ W) →
        ∀ᵐ a ∂μ, ∀ᵐ z ∂ν a, (a, z) ∈ W) ∧
      ∀ᵐ a ∂μ, (ν a).map Prod.fst ≤ L a ∧ (ν a).map Prod.snd ≤ L a := by
  set m : A → ℝ≥0∞ := fun a => L a Set.univ with hm_def
  have hm : Measurable m := (Measure.measurable_coe MeasurableSet.univ).comp hL
  have hmtop : ∀ᵐ a ∂μ, m a < ∞ := by
    refine ae_lt_top hm ?_
    have h := hdis Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ] at h
    change ∫⁻ a, L a Set.univ ∂μ ≠ ∞
    rw [← h]
    exact measure_ne_top _ _
  set μ' := μ.withDensity m with hμ'
  -- the normalized fibres
  let L' : Kernel A X := ⟨fun a => (m a)⁻¹ • L a, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hm.inv.mul ((Measure.measurable_coe hs).comp hL)⟩
  have : IsFiniteKernel L' := ⟨1, ENNReal.one_lt_top, fun a => by
    change (m a)⁻¹ * m a ≤ 1
    exact ENNReal.inv_mul_le_one _⟩
  have hr' : Measurable fun x => (r x, x) := hr.prodMk measurable_id
  have hlam : lam.map (fun x => (r x, x)) = μ' ⊗ₘ L' := by
    ext T hT
    rw [Measure.map_apply hr' hT, hdis T hT, Measure.compProd_apply hT, hμ',
      lintegral_withDensity_eq_lintegral_mul _ hm (Kernel.measurable_kernel_prodMk_left hT)]
    refine lintegral_congr_ae ?_
    filter_upwards [hmtop] with a ha
    change L a _ = m a * ((m a)⁻¹ * L a _)
    by_cases h0 : m a = 0
    · rw [Measure.measure_univ_eq_zero.1 h0]
      simp
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ha.ne, one_mul]
  have : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    have h := hdis Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ] at h
    rw [hμ', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ a, L a Set.univ ∂μ < ∞
    rw [← h]
    exact measure_lt_top _ _
  set γ := pair.map (fun z => (r z.1, z)) with hγ
  have hg : Measurable fun z : X × X => (r z.1, z) :=
    (hr.comp measurable_fst).prodMk measurable_id
  have hγfst : γ.fst ≤ μ' := by
    have h1 : γ.fst = (pair.map Prod.fst).map r := by
      rw [hγ, Measure.fst, Measure.map_map measurable_fst hg,
        Measure.map_map hr measurable_fst]
      rfl
    have h2 : μ' = lam.map r := by
      ext s hs
      have h := hdis (Prod.fst ⁻¹' s) (measurable_fst hs)
      rw [Measure.map_apply hr hs, hμ', withDensity_apply _ hs, ← lintegral_indicator hs]
      refine Eq.trans (lintegral_congr fun a => ?_) h.symm
      by_cases has : a ∈ s
      · have he : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s : Set (A × X)) = Set.univ := by
          ext; simp [has]
        rw [Set.indicator_of_mem has, he]
      · have he : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s : Set (A × X)) = ∅ := by
          ext; simp [has]
        rw [Set.indicator_of_notMem has, he, measure_empty]
    rw [h1, h2]
    exact Measure.map_mono h₁ hr
  obtain ⟨C, hC, heq⟩ := ProbDisintegration.joint_disintegration μ' γ hγfst
  have hdom : ∀ π : X × X → X, Measurable π → γ.map (Prod.map id π) ≤ μ' ⊗ₘ L' →
      ∀ᵐ a ∂μ', (C a).map π ≤ (m a)⁻¹ • L a := by
    intro π hπ h
    rw [heq, ← Measure.compProd_map hπ] at h
    filter_upwards [ProbDisintegration.ae_kernel_le_of_compProd_le μ' (C.map π) L' h] with a ha
    rwa [Kernel.map_apply C hπ a] at ha
  have hfst : ∀ᵐ a ∂μ', (C a).map Prod.fst ≤ (m a)⁻¹ • L a := by
    refine hdom _ measurable_fst ?_
    rw [← hlam, hγ, Measure.map_map (measurable_id.prodMap measurable_fst) hg]
    have h : pair.map (Prod.map id Prod.fst ∘ fun z => (r z.1, z)) =
        (pair.map Prod.fst).map (fun x => (r x, x)) := by
      rw [Measure.map_map hr' measurable_fst]
      rfl
    rw [h]
    exact Measure.map_mono h₁ hr'
  have hsnd : ∀ᵐ a ∂μ', (C a).map Prod.snd ≤ (m a)⁻¹ • L a := by
    refine hdom _ measurable_snd ?_
    rw [← hlam, hγ, Measure.map_map (measurable_id.prodMap measurable_snd) hg]
    have h : pair.map (Prod.map id Prod.snd ∘ fun z => (r z.1, z)) =
        (pair.map Prod.snd).map (fun x => (r x, x)) := by
      rw [Measure.map_map hr' measurable_snd]
      refine Measure.map_congr ?_
      filter_upwards [hag] with z hz
      simp [hz]
    rw [h]
    exact Measure.map_mono h₂ hr'
  refine ⟨fun a => m a • C a, fun c hc => ?_, fun W hW hae => ?_, ?_⟩
  · have hc' : Measurable fun a => ∫⁻ z, c z ∂C a :=
      (Measure.measurable_lintegral hc).comp C.measurable
    have h : ∫⁻ z, c z ∂pair = ∫⁻ p, c p.2 ∂γ := by
      rw [hγ, lintegral_map (hc.fun_comp measurable_snd) hg]
    rw [h, heq, Measure.lintegral_compProd (hc.fun_comp measurable_snd), hμ',
      lintegral_withDensity_eq_lintegral_mul _ hm hc']
    refine lintegral_congr fun a => ?_
    simp [lintegral_smul_measure]
  · have h : ∀ᵐ p ∂(μ' ⊗ₘ C), p ∈ W := by
      rw [← heq, hγ]
      exact (ae_map_iff hg.aemeasurable hW).2 hae
    have h' := Measure.ae_ae_of_ae_compProd h
    rw [hμ', ae_withDensity_iff hm] at h'
    filter_upwards [h'] with a ha
    by_cases h0 : m a = 0
    · simp [h0]
    · exact Measure.ae_smul_measure (ha h0) _
  · rw [hμ', ae_withDensity_iff hm] at hfst hsnd
    filter_upwards [hfst, hsnd, hmtop] with a ha hb htop
    by_cases h0 : m a = 0
    · simp [h0, Measure.zero_le]
    have hscale : ∀ π : X × X → X, Measurable π → (C a).map π ≤ (m a)⁻¹ • L a →
        (m a • C a).map π ≤ L a := by
      intro π hπ h
      refine Measure.le_iff.2 fun s hs => ?_
      have hs' := h s
      rw [Measure.map_apply hπ hs, Measure.smul_apply, smul_eq_mul] at hs' ⊢
      refine (mul_le_mul_right hs' (m a)).trans_eq ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop.ne, one_mul]
    exact ⟨hscale _ measurable_fst (ha h0), hscale _ measurable_snd (hb h0)⟩

end SigmaModel.DelSliceReduction
