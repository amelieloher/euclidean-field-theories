module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Means of products of independent random kernels

The probabilistic core of Lemma 4.5(i) of the SHF paper (`paper-shf/sections/04-stationary.tex:121`:
"The kernels in (e.J) are independent of each other and of `𝓗_{s₀}`, with the means
`p_{t_j-s_j}(x_j - x'_j)`, and the heat kernels compose").

* `AEMeas m P f`: `f` agrees almost everywhere with an `m`-measurable function.
* `lintegral_mul_indep`: `E[f g] = E[f] E[g]` for `f`, `g` almost everywhere measurable for
  independent σ-algebras.
* `ae_eq_set_of_sup`: an event of `m ⊔ σ(X)` agrees almost surely with an event of `m` if `X`
  agrees almost surely with an `m`-measurable variable.
* `lintegral_mean`: for random kernels `G(x, ω)`, `K(v, ω)` with `G(x, ·)` (almost surely) a
  function of `m₀`, `K(v, ·)` of `m₁`, `m₀ ⊥ m₁` and `E[K(v, ·)] = κ(v)`:
  `E[∫ G(x) K(v) F(x, v) d(x, v)] = ∫ E[G(x)] κ(v) F(x, v) d(x, v)` (Tonelli and independence).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

variable {Ω : Type*} {m₀ m₁ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `f` agrees `P`-almost everywhere with an `m`-measurable function. -/
@[expose] public def AEMeas (m : MeasurableSpace Ω) (P : @Measure Ω mΩ) (f : Ω → ℝ≥0∞) : Prop :=
  ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧ f =ᵐ[P] g

public theorem AEMeas.mono {m m' : MeasurableSpace Ω} (h : m ≤ m') {f : Ω → ℝ≥0∞}
    (hf : AEMeas m P f) : AEMeas m' P f := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg.mono h le_rfl, he⟩

public theorem AEMeas.mul {m : MeasurableSpace Ω} {f g : Ω → ℝ≥0∞} (hf : AEMeas m P f)
    (hg : AEMeas m P g) : AEMeas m P (fun ω => f ω * g ω) := by
  obtain ⟨f', hf', hfe⟩ := hf
  obtain ⟨g', hg', hge⟩ := hg
  exact ⟨fun ω => f' ω * g' ω, hf'.mul hg', hfe.mul hge⟩

public theorem AEMeas.const {m : MeasurableSpace Ω} (c : ℝ≥0∞) :
    AEMeas m P (fun _ => c) :=
  ⟨fun _ => c, measurable_const, EventuallyEq.rfl⟩

public theorem AEMeas.congr {m : MeasurableSpace Ω} {f g : Ω → ℝ≥0∞} (hf : AEMeas m P f)
    (h : f =ᵐ[P] g) : AEMeas m P g := by
  obtain ⟨f', hf', hfe⟩ := hf
  exact ⟨f', hf', h.symm.trans hfe⟩

public theorem AEMeas.aemeasurable {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ≥0∞}
    (hf : AEMeas m P f) : AEMeasurable f P := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg.mono hm le_rfl, he⟩

/-- `E[f g] = E[f] E[g]` for `f`, `g` almost everywhere measurable for independent σ-algebras. -/
public theorem lintegral_mul_indep (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
    (hind : Indep m₀ m₁ P) {f g : Ω → ℝ≥0∞} (hf : AEMeas m₀ P f) (hg : AEMeas m₁ P g) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := by
  obtain ⟨f', hf', hfe⟩ := hf
  obtain ⟨g', hg', hge⟩ := hg
  have h1 : ∫⁻ ω, f ω * g ω ∂P = ∫⁻ ω, f' ω * g' ω ∂P := lintegral_congr_ae (hfe.mul hge)
  rw [h1, lintegral_congr_ae hfe, lintegral_congr_ae hge]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h₀ h₁ hind hf' hg'

/-- An event of `m ⊔ σ(X)` agrees almost surely with an event of `m`, if `X` agrees almost surely
with an `m`-measurable variable. -/
public theorem ae_eq_set_of_sup {m : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E]
    {X φ : Ω → E} (hφ : Measurable[m] φ) (hX : X =ᵐ[P] φ) {A : Set Ω}
    (hA : MeasurableSet[m ⊔ MeasurableSpace.comap X inferInstance] A) :
    ∃ A' : Set Ω, MeasurableSet[m] A' ∧ A =ᵐ[P] A' := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => ∃ A' : Set Ω, MeasurableSet[m] A' ∧ A =ᵐ[P] A'
      measurableSet_empty := ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
      measurableSet_compl := by
        rintro A ⟨A', hA', he⟩
        exact ⟨A'ᶜ, hA'.compl, he.compl⟩
      measurableSet_iUnion := by
        intro f hf
        choose g hg he using hf
        exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, Filter.EventuallyEqSet.countable_iUnion he⟩ }
  have hle : m ⊔ MeasurableSpace.comap X inferInstance ≤ C := by
    refine sup_le (fun A hA => ⟨A, hA, EventuallyEq.rfl⟩) ?_
    rintro A ⟨B, hB, rfl⟩
    refine ⟨φ ⁻¹' B, hφ hB, ?_⟩
    filter_upwards [hX] with ω hω
    simp only [Set.mem_preimage, hω]
  exact hle A hA

/-- The indicator of an event that agrees almost surely with an event of `m`. -/
public theorem AEMeas.indicator {m : MeasurableSpace Ω} {A : Set Ω}
    (hA : ∃ A' : Set Ω, MeasurableSet[m] A' ∧ A =ᵐ[P] A') :
    AEMeas m P (A.indicator 1) := by
  obtain ⟨A', hA', he⟩ := hA
  refine ⟨A'.indicator 1, (measurable_const.indicator hA'), ?_⟩
  filter_upwards [he] with ω hω
  simp only [Set.indicator, Pi.one_apply]
  by_cases h : ω ∈ A
  · have : ω ∈ A' := by rw [← (show (ω ∈ A) = (ω ∈ A') from hω)]; exact h
    simp [h, this]
  · have : ω ∉ A' := by rw [← (show (ω ∈ A) = (ω ∈ A') from hω)]; exact h
    simp [h, this]

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {μX : Measure X} {μV : Measure V}
  [SFinite μX] [SFinite μV] [SFinite P]

/-- **The mean of a product of independent random kernels.** -/
public theorem lintegral_mean (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
    (hind : Indep m₀ m₁ P) {G : X → Ω → ℝ≥0∞}
    (hG : Measurable (fun p : X × Ω => G p.1 p.2)) (hG₀ : ∀ x, AEMeas m₀ P (G x))
    {K : V → Ω → ℝ≥0∞} (hK : Measurable (fun p : V × Ω => K p.1 p.2))
    (hK₁ : ∀ v, AEMeas m₁ P (K v)) {κ : V → ℝ≥0∞} (hκ : ∀ v, ∫⁻ ω, K v ω ∂P = κ v)
    {Fn : X × V → ℝ≥0∞} (hF : Measurable Fn) :
    ∫⁻ ω, ∫⁻ u, G u.1 ω * K u.2 ω * Fn u ∂(μX.prod μV) ∂P =
      ∫⁻ u, (∫⁻ ω, G u.1 ω ∂P) * κ u.2 * Fn u ∂(μX.prod μV) := by
  have hm : Measurable (fun p : Ω × (X × V) => G p.2.1 p.1 * K p.2.2 p.1 * Fn p.2) := by
    have h1 : Measurable (fun p : Ω × (X × V) => G p.2.1 p.1) :=
      hG.comp (measurable_snd.fst.prodMk measurable_fst)
    have h2 : Measurable (fun p : Ω × (X × V) => K p.2.2 p.1) :=
      hK.comp (measurable_snd.snd.prodMk measurable_fst)
    exact (h1.mul h2).mul (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hGK : Measurable (fun ω => G u.1 ω * K u.2 ω) :=
    (hG.comp (measurable_const.prodMk measurable_id)).mul
      (hK.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_mul_const _ hGK, lintegral_mul_indep h₀ h₁ hind (hG₀ u.1) (hK₁ u.2), hκ]

end KPZ.SHF.PiecesProof
