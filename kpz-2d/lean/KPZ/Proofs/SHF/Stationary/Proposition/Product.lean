module

public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.Basic

/-!
# Limits in law of independent pairs

Step 1 of the proof of Proposition 4.1 of the SHF paper (`paper-shf/sections/04-stationary.tex:136`):
"The kernels `𝒵^{pl,(k)}` converge in law to SHF(θ_*), and they are independent of `ν^{(k)}_0`."
So the pair converges in law to the product of the two limits.

* `tendstoInDistribution_prodMk_of_indepFun`: if `X_k ⊥ Y_k`, `X_k → X'` and `Y_k → Y'` in law,
  then `(X_k, Y_k) → (X' ∘ fst, Y' ∘ snd)` in law under the product measure (continuity of the
  product of probability measures, `ProbabilityMeasure.continuous_prod`);
* `fddTendsto_sum_of_indepFun`: the same for families of real variables in finite-dimensional
  law; the families `X ⊕ Y` (indexed by a sum type) converge to the family of the product space.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- The law of `(f(ω₁), g(ω₂))` under `P₁ ⊗ P₂` is the product of the laws. -/
theorem map_prod_map_ae {Ω₁ Ω₂ E F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] [MeasurableSpace F] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {f : Ω₁ → E} {g : Ω₂ → F}
    (hf : AEMeasurable f P₁) (hg : AEMeasurable g P₂) :
    (P₁.map f).prod (P₂.map g) = (P₁.prod P₂).map (fun ω => (f ω.1, g ω.2)) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk,
    Measure.map_prod_map _ _ hf.measurable_mk hg.measurable_mk]
  refine Measure.map_congr ?_
  have h1 : (fun ω : Ω₁ × Ω₂ => f ω.1) =ᵐ[P₁.prod P₂] fun ω => hf.mk f ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.ae_eq_mk
  have h2 : (fun ω : Ω₁ × Ω₂ => g ω.2) =ᵐ[P₁.prod P₂] fun ω => hg.mk g ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.ae_eq_mk
  filter_upwards [h1, h2] with ω h1 h2
  simp only [Prod.map, h1, h2]

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]

/-- **Limits in law of independent pairs**: if `X_k ⊥ Y_k`, `X_k → X'` and `Y_k → Y'` in law, then
`(X_k, Y_k) → (X'(ω₁), Y'(ω₂))` in law under `P₁ ⊗ P₂`. -/
public theorem tendstoInDistribution_prodMk_of_indepFun {E F : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] [SecondCountableTopology F]
    [TopologicalSpace.PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : ∀ k, Ω k → E} {Y : ∀ k, Ω k → F} {X' : Ω₁ → E} {Y' : Ω₂ → F}
    (hind : ∀ k, IndepFun (X k) (Y k) (P k)) (hX : TendstoInDistribution X atTop X' P P₁)
    (hY : TendstoInDistribution Y atTop Y' P P₂) :
    TendstoInDistribution (fun k ω => (X k ω, Y k ω)) atTop (fun ω : Ω₁ × Ω₂ => (X' ω.1, Y' ω.2))
      P (P₁.prod P₂) := by
  have hX' : AEMeasurable (fun ω : Ω₁ × Ω₂ => X' ω.1) (P₁.prod P₂) :=
    hX.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hY' : AEMeasurable (fun ω : Ω₁ × Ω₂ => Y' ω.2) (P₁.prod P₂) :=
    hY.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine ⟨fun k => (hX.forall_aemeasurable k).prodMk (hY.forall_aemeasurable k),
    hX'.prodMk hY', ?_⟩
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (hX.tendsto.prodMk_nhds hY.tendsto)
  have hk : ∀ k, (⟨(P k).map (fun ω => (X k ω, Y k ω)), inferInstance⟩ :
      ProbabilityMeasure (E × F)) =
      ProbabilityMeasure.prod (⟨(P k).map (X k), inferInstance⟩ : ProbabilityMeasure E)
        ⟨(P k).map (Y k), inferInstance⟩ := by
    intro k
    apply Subtype.ext
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX.forall_aemeasurable k)
      (hY.forall_aemeasurable k)).1 (hind k)
  have hlim : (⟨(P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ => (X' ω.1, Y' ω.2)), inferInstance⟩ :
      ProbabilityMeasure (E × F)) =
      ProbabilityMeasure.prod (⟨P₁.map X', inferInstance⟩ : ProbabilityMeasure E)
        ⟨P₂.map Y', inferInstance⟩ := by
    apply Subtype.ext
    exact (map_prod_map_ae hX.aemeasurable_limit hY.aemeasurable_limit).symm
  simp only [hk, hlim]
  exact hprod

/-- **Limits in finite-dimensional law of independent families.** If for every `k` and all finite
lists of indices the vectors of `X_k` and of `Y_k` are independent, and `X_k → X'`, `Y_k → Y'` in
finite-dimensional law, then the joint family `X_k ⊕ Y_k` converges in finite-dimensional law to
`X' ⊕ Y'` read on the product space `(Ω₁ × Ω₂, P₁ ⊗ P₂)`. -/
public theorem fddTendsto_sum_of_indepFun {J₁ J₂ : Type*} [Nonempty J₁] [Nonempty J₂]
    {X : ∀ k, J₁ → Ω k → ℝ} {Y : ∀ k, J₂ → Ω k → ℝ} {X' : J₁ → Ω₁ → ℝ} {Y' : J₂ → Ω₂ → ℝ}
    (hind : ∀ k (n : ℕ) (j₁ : Fin n → J₁) (j₂ : Fin n → J₂),
      IndepFun (fun ω i => X k (j₁ i) ω) (fun ω i => Y k (j₂ i) ω) (P k))
    (hX : FddTendsto P X P₁ X') (hY : FddTendsto P Y P₂ Y') :
    FddTendsto P (fun k => Sum.elim (X k) (Y k)) (P₁.prod P₂)
      (Sum.elim (fun j ω => X' j ω.1) (fun j ω => Y' j ω.2)) := by
  classical
  intro n j
  obtain ⟨a₀⟩ := ‹Nonempty J₁›
  obtain ⟨b₀⟩ := ‹Nonempty J₂›
  let j₁ : Fin n → J₁ := fun i => (j i).elim id fun _ => a₀
  let j₂ : Fin n → J₂ := fun i => (j i).elim (fun _ => b₀) id
  let mask₁ : (Fin n → ℝ) → (Fin n → ℝ) := fun a i => if (j i).isLeft then a i else 0
  let mask₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun b i => if (j i).isLeft then 0 else b i
  have hm₁ : Continuous mask₁ := continuous_pi fun i => by
    by_cases h : (j i).isLeft
    · simp only [mask₁, h, ite_true]; exact continuous_apply i
    · simp only [mask₁, h]; exact continuous_const
  have hm₂ : Continuous mask₂ := continuous_pi fun i => by
    by_cases h : (j i).isLeft
    · simp only [mask₂, h, ite_true]; exact continuous_const
    · simp only [mask₂, h]; exact continuous_apply i
  have hA := (hX n j₁).continuous_comp hm₁
  have hB := (hY n j₂).continuous_comp hm₂
  have hAB := tendstoInDistribution_prodMk_of_indepFun
    (fun k => (hind k n j₁ j₂).comp hm₁.measurable hm₂.measurable) hA hB
  have hsum := hAB.continuous_comp (continuous_add : Continuous fun p : (Fin n → ℝ) ×
    (Fin n → ℝ) => p.1 + p.2)
  have e1 : ∀ k, (fun ω i => Sum.elim (X k) (Y k) (j i) ω) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ∘
        (fun ω => ((mask₁ ∘ fun ω i => X k (j₁ i) ω) ω, (mask₂ ∘ fun ω i => Y k (j₂ i) ω) ω)) := by
    intro k
    funext ω i
    simp only [Function.comp_apply, Pi.add_apply, mask₁, mask₂]
    rcases hji : j i with x | y
    · simp [hji, j₁]
    · simp [hji, j₂]
  have e2 : (fun (ω : Ω₁ × Ω₂) i => Sum.elim (fun j ω => X' j ω.1) (fun j ω => Y' j ω.2) (j i) ω) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ∘
        (fun ω : Ω₁ × Ω₂ => ((mask₁ ∘ fun ω i => X' (j₁ i) ω) ω.1,
          (mask₂ ∘ fun ω i => Y' (j₂ i) ω) ω.2)) := by
    funext ω i
    simp only [Function.comp_apply, Pi.add_apply, mask₁, mask₂]
    rcases hji : j i with x | y
    · simp [hji, j₁]
    · simp [hji, j₂]
  rw [e2, show (fun k ω i => Sum.elim (X k) (Y k) (j i) ω) = fun k => _ from funext e1]
  exact hsum

end KPZ.SHF.StationaryProof
