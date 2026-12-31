module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence in law: tools for Section 7.3 of the SHF paper

* `tendstoInDistribution_of_badSets`: convergence in law on one probability space from
  "convergence in probability" in the following form: there are bad events `B m j` with
  `P(B m j) → 0` as `j → ∞` for each `m`, and `X (ψ m) ω → Y ω` whenever `ω ∉ B m (ψ m)` for all
  large `m`. (Every subsequence has a further subsequence along which `X → Y` almost surely, by
  Borel–Cantelli; and almost sure convergence gives convergence in law.) This is the form of the
  convergence in probability in `C(ℝ⁴)^n` of the proof of Lemma 7.3(i),
  `paper-shf/sections/07-polymer.tex:144`, without a metric on `C(ℝ⁴)`.
* `TendstoInDistribution.congr_ae`: convergence in law only depends on the random variables up
  to null sets.
* `TendstoInDistribution.prodMk_const`: if `X k → Z` in law (on varying spaces) and the
  deterministic `c k → c₀`, then `(X k, c k) → (Z, c₀)` in law (the product of the laws with the
  Dirac masses, `ProbabilityMeasure.continuous_prod`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

section BadSets

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Convergence in law from small bad events** (convergence in probability without a metric). -/
public theorem tendstoInDistribution_of_badSets {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ j, AEMeasurable (X j) P) (hY : AEMeasurable Y P) (B : ℕ → ℕ → Set Ω)
    (hB : ∀ m, Tendsto (fun j => P (B m j)) atTop (𝓝 0))
    (hconv : ∀ (ψ : ℕ → ℕ) (ω : Ω), (∀ᶠ m in atTop, ω ∉ B m (ψ m)) →
      Tendsto (fun m => X (ψ m) ω) atTop (𝓝 (Y ω))) :
    TendstoInDistribution X atTop Y (fun _ => P) P := by
  refine ⟨hX, hY, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hφ : ∀ m, ∃ j, P (B m (ns j)) ≤ (2⁻¹ : ℝ≥0∞) ^ m := fun m =>
    ((ENNReal.tendsto_nhds_zero.1 ((hB m).comp hns)) _
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) m)).exists
  choose φ hφ using hφ
  have hsum : (∑' m, P (B m (ns (φ m)))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφ)
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  have hae : ∀ᵐ ω ∂P, Tendsto (fun m => X (ns (φ m)) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [(ae_eventually_notMem hsum : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ B m (ns (φ m)))]
      with ω hω
    exact hconv (fun m => ns (φ m)) ω hω
  exact ⟨φ, (tendstoInDistribution_of_ae_tendsto (fun m => hX (ns (φ m))) hY hae).tendsto⟩

end BadSets

section Congr

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}

/-- Convergence in law is unchanged by changing the random variables on null sets. -/
public theorem TendstoInDistribution.congr_ae {X Y : ∀ i, Ω i → E} {Z Z' : Ω' → E}
    (h : TendstoInDistribution X l Z μ μ') (hXY : ∀ i, X i =ᵐ[μ i] Y i) (hZ : Z =ᵐ[μ'] Z') :
    TendstoInDistribution Y l Z' μ μ' := by
  refine ⟨fun i => (h.forall_aemeasurable i).congr (hXY i), h.aemeasurable_limit.congr hZ, ?_⟩
  have e1 : ∀ i, (μ i).map (Y i) = (μ i).map (X i) := fun i => (Measure.map_congr (hXY i)).symm
  have e2 : μ'.map Z' = μ'.map Z := (Measure.map_congr hZ).symm
  simp_rw [e1, e2]
  exact h.tendsto

/-- A deterministic convergent sequence can be adjoined to a sequence converging in law. -/
public theorem TendstoInDistribution.prodMk_const {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ μ') {c : ι → F} {c₀ : F} (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInDistribution (fun i ω => (X i ω, c i)) l (fun ω => (Z ω, c₀)) μ μ' := by
  have hm : ∀ a : F, Measurable fun x : E => (x, a) := fun a =>
    measurable_id.prodMk measurable_const
  refine ⟨fun i => (h.forall_aemeasurable i).prodMk aemeasurable_const,
    h.aemeasurable_limit.prodMk aemeasurable_const, ?_⟩
  have hlaw : ∀ i, ProbabilityMeasure.prod (⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure E)
      (diracProba (c i)) = (⟨(μ i).map (fun ω => (X i ω, c i)), inferInstance⟩ :
        ProbabilityMeasure (E × F)) := by
    intro i
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ i).map (X i)).prod (Measure.dirac (c i)) = (μ i).map (fun ω => (X i ω, c i))
    rw [Measure.prod_dirac,
      AEMeasurable.map_map_of_aemeasurable (hm (c i)).aemeasurable (h.forall_aemeasurable i)]
    rfl
  have hlaw' : ProbabilityMeasure.prod (⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure E)
      (diracProba c₀) = (⟨μ'.map (fun ω => (Z ω, c₀)), inferInstance⟩ :
        ProbabilityMeasure (E × F)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ'.map Z).prod (Measure.dirac c₀) = μ'.map (fun ω => (Z ω, c₀))
    rw [Measure.prod_dirac,
      AEMeasurable.map_map_of_aemeasurable (hm c₀).aemeasurable h.aemeasurable_limit]
    rfl
  have ht := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (h.tendsto.prodMk_nhds ((continuous_diracProba.tendsto c₀).comp hc))
  simp only at ht
  rw [hlaw'] at ht
  exact ht.congr hlaw

end Congr

end KPZ.SHF.StrongLimitsProof
