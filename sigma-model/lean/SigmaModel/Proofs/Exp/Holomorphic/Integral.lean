module

public import SigmaModel.Proofs.Exp.Holomorphic.Analysis
public import SigmaModel.Proofs.Exp.Holomorphic.Factors
public import SigmaModel.Proofs.Exp.Integrands.Cutoffs
public import SigmaModel.Proofs.Exp.Invariant.Sample
public import Mathlib.MeasureTheory.Integral.Prod

/-! Holomorphic selection weights at L1481–L1486 and L7030. -/

public section

namespace SigmaModel.HolomorphicOutputAux

open MeasureTheory Bg.Polymer IntegrandBounded

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- Bounded measurable factors on a guarded region, before taking the independent draws. -/
@[expose] def FactorDomain {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G') : Prop :=
  ∀ (C : Finset (StepLabel G G')) (B : Finset G') (V : Config G' n),
    supportUnion X.supp C ⊆ B → X.GoodOutput C V →
    (∀ l ∈ C, BoundedMeasurable (fun q => X.factor ⟨B, StepOn.patternOf C, V, q⟩ l)) ∧
    ∀ A : G' → Option Lattice, BoundedMeasurable (fun q =>
      X.marked ⟨B, StepOn.patternOf C, V, q⟩
        ((X.edges B).filter fun e => StepLabel.fineMark e true ∈ C) A)

namespace InputDisk

variable (D : InputDisk n G G') (h : D.IsRegular)
include h

open Classical in
private theorem integrand_holomorphic (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice) (q : Config G n) :
    DifferentiableOn ℂ (fun z => (D.step z).integrand B C V A q) D.U := by
  let X := D.step 0
  let s : StepState n G G' := ⟨B, StepOn.patternOf C, V, q⟩
  change DifferentiableOn ℂ (fun z => (X.marked s
    ((X.edges B).filter fun e => StepLabel.fineMark e true ∈ C) A : ℂ) *
      ∏ l ∈ C, (D.step z).factor s l) D.U
  exact DifferentiableOn.mul (differentiableOn_const _)
    (DifferentiableOn.fun_finsetProd fun l _ => D.factor_holomorphic h s l)

open Classical in
private theorem uniform_integrand (hu : 0 < D.data.u) (z₀ : ℂ) (hz₀ : z₀ ∈ D.U)
    (hdom : ∀ z ∈ D.U, FactorDomain (D.step z)) (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice)
    (hB : supportUnion (D.step 0).supp C ⊆ B) (hg : (D.step 0).GoodOutput C V) :
    ∃ c : ℝ, ∀ z ∈ D.U, ∀ q, ‖(D.step z).integrand B C V A q‖ ≤ c := by
  let X := D.step z₀
  let s : StepState n G G' := ⟨B, StepOn.patternOf C, V, X.parent V⟩
  have hd := hdom z₀ hz₀ C B V hB hg
  have hb (l : StepLabel G G') (hl : l ∈ C) := D.factor_bound h s hu z₀ l (hd.1 l hl).2
  choose N hN hbound using hb
  obtain ⟨c, hc⟩ := (hd.2 A).2
  refine ⟨max c 0 * ∏ l : C, N l l.2, fun z hz q => ?_⟩
  rw [StepOn.integrand, norm_mul, RCLike.norm_ofReal, ← Real.norm_eq_abs, Complex.norm_prod]
  refine mul_le_mul ((hc q).trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => hbound l l.2 z hz q

omit h in
open Classical in
private theorem integrand_measurable (hdom : ∀ z ∈ D.U, FactorDomain (D.step z))
    {z : ℂ} (hz : z ∈ D.U) (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice)
    (hB : supportUnion (D.step 0).supp C ⊆ B) (hg : (D.step 0).GoodOutput C V) :
    Measurable (fun q => (D.step z).integrand B C V A q) := by
  have hd := hdom z hz C B V hB hg
  exact ((hd.2 A).ofReal.mul (BoundedMeasurable.finsetProd C hd.1) :
    BoundedMeasurable (fun q => (D.step z).integrand B C V A q)).1

open Classical in
private theorem draw_holomorphic (hu : 0 < D.data.u)
    (z₀ : ℂ) (hz₀ : z₀ ∈ D.U) (hdom : ∀ z ∈ D.U, FactorDomain (D.step z))
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice)
    (hB : supportUnion (D.step 0).supp C ⊆ B) (hg : (D.step 0).GoodOutput C V) :
    let X := D.step 0
    let m := StepOn.patternOf C
    DifferentiableOn ℂ (fun z => ∫ η, ∫ Z, (D.step z).integrand B C V A
      (X.sample B m V η Z) ∂X.noise n B m ∂productUnif (X.fixed B m) n) D.U := by
  dsimp only
  let X := D.step 0
  let m := StepOn.patternOf C
  let μ := productUnif (X.fixed B m) n
  let ν := X.noise n B m
  let : IsFiniteMeasure μ := by unfold μ productUnif sphUnif; infer_instance
  let : IsProbabilityMeasure ν := ExpInvariant.probability_noise X B m
  let f (z : ℂ) (p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ)) :=
    (D.step z).integrand B C V A (X.sample B m V p.1 p.2)
  obtain ⟨c, hc⟩ := D.uniform_integrand h hu z₀ hz₀ hdom B C V A hB hg
  have hm (z : ℂ) (hz : z ∈ D.U) : Measurable (f z) :=
    (D.integrand_measurable hdom hz B C V A hB hg).comp (measurable_sample X B m V)
  have hb (z : ℂ) (hz : z ∈ D.U) (p : Config (X.fixed B m) n ×
      (X.free B m × Fin n → ℝ)) : ‖f z p‖ ≤ c := hc z hz _
  have hf := HolomorphicAnalysis.differentiableOn_integral (μ.prod ν) h.openSet
    (fun p => D.integrand_holomorphic h B C V A (X.sample B m V p.1 p.2)) hm hb
  apply hf.congr
  intro z hz
  exact (integral_prod (f z) ((integrable_const c).mono' (hm z hz).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb z hz)))).symm

/-- A selection weight, evaluated on its fixed guarded graph, is holomorphic. -/
theorem weight_holomorphic (hu : 0 < D.data.u)
    (z₀ : ℂ) (hz₀ : z₀ ∈ D.U) (hdom : ∀ z ∈ D.U, FactorDomain (D.step z))
    (C : Finset (StepLabel G G')) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).selections.weight C V) D.U := by
  classical
  let X := D.step 0
  let B := supportUnion X.supp C
  let m := StepOn.patternOf C
  change DifferentiableOn ℂ (fun z => (D.step z).weightIn B C V) D.U
  by_cases hg : X.GoodOutput C V
  · have he (z : ℂ) : (D.step z).weightIn B C V =
        ∑ σ : X.drawn B m → Option X.g.block,
          ∫ η, ∫ Z, (D.step z).integrand B C V (X.choice B m σ)
            (X.sample B m V η Z) ∂X.noise n B m ∂productUnif (X.fixed B m) n := by
      rw [StepOn.weightIn, ite_eq_left (show (D.step z).GoodOutput C V from hg)]
      rfl
    simp_rw [he]
    exact DifferentiableOn.fun_sum fun σ _ =>
      D.draw_holomorphic h hu z₀ hz₀ hdom B C V (X.choice B m σ) (Finset.Subset.refl _) hg
  · have he (z : ℂ) : (D.step z).weightIn B C V = 0 := by
      rw [StepOn.weightIn, ite_eq_right (show ¬ (D.step z).GoodOutput C V from hg)]
    simp_rw [he]
    exact differentiableOn_const _

end InputDisk
end SigmaModel.HolomorphicOutputAux
