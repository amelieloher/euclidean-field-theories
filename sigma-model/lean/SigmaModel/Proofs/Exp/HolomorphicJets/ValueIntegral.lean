module

public import SigmaModel.Proofs.Exp.HolomorphicJets.ValueFactors
public import SigmaModel.Proofs.Exp.HolomorphicJets.ValueDomain
public import SigmaModel.Proofs.Exp.HolomorphicJets.Integral

/-! Holomorphy under the fixed Gaussian and sphere area laws (L6974–L6977). -/

public section

namespace SigmaModel.HolomorphicJets.DiskParams

open Bg.Polymer IntegrandBounded MeasureTheory

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (D : DiskParams n G G') {U : Set ℂ} {r : ℕ} {K δ κ : ℝ}
  (h : D.Admitted U r K δ κ)
  (hdom : ∀ z ∈ U, SampleDomain (D.step z))

include h in

private theorem integrand_holo (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice) (q : Config G n) :
    DifferentiableOn ℂ (fun z => (D.step z).integrand B C V A q) U := by
  classical
  let X := D.step 0
  let s : StepState n G G' := ⟨B,StepOn.patternOf C,V,q⟩
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  change DifferentiableOn ℂ (fun z => (X.marked s act A : ℂ) *
    ∏ l ∈ C, (D.step z).factor s l) U
  exact (differentiableOn_const _).mul
    (DifferentiableOn.fun_finsetProd fun l _ => D.factor_holo h s l)

include hdom in
private theorem integrand_measurable {z : ℂ} (hz : z ∈ U)
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (hB : supportUnion (D.step z).supp C ⊆ B)
    (hg : (D.step z).GoodOutput C V) :
    Measurable ((D.step z).integrand B C V A) := by
  classical
  let X := D.step z
  let m := StepOn.patternOf C
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  have hm := ((hdom z hz).marked B m V act A).ofReal (𝕜 := ℂ)
  have hf := BoundedMeasurable.finsetProd C ((hdom z hz).optional C B V hB hg)
  exact (hm.mul hf).1

include h hdom

private theorem integrand_bound {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (hB : supportUnion (D.step z₀).supp C ⊆ B)
    (hg : (D.step z₀).GoodOutput C V) :
    ∃ B₀ : ℝ, ∀ z ∈ U, ∀ q, ‖(D.step z).integrand B C V A q‖ ≤ B₀ := by
  classical
  let X := D.step z₀
  let m := StepOn.patternOf C
  let s (q : Config G n) : StepState n G G' := ⟨B,m,V,q⟩
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  obtain ⟨c,hc⟩ := ((hdom z₀ hz₀).marked B m V act A).2
  have hbound (l : StepLabel G G') (hl : l ∈ C) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ U, ∀ q, ‖(D.step z).factor (s q) l‖ ≤ c := by
    exact D.factor_bound h (hdom z₀ hz₀).positive z₀ (s (X.parent V)) l
      ((hdom z₀ hz₀).optional C B V hB hg l hl).2
  choose b hb hbd using hbound
  refine ⟨max c 0 * ∏ l ∈ C.attach, b l.1 l.2, fun z hz q => ?_⟩
  change ‖(X.marked (s q) act A : ℂ) * ∏ l ∈ C, (D.step z).factor (s q) l‖ ≤ _
  rw [norm_mul, Complex.norm_real, ← Finset.prod_attach C]
  refine mul_le_mul ((hc q).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro l _
  exact hbd l.1 l.2 z hz q

private theorem sampled_integral (hn : 0 < n) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (hB : supportUnion (D.step 0).supp C ⊆ B)
    (hg : (D.step 0).GoodOutput C V) :
    let X := D.step 0
    let m := StepOn.patternOf C
    DifferentiableOn ℂ (fun z =>
      ∫ η, ∫ Z, (D.step z).integrand B C V A (X.sample B m V η Z)
        ∂X.noise n B m ∂productUnif (X.fixed B m) n) U := by
  classical
  dsimp only
  let X := D.step 0
  let m := StepOn.patternOf C
  let μ := productUnif (X.fixed B m) n
  let ν := X.noise n B m
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let : IsProbabilityMeasure ν := by
    unfold ν StepOn.noise Bg.gaussianCoords
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let f (z : ℂ) (p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ)) :=
    (D.step z).integrand B C V A (X.sample B m V p.1 p.2)
  obtain ⟨c,hc⟩ := D.integrand_bound h hdom hz₀ B C V A hB hg
  have hm (z : ℂ) (hz : z ∈ U) : Measurable (f z) :=
    (D.integrand_measurable hdom hz B C V A hB hg).comp (measurable_sample X B m V)
  have hf := holomorphic_integral (μ := μ.prod ν) h.openSet
    (fun p => D.integrand_holo h B C V A (X.sample B m V p.1 p.2))
    hm (fun z hz p => hc z hz _)
  apply hf.congr
  intro z hz
  exact (integral_prod (f z) (Integrable.of_bound (hm z hz).aestronglyMeasurable c
    (ae_of_all _ fun p => hc z hz _))).symm

theorem weight_holo (hn : 0 < n) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (C : Finset (StepLabel G G')) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).selections.weight C V) U := by
  classical
  let X := D.step 0
  let B := supportUnion X.supp C
  let m := StepOn.patternOf C
  change DifferentiableOn ℂ (fun z => (D.step z).weightIn B C V) U
  by_cases hg : X.GoodOutput C V
  · have he (z : ℂ) : (D.step z).weightIn B C V =
        ∑ σ : X.drawn B m → Option X.g.block,
          ∫ η, ∫ Z, (D.step z).integrand B C V (X.choice B m σ)
            (X.sample B m V η Z) ∂X.noise n B m ∂productUnif (X.fixed B m) n := by
      rw [StepOn.weightIn, ite_eq_left (show (D.step z).GoodOutput C V from hg)]
      rfl
    simp_rw [he]
    exact DifferentiableOn.fun_sum fun σ _ => D.sampled_integral h hdom hn hz₀ B C V
      (X.choice B m σ) (Finset.Subset.refl _) hg
  · have he (z : ℂ) : (D.step z).weightIn B C V = 0 := by
      rw [StepOn.weightIn, ite_eq_right (show ¬ (D.step z).GoodOutput C V from hg)]
    simp_rw [he]
    exact differentiableOn_const _

end SigmaModel.HolomorphicJets.DiskParams
