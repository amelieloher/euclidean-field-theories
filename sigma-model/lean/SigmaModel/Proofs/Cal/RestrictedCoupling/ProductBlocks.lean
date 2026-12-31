module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Functions of disjoint blocks of coordinates under a finite product of probabilities
For `CalRestrictedCoupling`, P2:L4780–4793. An integral of a function of some coordinates reads
only their laws, and functions of disjoint blocks of coordinates are independent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- An integral of a function of the coordinates in `p` reads only their laws. -/
theorem lintegral_pi_congr_marginals (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (p : ι → Prop) (hμν : ∀ i, p i → μ i = ν i)
    {f : (∀ i, α i) → ℝ≥0∞} (hf : Measurable f)
    (hdep : ∀ x y, (∀ i, p i → x i = y i) → f x = f y) :
    ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ x, f x ∂Measure.pi ν := by
  classical
  have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i => Classical.arbitrary _
  let e := MeasurableEquiv.piEquivPiSubtypeProd α p
  let g : (∀ i : {i // p i}, α i) → ℝ≥0∞ := fun u => f (e.symm (u, fun i => x₀ i))
  have hg : Measurable g := hf.comp (e.symm.measurable.comp measurable_prodMk_right)
  have hfg : ∀ x, f x = g (e x).1 := by
    intro x
    refine hdep _ _ fun i hi => ?_
    change x i = if h : p i then (e x).1 ⟨i, h⟩ else x₀ i
    rw [dite_eq_left hi]
    rfl
  have key : ∀ (m : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (m i)],
      ∫⁻ x, f x ∂Measure.pi m = ∫⁻ u, g u ∂Measure.pi (fun i : {i // p i} => m i) := by
    intro m _
    have hm := measurePreserving_piEquivPiSubtypeProd m p
    rw [lintegral_congr hfg]
    exact (measurePreserving_fst.comp hm).lintegral_comp hg
  rw [key μ, key ν]
  congr 2
  funext i
  exact hμν i i.2

/-- Functions of complementary blocks of coordinates are independent. -/
theorem lintegral_pi_mul_of_blocks (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) {f g : (∀ i, α i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ x y, (∀ i, p i → x i = y i) → f x = f y)
    (hgp : ∀ x y, (∀ i, ¬ p i → x i = y i) → g x = g y) :
    ∫⁻ x, f x * g x ∂Measure.pi μ = (∫⁻ x, f x ∂Measure.pi μ) * ∫⁻ x, g x ∂Measure.pi μ := by
  classical
  have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i => Classical.arbitrary _
  let e := MeasurableEquiv.piEquivPiSubtypeProd α p
  let f' : (∀ i : {i // p i}, α i) → ℝ≥0∞ := fun u => f (e.symm (u, fun i => x₀ i))
  let g' : (∀ i : {i // ¬ p i}, α i) → ℝ≥0∞ := fun v => g (e.symm (fun i => x₀ i, v))
  have hf' : Measurable f' := hf.comp (e.symm.measurable.comp measurable_prodMk_right)
  have hg' : Measurable g' := hg.comp (e.symm.measurable.comp measurable_prodMk_left)
  have hff : ∀ x, f x = f' (e x).1 := by
    intro x
    refine hfp _ _ fun i hi => ?_
    change x i = if h : p i then (e x).1 ⟨i, h⟩ else x₀ i
    rw [dite_eq_left hi]
    rfl
  have hgg : ∀ x, g x = g' (e x).2 := by
    intro x
    refine hgp _ _ fun i hi => ?_
    change x i = if h : p i then x₀ i else (e x).2 ⟨i, h⟩
    rw [dite_eq_right hi]
    rfl
  have hm := measurePreserving_piEquivPiSubtypeProd μ p
  have h1 : ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ u, f' u ∂Measure.pi (fun i : {i // p i} => μ i) := by
    rw [lintegral_congr hff]
    exact (measurePreserving_fst.comp hm).lintegral_comp hf'
  have h2 : ∫⁻ x, g x ∂Measure.pi μ =
      ∫⁻ v, g' v ∂Measure.pi (fun i : {i // ¬ p i} => μ i) := by
    rw [lintegral_congr hgg]
    exact (measurePreserving_snd.comp hm).lintegral_comp hg'
  rw [h1, h2, ← lintegral_prod_mul hf'.aemeasurable hg'.aemeasurable]
  calc ∫⁻ x, f x * g x ∂Measure.pi μ
      = ∫⁻ x, f' (e x).1 * g' (e x).2 ∂Measure.pi μ :=
        lintegral_congr fun x => by rw [← hff, ← hgg]
    _ = _ := hm.lintegral_comp
        ((hf'.comp measurable_fst).mul (hg'.comp measurable_snd))

/-- Functions of pairwise disjoint blocks of coordinates are independent. -/
theorem lintegral_pi_prod_of_disjoint (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {κ : Type*} (I : Finset κ) (T : κ → Finset ι) (f : κ → (∀ i, α i) → ℝ≥0∞)
    (hf : ∀ a, Measurable (f a)) (hdep : ∀ a x y, (∀ i ∈ T a, x i = y i) → f a x = f a y)
    (hT : ∀ a b, a ≠ b → Disjoint (T a) (T b)) :
    ∫⁻ x, ∏ a ∈ I, f a x ∂Measure.pi μ = ∏ a ∈ I, ∫⁻ x, f a x ∂Measure.pi μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [← ih]
    refine lintegral_pi_mul_of_blocks μ (fun i => i ∈ T a) (hf a)
      (Finset.measurable_prod _ fun b _ => hf b) (hdep a) fun x y h => ?_
    refine Finset.prod_congr rfl fun b hb => hdep b x y fun i hi => h i ?_
    have hab : a ≠ b := fun hab => ha (hab ▸ hb)
    exact Finset.disjoint_right.mp (hT a b hab) hi

end SigmaModel.CalRestrictedCoupling
