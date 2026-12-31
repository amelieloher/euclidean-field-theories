module

public import SigmaModel.Statements.Prob.Sampling
public import Mathlib.Probability.Independence.Integration

/-!
# Independent posterior laws

ProbIndependentPosterior, P2:L4604. Regroup the pairs by coordinate and
identify the resulting law on measurable product sets.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbIndependentPosterior.proof : ProbIndependentPosterior.Stmt := by
  classical
  intro A I _ _ Y U _ _ K _ R _ P _ Q _ hP hQ a
  let g : (∀ i, Y i) × (∀ i, U i) → (∀ i, Y i × U i) :=
    fun p i => (p.1 i, p.2 i)
  let f : (∀ i, Y i × U i) → (∀ i, Y i) × (∀ i, U i) :=
    fun v => (fun i => (v i).1, fun i => (v i).2)
  have hg : Measurable g := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hf : Measurable f :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have he : ((Kernel.compProd P Q) a).map g =
      Measure.pi (fun i => (Kernel.compProd (K i) (R i)) a) := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
    rw [Kernel.compProd_apply (hg (MeasurableSet.univ_pi hs)), hP]
    let b : ∀ i, Y i → ℝ≥0∞ := fun i y => R i (a,y) (Prod.mk y ⁻¹' s i)
    have hb (i : I) : Measurable (b i) :=
      Kernel.measurable_kernel_prodMk_left' (hs i) a
    calc
      _ = ∫⁻ y, ∏ i, b i (y i) ∂Measure.pi (fun i => K i a) := by
        apply lintegral_congr
        intro y
        rw [hQ]
        have hset : Prod.mk y ⁻¹' (g ⁻¹' Set.univ.pi s) =
            Set.univ.pi (fun i => Prod.mk (y i) ⁻¹' s i) := by
          ext u
          simp [g]
        rw [hset, Measure.pi_pi]
      _ = ∏ i, ∫⁻ y, b i (y i) ∂Measure.pi (fun j => K j a) :=
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
          (fun i (y : ∀ j, Y j) => b i (y i))
          (iIndepFun_pi (μ := fun i => K i a) (fun i => (hb i).aemeasurable))
          (fun i => (hb i).comp (measurable_pi_apply i))
      _ = ∏ i, (Kernel.compProd (K i) (R i)) a (s i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← lintegral_map (hb i) (measurable_pi_apply i), Measure.pi_map_eval,
          Kernel.compProd_apply (hs i)]
        simp [b]
  have hid : f ∘ g = id := by
    funext p
    cases p
    rfl
  have hm := congrArg (fun μ => Measure.map f μ) he
  rw [Measure.map_map hf hg, hid, Measure.map_id] at hm
  exact hm

end SigmaModel
