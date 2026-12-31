module

public import SigmaModel.Statements.Bg.Gauss2.GaussInverse

/-!
# GaussianNeumannMeasurable

Joint measurability for the identities used at L3317, L3597 and L5223.

-/

public section

open MeasureTheory

namespace SigmaModel.Bg.GaussianInverse

/-- Joint measurability of the angle integral in its parameter and input. -/
theorem measurable_field {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) {m : Ω → ι → ℝ} {g : Ω → (ι → ℝ) → ℝ}
    (hm : Measurable m) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : Ω × (ι → ℝ) => gaussianG0 P (m p.1) (g p.1) p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  have : SFinite (gaussianCoords (0 : ι → ℝ) P) := by
    unfold gaussianCoords
    infer_instance
  let arg (p : ((Ω × (ι → ℝ)) × ℝ) × (ι → ℝ)) :=
    (p.1.1.1, gaussianAngle (m p.1.1.1) p.1.1.2 p.2 p.1.2)
  have ha : Measurable arg := by
    refine Measurable.prodMk (by fun_prop) (measurable_pi_iff.2 fun j => ?_)
    unfold gaussianAngle
    fun_prop
  have h : Measurable (fun p : ((Ω × (ι → ℝ)) × ℝ) × (ι → ℝ) =>
      p.2 i * g p.1.1.1 (gaussianAngle (m p.1.1.1) p.1.1.2 p.2 p.1.2)) :=
    ((measurable_pi_apply i).comp measurable_snd).mul (hg.comp ha)
  have hi := h.stronglyMeasurable.integral_prod_right' (ν := gaussianCoords (0 : ι → ℝ) P)
  exact (hi.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (Real.pi / 2)))).measurable

end SigmaModel.Bg.GaussianInverse

namespace SigmaModel.Bg

theorem GaussianNeumannMeasurable.proof : GaussianNeumannMeasurable.Stmt := by
  intro Ω ι _ _ _ P m f dW hm hf hdW G T
  have it : ∀ h : ℕ, Measurable (fun p : Ω × (ι → ℝ) => (T p.1)^[h] (f p.1) p.2) := by
    intro h
    induction h with
    | zero => exact hf
    | succ h ih =>
      have hg := GaussianInverse.measurable_field P (g := fun η => (T η)^[h] (f η)) hm ih
      simp only [Function.iterate_succ_apply']
      refine Measurable.neg (Finset.measurable_sum _ fun i _ => ?_)
      exact ((measurable_pi_apply i).comp hdW).mul ((measurable_pi_apply i).comp hg)
  exact fun h => ⟨it h,
    GaussianInverse.measurable_field P (g := fun η => (T η)^[h] (f η)) hm (it h)⟩

end SigmaModel.Bg
