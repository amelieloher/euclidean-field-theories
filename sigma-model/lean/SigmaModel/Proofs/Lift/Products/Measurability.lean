module

public import SigmaModel.Statements.Lift.Copy
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Measurability of finite lift products

For the moment estimates LiftCopyNorms and LiftCopyGradient, L4143–L4148.
-/

public section

namespace SigmaModel

open MeasureTheory
open scoped Matrix

/-- Finite lift products have measurable entries if each step does. -/
theorem TorusChain.liftProduct_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (X : TorusChain)
    (V : Ω → ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j + 1)) n) ℝ)
    (hV : ∀ j x y, Measurable fun ω => V ω j x y)
    (i m : ℕ) (x : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp (i + m)) n) :
    Measurable fun ω => X.liftProduct (V ω) i m x y := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [TorusChain.liftProduct, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun z _ => (ih z).mul (hV (i + m) z y)

/-- Copying the first step preserves entrywise measurability. -/
theorem TorusChain.liftTailCopy_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (V : Ω → ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j + 1)) n) ℝ)
    (hV : ∀ j x y, Measurable fun ω => V ω j x y)
    (i m : ℕ) (x : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp (i + (m+1))) n) :
    Measurable fun ω => X.liftTailCopy g (V ω) i m x y := by
  unfold TorusChain.liftTailCopy
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun z _ =>
    measurable_const.mul (X.liftProduct_measurable V hV (i+1) m z _)

/-- The coefficients of the ordered tensor power are finite products. -/
theorem liftDegreeKernel_measurable {Ω A B : Type*} [MeasurableSpace Ω]
    (h : ℕ) (K : Ω → A → B → ℝ)
    (hK : ∀ x y, Measurable fun ω => K ω x y) (x : Fin h → A) (y : Fin h → B) :
    Measurable fun ω => liftDegreeKernel h (K ω) x y := by
  exact Finset.measurable_fun_prod _ fun j _ => hK (x j) (y j)

/-- An entrywise measurable random finite kernel preserves a.e. strong measurability. -/
theorem liftKernelAct_aestronglyMeasurable {Ω A B E : Type*}
    [MeasurableSpace Ω] [Fintype B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (K : Ω → A → B → ℝ) (f : B → Ω → E)
    (hK : ∀ x y, Measurable fun ω => K ω x y) (hf : ∀ y, AEStronglyMeasurable (f y) μ)
    (x : A) : AEStronglyMeasurable (fun ω => liftKernelAct (K ω) f x ω) μ := by
  exact Finset.univ.aestronglyMeasurable_fun_sum fun y _ =>
    (hK x y).aestronglyMeasurable.smul (hf y)

/-- Grouping finitely many rotation-plane coordinates preserves a.e. strong measurability. -/
theorem liftAtSite_aestronglyMeasurable {Ω G : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} (f : Ω → LiftLabel G n → ℝ)
    (hf : ∀ y, AEStronglyMeasurable (fun ω => f ω y) μ) (x : G) :
    AEStronglyMeasurable (fun ω => liftAtSite (f ω) x) μ := by
  apply (PiLp.continuous_toLp 2 (fun _ : Bg.RotPlane n => ℝ)).comp_aestronglyMeasurable
  exact (aemeasurable_pi_iff.mpr fun τ => (hf (x, τ)).aemeasurable).aestronglyMeasurable

end SigmaModel
