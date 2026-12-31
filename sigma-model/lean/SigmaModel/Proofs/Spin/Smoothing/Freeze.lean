module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Frozen coordinates in SpinActionSmoothing

The patch variation at L3282 holds the exterior spins fixed. Rotation words in
the patch pull back from the same words in the full field.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def zeroOutside (S : Finset ι) : (S → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x => if h : x ∈ S then ContinuousLinearMap.proj ⟨x, h⟩ else 0

/-- Insert an ambient patch into a fixed exterior field. -/
@[expose] def fillAmbient (S : Finset ι) (q : ι → Amb n) (v : S → Amb n) : ι → Amb n :=
  fun x => if h : x ∈ S then v ⟨x, h⟩ else q x

/-- Insert spins into a fixed exterior field. -/
@[expose] def fillConfig (S : Finset ι) (q : Config ι n) (v : Config S n) : Config ι n :=
  fun x => if h : x ∈ S then v ⟨x, h⟩ else q x

omit [Fintype ι] in
private theorem fillAmbient_eq (S : Finset ι) (q : ι → Amb n) (v : S → Amb n) :
    fillAmbient S q v = zeroOutside S v + fillAmbient S q 0 := by
  funext x
  by_cases hx : x ∈ S <;> simp [fillAmbient, zeroOutside, hx]

theorem fillAmbient_contDiff (S : Finset ι) (q : ι → Amb n) :
    ContDiff ℝ (⊤ : ENat) (fillAmbient S q) := by
  rw [funext (fillAmbient_eq S q)]
  exact (zeroOutside S).contDiff.add contDiff_const

omit [Fintype ι] in
theorem fillConfig_ambient (S : Finset ι) (q : Config ι n) (v : Config S n) :
    ambientConfig (fillConfig S q v) = fillAmbient S (ambientConfig q) (ambientConfig v) := by
  funext x
  by_cases hx : x ∈ S <;> simp [ambientConfig, fillAmbient, fillConfig, hx]

omit [Fintype ι] in
theorem fillConfig_restrict (S : Finset ι) (q : Config ι n) :
    fillConfig S q (fun x : S => q x.1) = q := by
  funext x
  by_cases hx : x ∈ S <;> simp [fillConfig, hx]

private theorem rotWord_smooth {J : Type*} [Fintype J] [DecidableEq J]
    (w : List (J × (Amb n →L[ℝ] Amb n)))
    {F : (J → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ENat) F) :
    ContDiff ℝ (⊤ : ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons a w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator a.1 a.2).contDiff

private theorem siteGenerator_fill (S : Finset ι) (q : ι → Amb n) (v : S → Amb n)
    (x : S) (A : Amb n →L[ℝ] Amb n) :
    zeroOutside S (siteGenerator x A v) = siteGenerator x.1 A (fillAmbient S q v) := by
  funext z
  by_cases hz : z = x.1
  · subst z
    simp [zeroOutside, fillAmbient, siteGenerator, ContinuousLinearMap.single_apply, x.2]
  · by_cases hm : z ∈ S
    · have hz' : (⟨z, hm⟩ : S) ≠ x := fun h => hz (congrArg Subtype.val h)
      simp [zeroOutside, siteGenerator, ContinuousLinearMap.single_apply, hm, hz, hz']
    · simp [zeroOutside, siteGenerator, ContinuousLinearMap.single_apply, hm, hz]

theorem rotWord_fill (S : Finset ι) (q : ι → Amb n)
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (w : List (S × (Amb n →L[ℝ] Amb n))) (v : S → Amb n) :
    rotWord w (F ∘ fillAmbient S q) v =
      rotWord (w.map fun a => (a.1.1, a.2)) F (fillAmbient S q v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    let G := rotWord (w.map fun a => (a.1.1, a.2)) F
    have hd : DifferentiableAt ℝ G (fillAmbient S q v) :=
      ((rotWord_smooth _ hF).differentiable (by simp)).differentiableAt
    have hp : HasFDerivAt (fillAmbient S q) (zeroOutside S) v := by
      rw [funext (fillAmbient_eq S q)]
      exact (zeroOutside S).hasFDerivAt.add_const _
    change fderiv ℝ (rotWord w (F ∘ fillAmbient S q)) v (siteGenerator a.1 a.2 v) =
      fderiv ℝ G (fillAmbient S q v) (siteGenerator a.1.1 a.2 (fillAmbient S q v))
    have he : rotWord w (F ∘ fillAmbient S q) = G ∘ fillAmbient S q := funext ih
    rw [he, (hd.hasFDerivAt.comp v hp).fderiv, ContinuousLinearMap.comp_apply,
      siteGenerator_fill]

end SigmaModel.SpinSmoothing
