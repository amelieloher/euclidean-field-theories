module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! Rotation integration by parts for `LocFreeMoment` (L3078–L3083). -/

public section

namespace SigmaModel.LocFreeMoment

open Bg MeasureTheory

noncomputable section

/-- A smooth extension of the reciprocal on the positive chart used for the score. -/
def chartReciprocal (t : ℝ) : ℝ :=
  (t + (t ^ 2 + 2) * Real.smoothTransition (3 - 4 * t))⁻¹

theorem chartReciprocal_smooth : ContDiff ℝ 1 chartReciprocal := by
  unfold chartReciprocal
  apply ContDiff.inv
  · have h : ContDiff ℝ 1 (fun t : ℝ => 3 - 4 * t) := by fun_prop
    exact contDiff_id.add ((contDiff_id.pow 2 |>.add contDiff_const).mul
      (Real.smoothTransition.contDiff.comp h))
  · intro t
    apply ne_of_gt
    by_cases ht : t ≤ 1 / 2
    · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
      nlinarith [sq_nonneg (t + 1 / 2)]
    · exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))

theorem chartReciprocal_eventually {t : ℝ} (ht : 3 / 4 < t) :
    chartReciprocal =ᶠ[nhds t] fun s => s⁻¹ := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have h : 3 - 4 * s ≤ 0 := by linarith [show 3 / 4 < s from hs]
  simp [chartReciprocal, Real.smoothTransition.zero_of_nonpos h]

theorem chartReciprocal_deriv {t : ℝ} (ht : 3 / 4 < t) :
    HasDerivAt chartReciprocal (-(t ^ 2)⁻¹) t := by
  have h := (hasDerivAt_id t).inv (by linarith : t ≠ 0)
  simpa [div_eq_mul_inv] using h.congr_of_eventuallyEq (chartReciprocal_eventually ht)

open Classical in
/-- Rotate one spin through the exponential of a skew endomorphism. -/
def rotateSite {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (t : ℝ) (q : Config G n) : Config G n :=
  siteRot (fun k => if k = j then rotationExpIso A hA t
    else LinearIsometryEquiv.refl ℝ (Amb n)) q

theorem rotateSite_apply {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (t : ℝ) (q : Config G n) :
    (rotateSite j A hA t q j : Amb n) = NormedSpace.exp (t • A) (q j : Amb n) := by
  simp [rotateSite, siteRot, rotSpin, rotationExpIso_apply]

theorem rotateSite_of_ne {G : Type*} {n : ℕ} {j k : G} (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (t : ℝ) (q : Config G n) (hk : k ≠ j) :
    rotateSite j A hA t q k = q k := by
  apply Subtype.ext
  simp [rotateSite, siteRot, rotSpin, hk]

theorem rotateSite_zero {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (q : Config G n) : rotateSite j A hA 0 q = q := by
  funext k
  by_cases hk : k = j
  · subst k
    apply Subtype.ext
    rw [rotateSite_apply, rotationExp_zero]
    rfl
  · exact rotateSite_of_ne A hA 0 q hk

theorem rotateSite_add {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (s t : ℝ) (q : Config G n) :
    rotateSite j A hA (s + t) q = rotateSite j A hA s (rotateSite j A hA t q) := by
  funext k
  by_cases hk : k = j
  · subst k
    apply Subtype.ext
    simp only [rotateSite_apply, rotationExp_add]
    rfl
  · simp only [rotateSite_of_ne A hA _ _ hk]

theorem rotateSite_eq_word {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (t : Fin 1 → ℝ) (q : Config G n) :
    locSpinFlow [(j, A)] t q = rotateSite j A hA (t 0) q := by
  classical
  funext k
  by_cases hk : k = j
  · subst k
    apply Subtype.ext
    have hj : ‖NormedSpace.exp (t 0 • A) (q j : Amb n)‖ = 1 := by
      rw [rotationExp_norm A hA]
      exact mem_sphere_zero_iff_norm.mp (q j).property
    simp [locSpinFlow, rotFlow, ambientConfig, hj, rotateSite_apply]
  · simp [locSpinFlow, rotFlow, ambientConfig, Function.update_of_ne hk,
      rotateSite_of_ne A hA _ _ hk]

theorem locWordDeriv_eq_of_hasDeriv {G : Type*} {n : ℕ} (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (F : Config G n → ℝ) (q : Config G n) (a : ℝ)
    (hd : HasDerivAt (fun t => F (rotateSite j A hA t q)) a 0) :
    locWordDeriv [(j, A)] F q = a := by
  classical
  have he : (fun t : Fin 1 → ℝ => F (locSpinFlow [(j, A)] t q)) =
      (fun t => F (rotateSite j A hA t q)) ∘ (ContinuousLinearMap.proj (R := ℝ) 0) :=
    funext fun t => congrArg F (rotateSite_eq_word j A hA t q)
  have h := hd.hasFDerivAt.comp (0 : Fin 1 → ℝ)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  unfold locWordDeriv
  change iteratedFDeriv ℝ 1 _ _ _ = _
  rw [iteratedFDeriv_one_apply]
  change fderiv ℝ (fun t : Fin 1 → ℝ => F (locSpinFlow [(j, A)] t q))
    0 (Pi.single 0 1) = a
  rw [he, h.fderiv]
  simp

theorem hasDerivAt_rotateSite_translate {G : Type*} {n : ℕ} (j : G)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (F : Config G n → ℝ)
    (D : Config G n → ℝ)
    (hd : ∀ q, HasDerivAt (fun t => F (rotateSite j A hA t q)) (D q) 0)
    (q : Config G n) (t : ℝ) :
    HasDerivAt (fun s => F (rotateSite j A hA s q)) (D (rotateSite j A hA t q)) t := by
  have he : t - t = (0 : ℝ) := sub_self _
  have h₀ := hd (rotateSite j A hA t q)
  rw [← he] at h₀
  have h := h₀.comp (h := fun s : ℝ => s - t) t ((hasDerivAt_id t).sub_const t)
  rw [mul_one] at h
  convert h using 1
  funext s
  simp only [Function.comp_apply, ← rotateSite_add, sub_add_cancel]

theorem integral_rotateSiteDerivative {G : Type*} [Fintype G] {n : ℕ} (j : G)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (F D : Config G n → ℝ)
    (hF : Integrable F (productUnif G n)) (hD : Measurable D)
    (hd : ∀ q, HasDerivAt (fun t => F (rotateSite j A hA t q)) (D q) 0)
    {B : ℝ} (hB : ∀ q, ‖D q‖ ≤ B) :
    (∫ q, D q ∂productUnif G n) = 0 := by
  have hp (t : ℝ) : MeasurePreserving (rotateSite j A hA t)
      (productUnif G n) (productUnif G n) := ProductRotation.proof n _
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  have hf (t : ℝ) : Integrable (F ∘ rotateSite j A hA t) (productUnif G n) :=
    (hp t).integrable_comp_of_integrable hF
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := productUnif G n) (s := Set.univ)
    (F := fun t q => F (rotateSite j A hA t q))
    (F' := fun t q => D (rotateSite j A hA t q))
    (bound := fun _ => B) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (hf 0)
    ((hD.comp (hp 0).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ => hB _)
    (integrable_const B) (Filter.Eventually.of_forall fun q t _ =>
      hasDerivAt_rotateSite_translate j A hA F D hd q t)).2
  have he : (fun t => ∫ q, F (rotateSite j A hA t q) ∂productUnif G n) =
      fun _ : ℝ => ∫ q, F q ∂productUnif G n := by
    funext t
    have hf' := hF.aestronglyMeasurable
    rw [← (hp t).map_eq] at hf'
    simpa only [(hp t).map_eq] using (integral_map (hp t).measurable.aemeasurable hf').symm
  rw [he] at H
  simpa only [rotateSite_zero] using H.unique (hasDerivAt_const _ _)

end

end SigmaModel.LocFreeMoment
