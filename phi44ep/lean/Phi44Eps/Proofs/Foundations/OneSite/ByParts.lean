module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integration by parts at one site

Paper `paper/phi44eps.tex`, lines 1115, 1902, 2414. The target is `siteIntegrationByParts`. For `0 < g < ∞` the product of the single-spin measures has the density
`exp(-(g/4)∑φ⁴)` with respect to the Lebesgue measure (`ferroRef_eq_withDensity`), so the claim is integration by parts for the Lebesgue measure on `X → ℝ` in the direction of
one coordinate, which is in Mathlib.

Also public, for later files, in the namespace `Phi44Eps.Proofs.OneSite`: `expBounded_apply`, `expBounded_add`, `expBounded_sum`, `expBounded_pow`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

/-! ### Functions of exponential growth -/

namespace OneSite

theorem expBounded_add {F G : (X → ℝ) → ℝ} (hF : ExpBounded F) (hG : ExpBounded G) : ExpBounded fun φ => F φ + G φ := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  refine ⟨C + D, fun φ => (abs_add_le _ _).trans ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have h1 : Real.exp (C * ∑ x, |φ x|) ≤ Real.exp ((C + D) * ∑ x, |φ x|) := by gcongr; linarith
  have h2 : Real.exp (D * ∑ x, |φ x|) ≤ Real.exp ((C + D) * ∑ x, |φ x|) := by gcongr; linarith
  rw [add_mul]
  exact add_le_add ((hC φ).trans (by gcongr)) ((hD φ).trans (by gcongr))

theorem expBounded_sum {ι : Type*} (s : Finset ι) {F : ι → (X → ℝ) → ℝ} (hF : ∀ i, ExpBounded (F i)) :
    ExpBounded fun φ => ∑ i ∈ s, F i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expBounded_const (X := X) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using expBounded_add (hF a) ih

theorem expBounded_apply (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  rw [one_mul, one_mul]
  linarith [Real.add_one_le_exp (∑ y, |φ y|)]

theorem expBounded_pow {F : (X → ℝ) → ℝ} (hF : ExpBounded F) (n : ℕ) : ExpBounded fun φ => F φ ^ n := by
  induction n with
  | zero => simpa using expBounded_const (X := X) 1
  | succ n ih => simpa only [pow_succ] using expBounded_mul ih hF

end OneSite

open OneSite

/-! ### The density with respect to the Lebesgue measure -/

/-- The sites are independent under a product of densities. Port of `pi_withDensity_ofReal` of the formalization of the four-dimensional model. -/
private theorem pi_withDensity_ofReal (μ : Measure ℝ) [SigmaFinite μ] {w : ℝ → ℝ} (hw : Integrable w μ) (h0 : ∀ x, 0 ≤ w x)
    (hσ : SigmaFinite (μ.withDensity fun u => ENNReal.ofReal (w u))) :
    Measure.pi (fun _ : X => μ.withDensity fun u => ENNReal.ofReal (w u)) =
      (Measure.pi fun _ : X => μ).withDensity fun φ => ENNReal.ofReal (∏ x, w (φ x)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hr : ∀ x, Integrable w (μ.restrict (s x)) := fun x => hw.restrict
  have hp : Integrable (fun φ : X → ℝ => ∏ x, w (φ x)) (Measure.pi fun x => μ.restrict (s x)) := Integrable.fintype_prod hr
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun φ => Finset.prod_nonneg fun x _ => h0 (φ x)),
    integral_fintype_prod_eq_prod (fun _ => w), ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg h0]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [withDensity_apply _ (hs x)]
  exact ofReal_integral_eq_lintegral_ofReal (hr x) (ae_of_all _ h0)

/-- The weight of one spin is integrable, for `0 < g < ∞`. -/
private theorem integrable_quartic {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) :
    Integrable fun x : ℝ => Real.exp (-(g.toReal / 4 * x ^ 4)) := by
  have h := integrable_exp_singleSpin hg 0 0
  rw [singleSpin, ite_eq_right ht.ne, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- For `0 < g < ∞` the product of the single-spin measures has the density `exp(-(g/4)∑φ⁴)`. -/
private theorem ferroRef_eq_withDensity {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) :
    ferroRef g b X = (volume : Measure (X → ℝ)).withDensity fun φ => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * ∑ x, φ x ^ 4))) := by
  have hs : singleSpin g b = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * x ^ 4))) := by
    rw [singleSpin, ite_eq_right ht.ne]
  have hσ := singleSpin_sigmaFinite g b
  rw [hs] at hσ
  unfold ferroRef
  rw [hs, pi_withDensity_ofReal volume (integrable_quartic hg ht) (fun _ => (Real.exp_pos _).le) hσ, volume_pi]
  simp only [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The density of `ferroMeasure` with respect to the Lebesgue measure. -/
private noncomputable def lebWeight (g : ℝ≥0∞) (J : Matrix X X ℝ) (h φ : X → ℝ) : ℝ :=
  Real.exp (ferroExponent J h φ - g.toReal / 4 * ∑ x, φ x ^ 4)

private theorem integrable_mul_lebWeight {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ}
    (hF : Continuous F) (hb : ExpBounded F) : Integrable fun φ => F φ * lebWeight g J h φ := by
  have hi := integrable_mul_exp_ferroExponent hg 0 J h hF hb
  rw [ferroRef_eq_withDensity hg ht, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at hi
  refine hi.congr (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, lebWeight, sub_eq_add_neg, Real.exp_add]
  ring

private theorem integral_ferroRef_eq {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X = ∫ φ, F φ * lebWeight g J h φ := by
  rw [ferroRef_eq_withDensity hg ht, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, lebWeight, sub_eq_add_neg, Real.exp_add]
  ring

/-! ### The derivative of the weight -/

section Deriv

variable [DecidableEq X]

omit [Fintype X] in
private theorem hasDerivAt_coord (φ : X → ℝ) (x y : X) :
    HasDerivAt (fun t : ℝ => (φ + t • (Pi.single x (1 : ℝ) : X → ℝ)) y) ((Pi.single x (1 : ℝ) : X → ℝ) y) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single x (1 : ℝ) : X → ℝ) y)).const_add (φ y)

private theorem hasLineDerivAt_ferroExponent {J : Matrix X X ℝ} (hJ : J.IsSymm) (h φ : X → ℝ) (x : X) :
    HasLineDerivAt ℝ (ferroExponent J h) (∑ y, J x y * φ y + h x) φ (Pi.single x 1) := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    ((hasDerivAt_coord φ x a).const_mul (J a b)).mul (hasDerivAt_coord φ x b)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hasDerivAt_coord φ x a).const_mul (h a)
  refine ((h1.div_const 2).add h2).congr_deriv ?_
  have h3 : ∑ a, J a x * φ a = ∑ a, J x a * φ a := Finset.sum_congr rfl fun a _ => by rw [hJ.apply]
  simp [Pi.single_apply, Finset.sum_add_distrib, h3]

private theorem hasLineDerivAt_lebWeight (g : ℝ≥0∞) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h φ : X → ℝ) (x : X) :
    HasLineDerivAt ℝ (lebWeight g J h) (lebWeight g J h φ * (∑ y, J x y * φ y + h x - g.toReal * φ x ^ 3)) φ (Pi.single x 1) := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hasDerivAt_coord φ x a).pow 4
  have h0 : HasDerivAt (fun t : ℝ => ferroExponent J h (φ + t • Pi.single x 1)) (∑ y, J x y * φ y + h x) 0 :=
    hasLineDerivAt_ferroExponent hJ h φ x
  have h2 := (h0.sub (h1.const_mul (g.toReal / 4))).exp
  refine h2.congr_deriv ?_
  simp [Pi.single_apply, lebWeight]
  ring

omit [Fintype X] in
private theorem hasLineDerivAt_of_update {F : (X → ℝ) → ℝ} {F' : ℝ} {φ : X → ℝ} {x : X}
    (hF : HasDerivAt (fun s => F (Function.update φ x s)) F' (φ x)) : HasLineDerivAt ℝ F F' φ (Pi.single x 1) := by
  have h1 : HasDerivAt (fun t : ℝ => φ x + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (φ x)
  have h2 := HasDerivAt.comp (0 : ℝ) (by simpa using hF) h1
  rw [mul_one] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  refine congrArg F (funext fun y => ?_)
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

end Deriv

/-- Integration by parts at one site (F12; line 1115). -/
theorem siteIntegrationByParts : Phi44Eps.SiteIntegrationByParts.Stmt := by
  intro X _ _ g b J h hg ht hJ x F F' hF hF' hb hb' hd
  have hcG : Continuous fun φ : X → ℝ => F φ * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x) := by fun_prop
  have hbG : ExpBounded fun φ : X → ℝ => F φ * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x) := by
    refine expBounded_mul hb ?_
    have h1 := expBounded_mul (expBounded_const (X := X) g.toReal) (expBounded_pow (expBounded_apply x) 3)
    have h2 := expBounded_sum Finset.univ fun y => expBounded_mul (expBounded_const (X := X) (-J x y)) (expBounded_apply y)
    have h3 := expBounded_add (expBounded_add h1 h2) (expBounded_const (-h x))
    simpa only [neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using h3
  refine ⟨integrable_ferroLaw hg b J h hF' hb', integrable_ferroLaw hg b J h hcG hbG, ?_⟩
  rw [integral_ferroLaw hg, integral_ferroLaw hg, integral_ferroRef_eq hg ht, integral_ferroRef_eq hg ht]
  congr 1
  have e : ∀ φ : X → ℝ, F φ * (lebWeight g J h φ * (∑ y, J x y * φ y + h x - g.toReal * φ x ^ 3)) =
      -(F φ * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x) * lebWeight g J h φ) := fun φ => by ring
  have hG := integrable_mul_lebWeight hg ht J h hcG hbG
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (X → ℝ)))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := F) (f' := F') (g := lebWeight g J h)
    (g' := fun φ => lebWeight g J h φ * (∑ y, J x y * φ y + h x - g.toReal * φ x ^ 3)) (v := Pi.single x 1)
    (integrable_mul_lebWeight hg ht J h hF' hb') (by simp only [ContinuousLinearMap.mul_apply', e]; exact hG.neg)
    (integrable_mul_lebWeight hg ht J h hF hb) (fun φ _ => hasLineDerivAt_of_update (hd φ)) fun φ _ => hasLineDerivAt_lebWeight g hJ h φ x
  simp only [ContinuousLinearMap.mul_apply', e, integral_neg, neg_inj] at key
  exact key.symm

end Phi44Eps.Proofs
