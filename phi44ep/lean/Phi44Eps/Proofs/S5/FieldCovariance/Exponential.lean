module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential moments in an arbitrary field

Paper `paper/phi44eps.tex`, lines 920 and 929, Lemma 5.5(iv). Let `Z(t)` be the partition function in the field `h + tf`. The derivative of `log Z` is
`M(t) = ⟨f, m(h+tf)⟩`, and the derivative of `M` is `⟨f, G(h+tf)f⟩`, at most `Q = ⟨|f|, G(0)|f|⟩` by Lemma 5.5(ii). So `M(t) ≤ M(0) + Qt` and
`log Z(1) - log Z(0) ≤ M(0) + Q/2`. The left side of (iv) is `Z(1)/Z(0) · exp(-M(0))`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- A function on `[0,1]` whose derivative is at most that of another one, with the same value at `0`. -/
private theorem le_of_hasDerivAt_le {u u' B B' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hB : ∀ t, HasDerivAt B (B' t) t) (h0 : u 0 = B 0)
    (hle : ∀ t, 0 ≤ t → u' t ≤ B' t) {t : ℝ} (ht : 0 ≤ t) : u t ≤ B t :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (fun r _ => (hu r).continuousAt.continuousWithinAt)
    (fun r _ => (hu r).hasDerivWithinAt) h0.le (fun r _ => (hB r).continuousAt.continuousWithinAt) (fun r _ => (hB r).hasDerivWithinAt)
    (fun r hr => hle r hr.1) ⟨ht, le_rfl⟩

variable {X : Type} [Fintype X]

private noncomputable def partitionFn (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ℝ := ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X

private theorem ferroExponent_add_field (J : Matrix X X ℝ) (h f φ : X → ℝ) :
    ferroExponent J (h + f) φ = (∑ x, f x * φ x) + ferroExponent J h φ := by
  simp only [ferroExponent, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- The derivative of `t ↦ log Z(h + tf)` is `⟨f, m(h+tf)⟩`. -/
private theorem hasDerivAt_log_partitionFn {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h f : X → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (partitionFn g b J (h + t • f))) (∑ x, f x * fieldMean (ferroLaw g b J (h + t • f)) x) t := by
  have key := hasDerivAt_integral_mul_exp hg b (J := fun _ => J) (h := fun t => h + t • f) (J' := 0) (h' := f) (s₀ := t)
    (fun x y => hasDerivAt_const _ _) (fun x => by simpa using ((hasDerivAt_id t).mul_const (f x)).const_add (h x)) (F := fun _ => 1)
    continuous_const (expBounded_const 1)
  simp only [one_mul] at key
  refine (key.log (integral_exp_ferroExponent_pos hg b J _).ne').congr_deriv ?_
  have hE (φ : X → ℝ) : ferroExponent 0 f φ = ∑ x, f x * φ x := by simp [ferroExponent]
  rw [← integral_ferroLaw hg]
  simp only [hE]
  rw [integral_finsetSum _ fun x _ => (integrable_ferroLaw hg b J _ (continuous_apply x) (FieldCovariance.expBounded_apply x)).const_mul (f x)]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

/-- The bound for a function `f` on all sites. -/
private theorem integral_exp_centred_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h f : X → ℝ) :
    ∫ φ, Real.exp (∑ x, f x * (φ x - fieldMean (ferroLaw g b J h) x)) ∂ferroLaw g b J h ≤
      Real.exp (absQuadratic (ferroLaw g b J 0) univ f / 2) := by
  have hg := hgb.1
  set Q := absQuadratic (ferroLaw g b J 0) univ f with hQ
  let M : ℝ → ℝ := fun t => ∑ x, f x * fieldMean (ferroLaw g b J (h + t • f)) x
  have hM (t : ℝ) : HasDerivAt M (∑ x, f x * ∑ y, fieldCov (ferroLaw g b J (h + t • f)) x y * f y) t := by
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul (f x) ?_
    have h1 := (fieldDerivatives X g b J (h + t • f) f hgb hJ.1).2.1 x
    have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (f := fun r : ℝ => fieldMean (ferroLaw g b J (h + t • f + r • f)) x)
      (f' := ∑ y, fieldCov (ferroLaw g b J (h + t • f)) x y * f y) (by rwa [sub_self])
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]
  have hM' (t : ℝ) : ∑ x, f x * ∑ y, fieldCov (ferroLaw g b J (h + t • f)) x y * f y ≤ Q := by
    rw [hQ, absQuadratic]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    obtain ⟨h1, h2⟩ := (arbitraryFieldCovariance X g b J (h + t • f) hgb hJ).2.2 x y
    calc f x * (fieldCov (ferroLaw g b J (h + t • f)) x y * f y)
        ≤ |f x * (fieldCov (ferroLaw g b J (h + t • f)) x y * f y)| := le_abs_self _
      _ = |f x| * fieldCov (ferroLaw g b J (h + t • f)) x y * |f y| := by rw [abs_mul, abs_mul, abs_of_nonneg h1, mul_assoc]
      _ ≤ |f x| * pairMoment (ferroLaw g b J 0) x y * |f y| := by gcongr
  have hB1 (t : ℝ) : HasDerivAt (fun t : ℝ => M 0 + Q * t) Q t := by
    simpa using ((hasDerivAt_id t).const_mul Q).const_add (M 0)
  have hB2 (t : ℝ) : HasDerivAt (fun t : ℝ => Real.log (partitionFn g b J h) + (M 0 * t + Q / 2 * t ^ 2)) (M 0 + Q * t) t := by
    refine ((((hasDerivAt_id t).const_mul (M 0)).add ((hasDerivAt_pow 2 t).const_mul (Q / 2))).const_add _).congr_deriv ?_
    norm_num
    ring
  have hlog := le_of_hasDerivAt_le (hasDerivAt_log_partitionFn hg b J h f) hB2 (by simp)
    (fun t ht => le_of_hasDerivAt_le hM hB1 (by simp) (fun r _ => hM' r) ht) zero_le_one
  have hZ0 : 0 < partitionFn g b J h := integral_exp_ferroExponent_pos hg b J h
  have hZ1 : 0 < partitionFn g b J (h + f) := integral_exp_ferroExponent_pos hg b J (h + f)
  have hM0 : M 0 = ∑ x, f x * fieldMean (ferroLaw g b J h) x := by simp only [M, zero_smul, add_zero]
  have e : ∫ φ, Real.exp (∑ x, f x * (φ x - fieldMean (ferroLaw g b J h) x)) ∂ferroLaw g b J h =
      Real.exp (-M 0) * (partitionFn g b J (h + f) / partitionFn g b J h) := by
    have e1 (φ : X → ℝ) : Real.exp (∑ x, f x * (φ x - fieldMean (ferroLaw g b J h) x)) = Real.exp (-M 0) * Real.exp (∑ x, f x * φ x) := by
      rw [← Real.exp_add, hM0]
      congr 1
      simp only [mul_sub, sum_sub_distrib]
      ring
    simp only [e1]
    rw [integral_const_mul, integral_ferroLaw hg]
    simp only [← Real.exp_add, ← ferroExponent_add_field]
    rfl
  rw [e, ← Real.exp_log (div_pos hZ1 hZ0), ← Real.exp_add, Real.log_div hZ1.ne' hZ0.ne']
  refine Real.exp_le_exp.mpr ?_
  simp only [one_smul] at hlog
  linarith only [hlog]

/-- **Lemma 5.5(iv)**: `E_h[exp⟨f, φ - m(h)⟩] ≤ exp(½⟨|f|, G(0)|f|⟩)` for a finite ferromagnet in an arbitrary field. -/
theorem arbitraryFieldExponential : Phi44Eps.ArbitraryField.partExponential.Stmt := by
  classical
  intro X _ g b J h hgb hJ
  obtain ⟨h1, h2, _⟩ := arbitraryFieldCovariance X g b J h hgb hJ
  refine ⟨h1, h2, fun s f => ?_⟩
  have key := integral_exp_centred_le hgb hJ h fun x => if x ∈ s then f x else 0
  have hs (F : X → ℝ) : ∑ x, (if x ∈ s then F x else 0) = ∑ x ∈ s, F x := by rw [sum_ite_mem, univ_inter]
  simpa only [absQuadratic, ite_mul, zero_mul, mul_ite, mul_zero, apply_ite abs, abs_zero, hs, sum_ite_irrel, sum_const_zero] using key

end Phi44Eps.Proofs
