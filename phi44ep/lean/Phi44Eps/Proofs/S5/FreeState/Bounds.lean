module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.OneSite.SecondMoment
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.FreeState.Volume

/-!
# Exponential moments of the free laws, uniformly in the volume

Paper `paper/phi44eps.tex`, line 983, for a general interaction kernel `J` and a bounded field `h`. The rows of the matrices `J(x-y)` on finite sets have absolute sums at
most `∑|J|`, so the second moments are bounded uniformly in the volume (`secondMomentByRowSum`; for `g = ∞` one has `φ² = b`). The exponential moments of one spin
follow from Lemma 5.5(iv), and those of several spins from `exp(C ∑_{x∈s} |φ(x)|) ≤ 1 + ∑_{x∈s} (exp(nφ(x)) + exp(-nφ(x)))` with `n = |C| |s|`.

* `exists_expBound_boxLaw`: the uniform bounds.
* `hasUniformExpMoments_boxLaw`: the same in the form that the convergence theorems need.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.FreeState

/-! ### Second moments -/

/-- In the Ising model `φ(x)² = b` almost surely. -/
private theorem sq_spin_ae {X : Type*} [Fintype X] {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    (fun φ : X → ℝ => φ x ^ 2) =ᵐ[ferroLaw ⊤ b J h] fun _ => b := by
  have h1 : ∀ᵐ s ∂singleSpin ⊤ b, s ^ 2 = b := by
    rw [singleSpin_top, ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.sq_sqrt hb.le]
  have h2 : ∀ᵐ φ ∂ferroRef ⊤ b X, φ x ^ 2 = b := (Measure.tendsto_eval_ae_ae (μ := fun _ : X => singleSpin ⊤ b) (i := x)).eventually h1
  rw [ferroLaw, ferroMeasure_eq]
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_eq h2

/-- The second moments of the free laws are bounded uniformly in the volume and in the fields `|h| ≤ H`. -/
private theorem exists_secondMoment_le {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {H : ℝ}
    (hH : 0 ≤ H) : ∃ M : ℝ, 0 < M ∧ ∀ (Λ : Finset Site) (h : Field), (∀ x, |h x| ≤ H) → ∀ x : Λ, ∫ φ, φ x ^ 2 ∂finiteLaw g b J Λ h ≤ M := by
  by_cases ht : g = ⊤
  · subst ht
    refine ⟨b, hgb.2 rfl, fun Λ h _ x => ?_⟩
    have := isProbabilityMeasure_ferroLaw hgb.1 b (kernelMatrix J Λ) fun x => h x
    rw [finiteLaw, integral_congr_ae (sq_spin_ae (hgb.2 rfl) _ _ x)]
    simp
  · have hG : 0 < g.toReal := ENNReal.toReal_pos hgb.1.ne' ht
    set K : ℝ := ∑' x, |J x| with hK
    have hK0 : 0 ≤ K := tsum_nonneg fun x => abs_nonneg _
    set N : ℝ := (1 + K + H) / g.toReal with hN
    have hN0 : 0 ≤ N := by positivity
    have hNG : g.toReal * N = 1 + K + H := mul_div_cancel₀ _ hG.ne'
    refine ⟨1 + N, by positivity, fun Λ h hh x => ?_⟩
    refine (secondMomentByRowSum Λ g b (kernelMatrix J Λ) (fun x => h x) K H (1 + N) hgb.1 (lt_top_iff_ne_top.2 ht)
      (isFerromagnetic_kernelMatrix hJ Λ).1 (fun x => ?_) (fun x => hh x) (by positivity) ?_ x).2
    · have hinj : Function.Injective fun y : Λ => x.1 - y.1 := fun y y' hy => Subtype.ext (sub_right_injective hy)
      have h1 := hJ.2.2.abs.sum_le_tsum (univ.map ⟨_, hinj⟩) fun y _ => abs_nonneg _
      rwa [sum_map] at h1
    · have hs : √(1 + N) ≤ 1 + N := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      calc 1 + K * (1 + N) + H * √(1 + N) ≤ 1 * (1 + N) + K * (1 + N) + H * (1 + N) := by gcongr; linarith
        _ = g.toReal * N * (1 + N) := by rw [hNG]; ring
        _ ≤ g.toReal * (1 + N) ^ 2 := by nlinarith [mul_nonneg hG.le (by positivity : 0 ≤ 1 + N)]

/-! ### Exponential moments -/

/-- The exponential moments of one spin are bounded by its second moments in the field `h` and in the field zero. -/
private theorem integral_exp_spin_le {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J)
    {h : X → ℝ} {M : ℝ} {x : X} (h1 : ∫ φ, φ x ^ 2 ∂ferroLaw g b J h ≤ M) (h0 : ∫ φ, φ x ^ 2 ∂ferroLaw g b J 0 ≤ M) (t : ℝ) :
    ∫ φ, Real.exp (t * φ x) ∂ferroLaw g b J h ≤ Real.exp (|t| * ((1 + M) / 2) + t ^ 2 * M / 2) := by
  have hP := isProbabilityMeasure_ferroLaw hgb.1 b J h
  have hsub := (arbitraryFieldExponential X g b J h hgb hJ).2.2 {x} fun _ => t
  simp only [sum_singleton, absQuadratic, pairMoment, ← pow_two] at hsub
  set a := fieldMean (ferroLaw g b J h) x with ha
  have i1 : Integrable (fun φ : X → ℝ => φ x) (ferroLaw g b J h) := integrable_ferroLaw hgb.1 b J h (by fun_prop) (OneSite.expBounded_apply x)
  have i2 : Integrable (fun φ : X → ℝ => φ x ^ 2) (ferroLaw g b J h) :=
    integrable_ferroLaw hgb.1 b J h (by fun_prop) (OneSite.expBounded_pow (OneSite.expBounded_apply x) 2)
  have ha' : |a| ≤ (1 + M) / 2 := by
    calc |a| ≤ ∫ φ, |φ x| ∂ferroLaw g b J h := abs_integral_le_integral_abs
      _ ≤ ∫ φ, (1 + φ x ^ 2) / 2 ∂ferroLaw g b J h := by
        refine integral_mono i1.abs (((integrable_const 1).add i2).div_const 2) fun φ => ?_
        change |φ x| ≤ (1 + φ x ^ 2) / 2
        rw [← sq_abs (φ x)]
        linarith [sq_nonneg (|φ x| - 1)]
      _ ≤ (1 + M) / 2 := by
        rw [integral_div, integral_add (integrable_const 1) i2]
        simp only [integral_const, probReal_univ, one_smul]
        linarith
  have e (φ : X → ℝ) : Real.exp (t * φ x) = Real.exp (t * a) * Real.exp (t * (φ x - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [e]
  rw [integral_const_mul, Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (hsub.trans (Real.exp_le_exp.2 ?_)) (integral_nonneg fun φ => (Real.exp_pos _).le) (Real.exp_pos _).le
  · exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ha' (abs_nonneg _)))
  · have := mul_le_mul_of_nonneg_left h0 (sq_nonneg t)
    rw [← sq_abs t] at this ⊢
    linarith

/-- The exponential of finitely many spins is bounded by exponentials of one spin. -/
theorem exp_sum_abs_le (s : Finset Site) (C : ℝ) (φ : Field) :
    Real.exp (C * ∑ x ∈ s, |φ x|) ≤ 1 + ∑ x ∈ s, (Real.exp (|C| * #s * φ x) + Real.exp (-(|C| * #s) * φ x)) := by
  have hpos : ∀ x ∈ s, 0 ≤ Real.exp (|C| * #s * φ x) + Real.exp (-(|C| * #s) * φ x) := fun x _ => by positivity
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun x => |φ x|) hs
  have h1 : ∑ y ∈ s, |φ y| ≤ #s * |φ x| := by simpa using sum_le_card_nsmul s _ _ hmax
  have h2 : C * ∑ y ∈ s, |φ y| ≤ |(|C| * #s * φ x)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |C| * (#s : ℝ)), mul_assoc]
    exact mul_le_mul (le_abs_self C) h1 (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg C)
  have h3 := (Real.exp_le_exp.2 h2).trans (Real.exp_abs_le _)
  have h4 := single_le_sum hpos hx
  rw [← neg_mul] at h3
  linarith

/-- The free laws are probability measures. -/
theorem isProbabilityMeasure_boxLaw {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (J : Site → ℝ) (Λ : Finset Site) (h : Field) :
    IsProbabilityMeasure (boxLaw g b J Λ h) := by
  have := isProbabilityMeasure_ferroLaw hgb.1 b (kernelMatrix J Λ) fun x => h x
  exact (Measure.isProbabilityMeasure_map_iff (μ := finiteLaw g b J Λ h) (measurable_extendZero Λ).aemeasurable).2 this

/-- The exponential moments of the free laws are bounded uniformly in the volume. -/
theorem exists_expBound_boxLaw {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field} {H : ℝ}
    (hH : ∀ x, |h x| ≤ H) (s : Finset Site) (C : ℝ) :
    ∃ K : ℝ, ∀ Λ : Finset Site, Integrable (fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)) (boxLaw g b J Λ h) ∧
      ∫ φ, Real.exp (C * ∑ x ∈ s, |φ x|) ∂boxLaw g b J Λ h ≤ K := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  obtain ⟨M, hM, hsec⟩ := exists_secondMoment_le hgb hJ hH0
  let E : ℝ → ℝ := fun t => Real.exp (|t| * ((1 + M) / 2) + t ^ 2 * M / 2)
  have hE : ∀ (Λ : Finset Site) (x : Site) (t : ℝ), Integrable (fun φ : Field => Real.exp (t * φ x)) (boxLaw g b J Λ h) ∧
      ∫ φ, Real.exp (t * φ x) ∂boxLaw g b J Λ h ≤ E t := fun Λ x t => by
    have hP := isProbabilityMeasure_ferroLaw hgb.1 b (kernelMatrix J Λ) fun x => h x
    have hm : Measurable fun φ : Field => Real.exp (t * φ x) := by fun_prop
    rw [integral_boxLaw _ _ _ _ _ hm, boxLaw, integrable_map_measure hm.aestronglyMeasurable (measurable_extendZero Λ).aemeasurable]
    by_cases hx : x ∈ Λ
    · simp only [Function.comp_def, extendZero, hx, dite_true]
      refine ⟨?_, integral_exp_spin_le hgb (isFerromagnetic_kernelMatrix hJ Λ) (hsec Λ h hH ⟨x, hx⟩)
        (hsec Λ 0 (fun _ => by simpa using hH0) ⟨x, hx⟩) t⟩
      have := ((arbitraryFieldExponential Λ g b (kernelMatrix J Λ) (fun x => h x) hgb (isFerromagnetic_kernelMatrix hJ Λ)).1.2 {⟨x, hx⟩} |t|)
      refine this.mono' (by fun_prop : Measurable fun φ : Λ → ℝ => Real.exp (t * φ ⟨x, hx⟩)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, sum_singleton, ← abs_mul]
      exact Real.exp_le_exp.2 (le_abs_self _)
    · simp only [Function.comp_def, extendZero, hx, dite_false, mul_zero, Real.exp_zero]
      refine ⟨integrable_const (μ := ferroLaw g b (kernelMatrix J Λ) fun x => h x) 1, ?_⟩
      have h1 : ∫ _, (1 : ℝ) ∂finiteLaw g b J Λ h = 1 := by
        rw [finiteLaw]
        simp
      rw [h1]
      exact Real.one_le_exp (by positivity)
  set n : ℝ := |C| * #s with hn
  refine ⟨1 + ∑ x ∈ s, (E n + E (-n)), fun Λ => ?_⟩
  have hP : IsProbabilityMeasure (boxLaw g b J Λ h) := isProbabilityMeasure_boxLaw hgb J Λ h
  have i1 : ∀ x ∈ s, Integrable (fun φ : Field => Real.exp (n * φ x) + Real.exp (-n * φ x)) (boxLaw g b J Λ h) := fun x _ =>
    (hE Λ x n).1.add (hE Λ x (-n)).1
  have i2 : Integrable (fun φ : Field => 1 + ∑ x ∈ s, (Real.exp (n * φ x) + Real.exp (-n * φ x))) (boxLaw g b J Λ h) :=
    (integrable_const 1).add (integrable_finsetSum _ i1)
  have i3 : Integrable (fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)) (boxLaw g b J Λ h) :=
    i2.mono' (by fun_prop : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)).aestronglyMeasurable (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact exp_sum_abs_le s C φ)
  refine ⟨i3, (integral_mono i3 i2 fun φ => exp_sum_abs_le s C φ).trans ?_⟩
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ i1), integral_finsetSum _ i1]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr with x hx
  rw [integral_add (hE Λ x n).1 (hE Λ x (-n)).1]
  exact add_le_add (hE Λ x n).2 (hE Λ x (-n)).2

/-- The free laws have locally bounded exponential moments along every filter. -/
theorem hasUniformExpMoments_boxLaw {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field} {H : ℝ}
    (hH : ∀ x, |h x| ≤ H) (l : Filter (Finset Site)) : HasUniformExpMoments (fun Λ : Finset Site => boxLaw g b J Λ h) l := by
  refine ⟨Eventually.of_forall fun Λ => isProbabilityMeasure_boxLaw hgb J Λ h, fun s C => ?_⟩
  obtain ⟨K, hK⟩ := exists_expBound_boxLaw hgb hJ hH s C
  exact ⟨K, Eventually.of_forall hK⟩

end Phi44Eps.Proofs.FreeState
