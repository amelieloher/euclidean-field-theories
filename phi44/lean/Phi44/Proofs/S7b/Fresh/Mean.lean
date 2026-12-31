module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S12.OneLink.Lp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Changing the tilted law with the observable held fixed

This is the covariance term of paper line 1604. The two endpoint
densities give a single integrable majorant on the closed interval.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs.Fresh

variable {X : Type} [Fintype X]

private theorem one_add_abs_hasExpGrowth {G : (X → ℝ) → ℝ} (hG : HasExpGrowth G) :
    HasExpGrowth (fun x => 1 + |G x|) := by
  obtain ⟨hGc, K, a, hK⟩ := hG
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg (G 0)).trans (hK 0)
  refine ⟨continuous_const.add hGc.abs, 1 + K, max 0 a, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity), add_mul, one_mul]
  have h₀ : 1 ≤ Real.exp (max 0 a * ‖x‖) := Real.one_le_exp (by positivity)
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right 0 a) (norm_nonneg x))
  exact add_le_add h₀ ((hK x).trans (mul_le_mul_of_nonneg_left h₁ hK0))

/-- The covariance identity on a closed affine interpolation interval. -/
public theorem fixedMean_deriv (hmean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {W G F : (X → ℝ) → ℝ} (hW : Continuous W) (hG : HasExpGrowth G) (hF : HasExpGrowth F)
    (hlaw : ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => W x + s * G x) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw fun x => W x + s * G x))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => ∫ x, F x ∂gibbsLaw (fun x => W x + s * G x))
      (-covariance G F (gibbsLaw fun x => W x + t * G x)) (Icc 0 1) t := by
  let Φ (s : ℝ) (x : X → ℝ) := W x + s * G x
  let M (x : X → ℝ) := (1 + |G x|) * (1 + |F x|)
  have hI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x => Real.exp (-Φ s x) * M x) := by
    obtain ⟨hd, hm⟩ := hlaw s hs
    have hM : HasExpGrowth M :=
      calcExpGrowth_mul (one_add_abs_hasExpGrowth hG) (one_add_abs_hasExpGrowth hF)
    simpa only [smul_eq_mul] using
      (integrable_tilted_iff hd.1 M).mp (calcExpGrowth_integrable hm hM)
  have hmajor : ∃ ε > 0, ∃ D : (X → ℝ) → ℝ, Integrable D ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      |s - t| < ε → ∀ x, Real.exp (-Φ s x) * ((1 + |G x|) * (1 + |F x|) + |(0 : ℝ)|) ≤ D x := by
    refine ⟨1, zero_lt_one, (fun x => Real.exp (-Φ 0 x) * M x + Real.exp (-Φ 1 x) * M x),
      (hI 0 (left_mem_Icc.mpr zero_le_one)).add (hI 1 (right_mem_Icc.mpr zero_le_one)), ?_⟩
    intro s hs _ x
    have hM : 0 ≤ M x := by unfold M; positivity
    simp only [abs_zero, add_zero]
    change Real.exp (-Φ s x) * M x ≤ _
    by_cases h : 0 ≤ G x
    · have h₀ : -Φ s x ≤ -Φ 0 x := by dsimp [Φ]; nlinarith only [mul_nonneg hs.1 h]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₀) hM).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) hM))
    · have h₁ : -Φ s x ≤ -Φ 1 x := by
        dsimp [Φ]
        nlinarith only [mul_le_mul_of_nonpos_right hs.2 (le_of_not_ge h)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) hM).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hM))
  have hd (x : X → ℝ) (s : ℝ) :
      HasDerivWithinAt (fun t => Φ t x) (G x) (Icc 0 1) s :=
    (((hasDerivAt_id s).mul_const (G x)).const_add (W x) |>.congr_deriv (one_mul _)).hasDerivWithinAt
  have h := (hmean (X → ℝ) volume Φ (fun _ => G) (fun _ => F) (fun _ _ => 0) (Icc 0 1) t
    (NeZero.ne _) (convex_Icc 0 1) ht
    (fun s => (hW.add (continuous_const.mul hG.1)).measurable)
    (fun _ => hG.1.measurable) (fun _ => hF.1.measurable) (fun _ => measurable_const)
    (fun x s _ => hd x s) (fun x s _ => hasDerivWithinAt_const s _ (F x)) hmajor).2.2.2.2
  obtain ⟨hD, hM⟩ := hlaw t ht
  let : IsProbabilityMeasure (gibbsLaw (Φ t)) := hD.isProbabilityMeasure
  have hm {A : (X → ℝ) → ℝ} (hA : HasExpGrowth A) : MemLp A 2 (gibbsLaw (Φ t)) := by
    obtain ⟨hAc, C, a, hA⟩ := hA
    exact oneLink_memLp_exp (K := C) (a := a) hM hAc hA 2 (by decide)
  have he : jointCumulant (gibbsLaw (Φ t)) (![G, F] : Fin 2 → (X → ℝ) → ℝ) =
      covariance G F (gibbsLaw (Φ t)) := by
    rw [jointCumulant_fin_two, covariance_eq_sub (hm hG) (hm hF)]
    rfl
  change HasDerivWithinAt (fun s => ∫ x, F x ∂gibbsLaw (Φ s))
    ((∫ x, 0 ∂gibbsLaw (Φ t)) - jointCumulant (gibbsLaw (Φ t)) (![G, F] : Fin 2 → (X → ℝ) → ℝ))
    (Icc 0 1) t at h
  simpa only [integral_zero, zero_sub, he] using h

/-- Uniform covariance control bounds the change of a fixed observable. -/
public theorem fixedMean_change (hmean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {W G F : (X → ℝ) → ℝ} (hW : Continuous W) (hG : HasExpGrowth G) (hF : HasExpGrowth F)
    (hlaw : ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => W x + s * G x) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw fun x => W x + s * G x))
    {C : ℝ} (hcov : ∀ s ∈ Icc (0 : ℝ) 1,
      |covariance G F (gibbsLaw fun x => W x + s * G x)| ≤ C) :
    |(∫ x, F x ∂gibbsLaw (fun x => W x + G x)) - ∫ x, F x ∂gibbsLaw W| ≤ C := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hs => fixedMean_deriv hmean hW hG hF hlaw hs)
    (fun s hs => by simpa only [Real.norm_eq_abs, abs_neg] using hcov s hs)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [one_mul, zero_mul, add_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

end Phi44.Proofs.Fresh
