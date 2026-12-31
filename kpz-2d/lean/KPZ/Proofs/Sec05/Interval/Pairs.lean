module

import KPZ.Proofs.Common.ProductMeasures
import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Interval.Restriction
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating a pair insertion

Pair marginals and permutation invariance give the two bounds in
Steps 3 and 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

public theorem integral_pair {n : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    {W : Plane → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ x, |W x| ≤ B)
    {a b : Fin (n+2)} (hab : a ≠ b) :
    (∫ X, W (X a - X b) ∂Measure.pi (fun _ : Fin (n+2) => A)) =
      ∫ x, ∫ y, W (x-y) ∂A ∂A := by
  obtain ⟨e, he₀, he₁⟩ := pair_permutation hab
  let g (X : Fin (n+2) → Plane) := W (X 0-X 1)
  have he := KPZ.integral_pi_permute A e g
  simp only [g, Function.comp_apply, he₀, he₁] at he
  rw [he]
  let F (p : Plane × Plane) := W (p.1-p.2)
  have hm : Measurable F := hW.comp (measurable_fst.sub measurable_snd)
  have hi : Integrable F (A.prod A) := Trial.integrable_bounded hm fun p => hB (p.1-p.2)
  have hp := KPZ.measurePreserving_firstPair n A
  have hfm : AEStronglyMeasurable F
      (Measure.map (fun X : Fin (n+2) → Plane => (X 0, X 1)) (Measure.pi fun _ => A)) :=
    hm.aestronglyMeasurable
  have he' := integral_map hp.measurable.aemeasurable (f := F) hfm
  rw [hp.map_eq] at he'
  exact he'.symm.trans (integral_prod F hi)

public theorem pair_energy_bound {n : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    {a b : Fin (n+2)} (hab : a ≠ b)
    {g : (Fin (n+2) → Plane) → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ X, |g X| ≤ B) :
    ‖∫ X, g X * torusPotential η d v l (X a-X b) ∂Measure.pi (fun _ => A)‖ₑ ≤
      ENNReal.ofReal (B * pairing η d v l A A) := by
  let W := torusPotential η d v l
  have hw : Measurable W := (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hwp (x : Plane) : 0 ≤ W x := (moments_periodized_pairPotential_bounds η hd hv hl hdl x).1
  have hwb (x : Plane) : |W x| ≤ v * rescale d η.autocorr 0 :=
    (abs_of_nonneg (hwp x)).trans_le (moments_periodized_pairPotential_bounds η hd hv hl hdl x).2
  have hp : Measurable (fun X : Fin (n+2) → Plane => W (X a-X b)) :=
    hw.comp ((measurable_pi_apply a).sub (measurable_pi_apply b))
  have hi := Trial.integrable_bounded (μ := Measure.pi fun _ : Fin (n+2) => A) hp
    (fun X => hwb (X a-X b))
  rw [Real.enorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ X, |g X * W (X a-X b)| ∂Measure.pi (fun _ => A) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := Measure.pi fun _ : Fin (n+2) => A) (fun X => g X * W (X a-X b))
    _ ≤ ∫ X, B * W (X a-X b) ∂Measure.pi (fun _ => A) := by
      have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      have hgm : Measurable (fun X => |g X * W (X a-X b)|) := by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using (hg.mul hp).norm
      have hm := Trial.integrable_bounded (μ := Measure.pi fun _ : Fin (n+2) => A)
        hgm (B := B * (v * rescale d η.autocorr 0)) (fun X => by
          rw [abs_abs, abs_mul]
          exact mul_le_mul (hB X) (hwb _) (abs_nonneg _) hB₀)
      exact integral_mono hm (hi.const_mul B) fun X => by
        rw [abs_mul, abs_of_nonneg (hwp _)]
        exact mul_le_mul_of_nonneg_right (hB X) (hwp _)
    _ = _ := by
      rw [integral_const_mul, integral_pair A hw hwb hab]
      rfl

public theorem pair_comparison_bound {n : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞} {a b : Fin (n+2)} (hab : a ≠ b)
    {g : (Fin (n+2) → Plane) → ℝ} (hg : ContDiff ℝ 1 g) (hp : IsPeriodicTest l g)
    {B : ℝ} (hB : 0 < B) (hstar : starNorm l g ≤ ENNReal.ofReal B) :
    ‖∫ X, g X * (torusPotential η d v l (X a-X b) -
        periodize l (referenceMultiplier η d v D) (X a-X b)) ∂Measure.pi (fun _ => A)‖ₑ ≤
      ENNReal.ofReal B * comparisonDefect η d v l D n A := by
  obtain ⟨e, he₀, he₁⟩ := pair_permutation hab
  let F (X : Fin (n+2) → Plane) := B⁻¹ * g (X ∘ e.symm)
  have hd : ContDiff ℝ 1 (fun X : Fin (n+2) → Plane => g (X ∘ e.symm)) :=
    contDiff_select e.symm.toEmbedding hg
  have hF : F ∈ starTests l (n+2) := by
    refine ⟨contDiff_const.mul hd, ?_, ?_⟩
    · intro β hβ X
      exact congrArg (B⁻¹ * ·) (periodic_select e.symm.toEmbedding hp β hβ X)
    · rw [show starNorm l F = ENNReal.ofReal |B⁻¹| *
          starNorm l (fun X : Fin (n+2) → Plane => g (X ∘ e.symm))
        from starNorm_const_mul _ hd]
      have hle := (starNorm_select (l := l) e.symm.toEmbedding hg).trans hstar
      refine (mul_le_mul_right hle _).trans ?_
      rw [abs_of_nonneg (inv_nonneg.mpr hB.le), ← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
        inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one]
  let W (x : Plane) := torusPotential η d v l x - periodize l (referenceMultiplier η d v D) x
  have he (X : Fin (n+2) → Plane) :
      g X * W (X a-X b) = B * multiplierChange η d v l D F (X ∘ e) := by
    have hh : (X ∘ e) ∘ e.symm = X := funext fun i => by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    unfold multiplierChange F
    simp only [hh, Function.comp_apply, he₀, he₁]
    change g X * W (X a-X b) = B * (B⁻¹ * g X * W (X a-X b))
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  change ‖∫ X, g X * W (X a-X b) ∂Measure.pi (fun _ => A)‖ₑ ≤ _
  simp_rw [he]
  rw [integral_const_mul, KPZ.integral_pi_permute, enorm_mul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg hB.le]
  have hh : ‖∫ X, multiplierChange η d v l D F X ∂Measure.pi (fun _ => A)‖ₑ ≤
      comparisonDefect η d v l D n A := by
    unfold comparisonDefect
    exact le_iSup_of_le F (le_iSup_of_le hF le_rfl)
  exact mul_le_mul_right hh _

end KPZ.Interval
