module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7b.Contract.Growth

/-!
# Single-site exponential moments under a conditional law

The centered subgaussian bound and the bound on the conditional mean imply
the weighted coarse-field growth estimate in e.growthint, paper lines
3879–3887. The version here permits any fixed power of the single-site
exponential by putting the power in the smallness condition on b.
-/

open Filter MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The conditional exponential moment of one fine coordinate, bounded by
a coarse exponential kernel at one quarter of the coarse field. -/
public theorem metric_conditional_exp_abs {c ζ C A a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hA : 4 * a * C ≤ A) (haA : a ≤ A)
    (hsmall : A * (b : ℝ) ^ (-ζ) * (Real.exp (4 * c) * coerciveExpMass (c / 2)) ≤ 1)
    (μ : Measure (TorusField (b * N))) (φ' : TorusField N)
    (hmean : ∀ u : TorusSite (b * N), |∫ x, x u ∂μ| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c * torusDist u (scaleSite b y) / b) * |φ' y|)
    (hsub : ∀ (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun x => Real.exp (t * (x u - ∫ w, w u ∂μ))) μ ∧
      ∫ x, Real.exp (t * (x u - ∫ w, w u ∂μ)) ∂μ ≤ Real.exp (C * t ^ 2))
    (u : TorusSite (b * N)) :
    Integrable (fun x => Real.exp (a * |x u|)) μ ∧
      ∫ x, Real.exp (a * |x u|) ∂μ ≤
        (2 * Real.exp (C * a ^ 2 + A + 4 * c)) *
          ∑ y, Real.exp (-c * torusDist u (scaleSite b y) / b + |φ' y / 4|) := by
  let m := fun u : TorusSite (b * N) => ∫ x, x u ∂μ
  let z' := fun y => φ' y / 4
  let F := fun x : TorusField (b * N) => Real.exp (a * |x u|)
  let G := fun x : TorusField (b * N) =>
    Real.exp (a * (x u - m u)) + Real.exp (-a * (x u - m u))
  have hA₀ : 0 ≤ A := ha.trans haA
  have hz (v : TorusSite (b * N)) : |a * m v| ≤ A * (1 + (b : ℝ) ^ (-ζ) *
      ∑ y, Real.exp (-c * torusDist v (scaleSite b y) / b) * |z' y|) := by
    have hh := mul_le_mul_of_nonneg_left (hmean v) ha
    rw [abs_mul, abs_of_nonneg ha]
    have h₀ : 0 ≤ (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c * torusDist v (scaleSite b y) / b) * |z' y| :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hEq : (∑ y, Real.exp (-c * torusDist v (scaleSite b y) / b) * |φ' y|) =
        4 * ∑ y, Real.exp (-c * torusDist v (scaleSite b y) / b) * |z' y| := by
      simp only [z', abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [hEq] at hh
    have hh' := mul_le_mul_of_nonneg_right hA h₀
    linarith only [hh, hh', haA]
  have hJ := contract_exp_growth hc hA₀ hsmall (fun v => a * m v) z' hz u
  rw [abs_mul, abs_of_nonneg ha] at hJ
  have hFG (x : TorusField (b * N)) : F x ≤ Real.exp (a * |m u|) * G x := by
    have htriangle : |x u| ≤ |x u - m u| + |m u| := by
      simpa only [sub_add_cancel] using abs_add_le (x u - m u) (m u)
    calc
      _ ≤ Real.exp (a * (|x u - m u| + |m u|)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htriangle ha)
      _ = Real.exp (a * |m u|) * Real.exp (a * |x u - m u|) := by
        rw [mul_add, Real.exp_add, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        change Real.exp (a * |x u - m u|) ≤ Real.exp (a * (x u - m u)) + Real.exp (-a * (x u - m u))
        by_cases hx : 0 ≤ x u - m u
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hiG : Integrable G μ := (hsub u a).1.add (hsub u (-a)).1
  have hiF : Integrable F μ := by
    have hcF : Continuous F :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply u).abs)
    apply (hiG.const_mul (Real.exp (a * |m u|))).mono' hcF.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hFG x
  have hIntG : ∫ x, G x ∂μ ≤ 2 * Real.exp (C * a ^ 2) := by
    unfold G m
    rw [integral_add (hsub u a).1 (hsub u (-a)).1]
    have h := (hsub u (-a)).2
    rw [neg_sq] at h
    linarith only [h, (hsub u a).2]
  refine ⟨hiF, ?_⟩
  change ∫ x, F x ∂μ ≤ _
  calc
    _ ≤ ∫ x, Real.exp (a * |m u|) * G x ∂μ :=
      integral_mono hiF (hiG.const_mul _) hFG
    _ ≤ Real.exp (a * |m u|) * (2 * Real.exp (C * a ^ 2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIntG (Real.exp_pos _).le
    _ ≤ (Real.exp (A + 4 * c) *
        ∑ y, Real.exp (-c * torusDist u (scaleSite b y) / b + |φ' y / 4|)) *
          (2 * Real.exp (C * a ^ 2)) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by
      rw [show C * a ^ 2 + A + 4 * c = C * a ^ 2 + (A + 4 * c) by ring,
        Real.exp_add (C * a ^ 2) (A + 4 * c)]
      ring

end Phi44.Proofs
