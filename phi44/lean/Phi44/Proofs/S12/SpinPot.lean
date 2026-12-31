module

public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Regularity of the spin potential

The one-site energy at paper line 3861 is quartic. Its iterated derivatives
are controlled by the scalar derivatives at each site, and its Hessian is diagonal.
-/

open scoped ContDiff

namespace Phi44.Proofs

private def spinQuartic (a b c t : ℝ) : ℝ := a * t ^ 2 + b * t ^ 4 + c * t

private theorem spinQuartic_smooth (a b c : ℝ) : ContDiff ℝ ∞ (spinQuartic a b c) := by
  unfold spinQuartic
  fun_prop

private theorem spinQuartic_iteratedDeriv (a b c t : ℝ) (n : ℕ) :
    iteratedDeriv n (spinQuartic a b c) t =
      a * (2 : ℕ).descFactorial n * t ^ (2 - n) +
      b * (4 : ℕ).descFactorial n * t ^ (4 - n) +
      c * (1 : ℕ).descFactorial n * t ^ (1 - n) := by
  have h : spinQuartic a b c = fun u => a * u ^ 2 + b * u ^ 4 + c * u ^ 1 := by
    funext u
    simp only [spinQuartic, pow_one]
  rw [h, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_assoc]

private theorem spinPower_bound (d n : ℕ) (hd : d ≤ 4) (c t R : ℝ)
    (ht : ‖t‖ ≤ R) (hR : 1 ≤ R) :
    ‖c * (d.descFactorial n : ℝ) * t ^ (d - n)‖ ≤
      (‖c‖ * d.descFactorial n) * R ^ (4 - n) := by
  rw [norm_mul, norm_mul, norm_natCast, norm_pow]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) ht _).trans
    (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hd n))

/-- The descending factorial coefficients vanish once the order exceeds the degree. -/
private theorem spinQuartic_bound (a b c t R : ℝ) (n : ℕ) (ht : ‖t‖ ≤ R) (hR : 1 ≤ R) :
    ‖iteratedDeriv n (spinQuartic a b c) t‖ ≤
      (‖a‖ * (2 : ℕ).descFactorial n + ‖b‖ * (4 : ℕ).descFactorial n +
        ‖c‖ * (1 : ℕ).descFactorial n) * R ^ (4 - n) := by
  rw [spinQuartic_iteratedDeriv, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (spinPower_bound 2 n (by decide) a t R ht hR)
      (spinPower_bound 4 n (by decide) b t R ht hR)))
    (spinPower_bound 1 n (by decide) c t R ht hR))

section Coordinates

variable {X : Type*} [Fintype X]

private theorem spinCompose_bound (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (x : X)
    (φ : X → ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun ψ : X → ℝ => q (ψ x)) φ‖ ≤ ‖iteratedDeriv n q (φ x)‖ := by
  let P : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun ψ => by
    rw [one_mul]
    exact norm_le_pi_norm ψ x
  change ‖iteratedFDeriv ℝ n (q ∘ P) φ‖ ≤ _
  rw [P.iteratedFDeriv_comp_right hq φ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hP))

variable [DecidableEq X]

private theorem spinPartial_sum (q q' : X → ℝ → ℝ)
    (hq : ∀ x t, HasDerivAt (q x) (q' x t) t) (x : X) (φ : X → ℝ) :
    sitePartial x (fun ψ : X → ℝ => ∑ y, q y (ψ y)) φ = q' x (φ x) := by
  have h (y : X) : HasFDerivAt (fun ψ : X → ℝ => q y (ψ y))
      (q' y (φ y) • ContinuousLinearMap.proj y) φ :=
    (hq y (φ y)).comp_hasFDerivAt φ
      (ContinuousLinearMap.proj y : (X → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [sitePartial, fderiv_fun_sum (fun y _ => (h y).differentiableAt)]
  simp only [sum_apply, fun y => (h y).fderiv,
    smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem spinPartial_coordinate (q : ℝ → ℝ) (a : ℝ) (x y : X) (φ : X → ℝ)
    (hq : HasDerivAt q a (φ y)) :
    sitePartial x (fun ψ : X → ℝ => q (ψ y)) φ = if y = x then a else 0 := by
  have h : HasFDerivAt (fun ψ : X → ℝ => q (ψ y)) (a • ContinuousLinearMap.proj y) φ :=
    hq.comp_hasFDerivAt φ
      (ContinuousLinearMap.proj y : (X → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [sitePartial, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

end Coordinates

private theorem spinQuartic_hasDerivAt (a b c t : ℝ) :
    HasDerivAt (spinQuartic a b c) (2 * a * t + 4 * b * t ^ 3 + c) t := by
  convert (((hasDerivAt_pow 2 t).const_mul a).add
    ((hasDerivAt_pow 4 t).const_mul b)).add ((hasDerivAt_id t).const_mul c) using 1
  · rfl
  · norm_num
    ring

private theorem spinQuartic_second (a b c t : ℝ) :
    HasDerivAt (fun u : ℝ => 2 * a * u + 4 * b * u ^ 3 + c) (2 * a + 12 * b * t ^ 2) t := by
  convert ((((hasDerivAt_id t).const_mul (2 * a)).add
    ((hasDerivAt_pow 3 t).const_mul (4 * b))).add_const c) using 1
  norm_num
  ring

/-- Smoothness, polynomial derivative growth and the Hessian bound for the spin potential. -/
public theorem spinPotentialRegular : Phi44.SpinPotential.Regular.Stmt := by
  intro L _ mass g hg φ₀
  let a : ℝ := 32 + mass / 2
  let b : ℝ := g / 4
  let c (x : TorusSite L) : ℝ := -64 * φ₀ x
  have hW : spinPotential L mass g φ₀ =
      fun φ => ∑ x, spinQuartic a b (c x) (φ x) := by
    funext φ
    apply Finset.sum_congr rfl
    intro x _
    dsimp [spinPotential, spinQuartic, a, b, c]
    ring
  have hs (x : TorusSite L) : ContDiff ℝ ∞
      (fun φ : TorusField L => spinQuartic a b (c x) (φ x)) :=
    (spinQuartic_smooth a b (c x)).comp (contDiff_apply ℝ ℝ x)
  rw [hW]
  constructor
  · constructor
    · exact ContDiff.sum fun x _ => hs x
    · intro n _hn
      let C (x : TorusSite L) : ℝ :=
        ‖a‖ * (2 : ℕ).descFactorial n + ‖b‖ * (4 : ℕ).descFactorial n +
          ‖c x‖ * (1 : ℕ).descFactorial n
      refine ⟨∑ x, C x, 4 - n, fun φ => ?_⟩
      rw [iteratedFDeriv_fun_sum_apply (fun x _ => ((hs x).of_le (by simp)).contDiffAt),
        Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact (spinCompose_bound _ (spinQuartic_smooth a b (c x)) x φ n).trans
        (spinQuartic_bound a b (c x) _ _ n
          ((norm_le_pi_norm φ x).trans (le_add_of_nonneg_left zero_le_one))
          (le_add_of_nonneg_right (norm_nonneg φ)))
  · intro φ f
    have hfirst (y : TorusSite L) :
        sitePartial y (fun ψ : TorusField L => ∑ z, spinQuartic a b (c z) (ψ z)) =
          fun ψ => 2 * a * ψ y + 4 * b * ψ y ^ 3 + c y :=
      funext fun ψ => spinPartial_sum _ _ (fun z t => spinQuartic_hasDerivAt a b (c z) t) y ψ
    have hsecond (x y : TorusSite L) :
        sitePartial x (sitePartial y
          (fun ψ : TorusField L => ∑ z, spinQuartic a b (c z) (ψ z))) φ =
          if y = x then 64 + mass + 3 * g * φ y ^ 2 else 0 := by
      rw [hfirst y, spinPartial_coordinate _ _ x y φ (spinQuartic_second a b (c y) (φ y))]
      congr 1
      dsimp [a, b]
      ring
    simp only [hsecond, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnonneg : 0 ≤ (3 * g * φ x ^ 2) * f x ^ 2 := by positivity
    nlinarith only [hnonneg]

end Phi44.Proofs
