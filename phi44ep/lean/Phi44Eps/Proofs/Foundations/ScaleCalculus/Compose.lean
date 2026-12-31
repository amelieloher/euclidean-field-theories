module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.HeatCurve
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Functions of a quotient of two solutions of the heat equation

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5877–5881). Let `W` and `Z > 0` solve `∂_t u = tr(A_t ∂²u)`, let `f = W/Z`, and let `Ψ` be of class `C²`. Then
`(∂_t - tr(A_t ∂²)) (Z Ψ(f)) = -Z Ψ''(f) ⟨∂f, A_t ∂f⟩`. If the Gaussian vector `B_t w` has the covariance with `Ḃ_t B_tᵀ = -A_t`, the mean of `Z Ψ(f)` at `h + B_t w` has the derivative
`-∫ Z Ψ''(f) ⟨∂f, A_t ∂f⟩` (`hasDerivAt_ratio`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Topology ContDiff

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

/-! ### Polynomial growth -/

/-- If the derivative grows at most polynomially, so does the function. -/
private theorem poly_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {C : ℝ} {p : ℕ} (h : ∀ x, |deriv f x| ≤ C * (1 + |x|) ^ p) :
    ∃ D : ℝ, ∀ x, |f x| ≤ D * (1 + |x|) ^ (p + 1) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  refine ⟨|f 0| + C, fun x => ?_⟩
  have h1 : ‖f x - f 0‖ ≤ C * (1 + |x|) ^ p * ‖x - 0‖ := by
    refine (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_deriv_le (fun y _ => hf y) (fun y hy => (h y).trans ?_) (by simp) (by simp)
    have hy' : |y| ≤ |x| := by simpa using hy
    gcongr
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : (1 : ℝ) ≤ (1 + |x|) ^ (p + 1) := one_le_pow₀ (by linarith [abs_nonneg x])
  have h3 : |f x| ≤ |f 0| + |f x - f 0| := by simpa using abs_add_le (f 0) (f x - f 0)
  have h4 : C * (1 + |x|) ^ p * |x| ≤ C * (1 + |x|) ^ (p + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (f 0))]

variable {X : Type*} [Fintype X]

/-- `f = W/Z`. -/
@[expose] noncomputable def ratio (W Z : ℝ → (X → ℝ) → ℝ) (t : ℝ) (k : X → ℝ) : ℝ := W t k / Z t k

/-- The gradient of `f = W/Z`. -/
@[expose] noncomputable def ratio₁ (W Z : ℝ → (X → ℝ) → ℝ) (W₁ Z₁ : X → ℝ → (X → ℝ) → ℝ) (x : X) (t : ℝ) (k : X → ℝ) : ℝ := (W₁ x t k - ratio W Z t k * Z₁ x t k) / Z t k

/-- `Z Ψ''(f) ⟨∂f, A ∂f⟩`. -/
@[expose] noncomputable def flux (A : ℝ → Matrix X X ℝ) (Ψ : ℝ → ℝ) (W Z : ℝ → (X → ℝ) → ℝ) (W₁ Z₁ : X → ℝ → (X → ℝ) → ℝ) (t : ℝ) (k : X → ℝ) : ℝ :=
  Z t k * (deriv (deriv Ψ) (ratio W Z t k) * ∑ x, ∑ y, A t x y * (ratio₁ W Z W₁ Z₁ x t k * ratio₁ W Z W₁ Z₁ y t k))

section Calculus

variable {W Z : ℝ → (X → ℝ) → ℝ} {W₁ Z₁ : X → ℝ → (X → ℝ) → ℝ} {t : ℝ} {k : X → ℝ}

theorem hasFDerivAt_ratio (hW : HasFDerivAt (W t) (form fun x => W₁ x t k) k) (hZ : HasFDerivAt (Z t) (form fun x => Z₁ x t k) k) (h0 : Z t k ≠ 0) :
    HasFDerivAt (ratio W Z t) (form fun x => ratio₁ W Z W₁ Z₁ x t k) k := by
  have h : HasFDerivAt (fun k => W t k * (Z t k)⁻¹) _ k := hW.mul ((hasDerivAt_inv h0).comp_hasFDerivAt k hZ)
  simp only [← div_eq_mul_inv] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, form_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ratio₁, ratio]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

variable {Ψ : ℝ → ℝ}

private theorem deriv_data (hΨ : ContDiff ℝ 2 Ψ) : (∀ y, HasDerivAt Ψ (deriv Ψ y) y) ∧ (∀ y, HasDerivAt (deriv Ψ) (deriv (deriv Ψ) y) y) ∧ Continuous (deriv (deriv Ψ)) := by
  have h1 : ContDiff ℝ 1 (deriv Ψ) := (contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using hΨ) |>.2.2
  exact ⟨fun y => (hΨ.differentiable (by simp) y).hasDerivAt, fun y => (h1.differentiable (by simp) y).hasDerivAt, h1.continuous_deriv le_rfl⟩

/-- The gradient of `Z Ψ(W/Z)`. -/
private theorem grad_comp (d : ∀ y, HasDerivAt Ψ (deriv Ψ y) y) (hW : HasFDerivAt (W t) (form fun x => W₁ x t k) k) (hZ : HasFDerivAt (Z t) (form fun x => Z₁ x t k) k)
    (h0 : Z t k ≠ 0) : HasFDerivAt (fun k => Z t k * Ψ (ratio W Z t k))
      (form fun x => Z₁ x t k * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W₁ x t k * deriv Ψ (ratio W Z t k)) k := by
  have h := hZ.mul ((d (ratio W Z t k)).comp_hasFDerivAt k (hasFDerivAt_ratio hW hZ h0))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, form_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ratio₁, Function.comp_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

omit [Fintype X] in
/-- The derivative of `Z Ψ(W/Z)` in the time. -/
private theorem time_comp (d : ∀ y, HasDerivAt Ψ (deriv Ψ y) y) {W' Z' : ℝ} (hW : HasDerivAt (fun t => W t k) W' t) (hZ : HasDerivAt (fun t => Z t k) Z' t) (h0 : Z t k ≠ 0) :
    HasDerivAt (fun t => Z t k * Ψ (ratio W Z t k)) (Z' * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W' * deriv Ψ (ratio W Z t k)) t := by
  have h1 : HasDerivAt (fun t => ratio W Z t k) ((W' * Z t k - W t k * Z') / Z t k ^ 2) t := hW.fun_div hZ h0
  have h := hZ.fun_mul ((d (ratio W Z t k)).comp t h1)
  refine h.congr_deriv ?_
  simp only [ratio, Function.comp_apply]
  field_simp
  ring

/-- The Hessian of `Z Ψ(W/Z)`. -/
private theorem hess_comp (d : ∀ y, HasDerivAt Ψ (deriv Ψ y) y) (d' : ∀ y, HasDerivAt (deriv Ψ) (deriv (deriv Ψ) y) y) {W₂ Z₂ : X → ℝ} {x : X}
    (hW : HasFDerivAt (W t) (form fun x => W₁ x t k) k) (hZ : HasFDerivAt (Z t) (form fun x => Z₁ x t k) k) (hW₁ : HasFDerivAt (W₁ x t) (form W₂) k)
    (hZ₁ : HasFDerivAt (Z₁ x t) (form Z₂) k) (h0 : Z t k ≠ 0) :
    HasFDerivAt (fun k => Z₁ x t k * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W₁ x t k * deriv Ψ (ratio W Z t k))
      (form fun y => Z₂ y * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W₂ y * deriv Ψ (ratio W Z t k) +
        Z t k * (deriv (deriv Ψ) (ratio W Z t k) * (ratio₁ W Z W₁ Z₁ x t k * ratio₁ W Z W₁ Z₁ y t k))) k := by
  have hr := hasFDerivAt_ratio (W₁ := W₁) (Z₁ := Z₁) hW hZ h0
  have h1 := (d (ratio W Z t k)).comp_hasFDerivAt k hr
  have h2 := (d' (ratio W Z t k)).comp_hasFDerivAt k hr
  have h := (hZ₁.mul (h1.sub (hr.mul h2))).add (hW₁.mul h2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, form_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Function.comp_apply,
    Pi.sub_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : W₁ x t k = Z t k * ratio₁ W Z W₁ Z₁ x t k + ratio W Z t k * Z₁ x t k := by
    simp only [ratio₁]
    field_simp
    ring
  rw [e]
  ring

end Calculus

/-! ### The derivative of the mean -/

variable {A : ℝ → Matrix X X ℝ} {K : Set ℝ} {W Z : ℝ → (X → ℝ) → ℝ} {W₁ Z₁ : X → ℝ → (X → ℝ) → ℝ} {W₂ Z₂ : X → X → ℝ → (X → ℝ) → ℝ} {c : ℝ}

theorem small_ratio (hW : IsHeat A K W W₁ W₂) (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) : Small K (ratio W Z) :=
  (hW.s₀.mul (Small.const c⁻¹)).of_le fun t ht k => by
    rw [ratio, abs_div, abs_mul, div_eq_mul_inv, abs_of_pos (inv_pos.2 hc), abs_of_pos (hc.trans_le (hcZ t ht k))]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hc.trans_le (hcZ t ht k)) hc).2 (hcZ t ht k)) (abs_nonneg _)

theorem small_inv (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) : Small K fun t k => (Z t k)⁻¹ :=
  (Small.const c⁻¹).of_le fun t ht k => by
    rw [abs_of_pos (inv_pos.2 (hc.trans_le (hcZ t ht k))), abs_of_pos (inv_pos.2 hc)]
    exact (inv_le_inv₀ (hc.trans_le (hcZ t ht k)) hc).2 (hcZ t ht k)

theorem continuousOn_ratio (hW : IsHeat A K W W₁ W₂) (hZ : IsHeat A K Z Z₁ Z₂) (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) :
    ContinuousOn (Function.uncurry (ratio W Z)) (K ×ˢ univ) := hW.c₀.div hZ.c₀ fun p hp => (hc.trans_le (hcZ p.1 hp.1 p.2)).ne'

theorem small_ratio₁ (hW : IsHeat A K W W₁ W₂) (hZ : IsHeat A K Z Z₁ Z₂) (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) (x : X) : Small K (ratio₁ W Z W₁ Z₁ x) :=
  ((hW.s₁ x).sub ((small_ratio hW hc hcZ).mul (hZ.s₁ x))).mul (small_inv hc hcZ)

theorem continuousOn_ratio₁ (hW : IsHeat A K W W₁ W₂) (hZ : IsHeat A K Z Z₁ Z₂) (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) (x : X) :
    ContinuousOn (Function.uncurry (ratio₁ W Z W₁ Z₁ x)) (K ×ˢ univ) :=
  ((hW.c₁ x).sub ((continuousOn_ratio hW hZ hc hcZ).mul (hZ.c₁ x))).div hZ.c₀ fun p hp => (hc.trans_le (hcZ p.1 hp.1 p.2)).ne'

/-- `A_t` as a function of `(t,k)`: continuous and bounded. -/
private theorem matrix_data (hA : ∀ x y, ContinuousOn (fun t => A t x y) K) (hK : IsCompact K) (x y : X) :
    ContinuousOn (fun p : ℝ × (X → ℝ) => A p.1 x y) (K ×ˢ univ) ∧ Small K fun t (_ : X → ℝ) => A t x y := by
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (hA x y)
  exact ⟨(hA x y).comp continuousOn_fst fun p hp => hp.1, Small.bdd ha⟩

/-- A continuous function of polynomial growth of the quotient, times `Z`. -/
theorem weighted_data (hW : IsHeat A K W W₁ W₂) (hZ : IsHeat A K Z Z₁ Z₂) (hc : 0 < c) (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hp : ∃ (C : ℝ) (p : ℕ), ∀ x, |Ψ x| ≤ C * (1 + |x|) ^ p) :
    ContinuousOn (Function.uncurry fun t k => Ψ (ratio W Z t k)) (K ×ˢ univ) ∧ Small K fun t k => Ψ (ratio W Z t k) := by
  obtain ⟨C, p, hp⟩ := hp
  exact ⟨hΨ.comp_continuousOn (continuousOn_ratio hW hZ hc hcZ), (small_ratio hW hc hcZ).poly hp⟩

theorem growth_data {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hp : ∃ (C : ℝ) (p : ℕ), ∀ x, |deriv (deriv Ψ) x| ≤ C * (1 + |x|) ^ p) :
    Continuous (deriv (deriv Ψ)) ∧ (Continuous (deriv Ψ) ∧ ∃ (C : ℝ) (p : ℕ), ∀ x, |deriv Ψ x| ≤ C * (1 + |x|) ^ p) ∧ ∃ (C : ℝ) (p : ℕ), ∀ x, |Ψ x| ≤ C * (1 + |x|) ^ p := by
  obtain ⟨d, d', cΨ⟩ := deriv_data hΨ
  obtain ⟨C, p, hp⟩ := hp
  obtain ⟨C₁, h₁⟩ := poly_of_deriv (fun y => (d' y).differentiableAt) hp
  obtain ⟨C₀, h₀⟩ := poly_of_deriv (fun y => (d y).differentiableAt) h₁
  exact ⟨cΨ, ⟨continuous_iff_continuousAt.2 fun y => (d' y).continuousAt, C₁, _, h₁⟩, C₀, _, h₀⟩

private theorem integral_combine (a : Matrix X X ℝ) {f : (X → ℝ) → ℝ} {H : X → X → (X → ℝ) → ℝ} (hf : Integrable f (stdG X)) (hH : ∀ x y, Integrable (H x y) (stdG X)) :
    ∫ w, f w ∂stdG X + ∑ x, ∑ y, -a x y * ∫ w, H x y w ∂stdG X = ∫ w, (f w + ∑ x, ∑ y, -a x y * H x y w) ∂stdG X := by
  have h1 (x : X) : Integrable (fun w => ∑ y, -a x y * H x y w) (stdG X) := integrable_finsetSum _ fun y _ => (hH x y).const_mul _
  rw [integral_add hf (integrable_finsetSum _ fun x _ => h1 x), integral_finsetSum _ fun x _ => h1 x]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hH x y).const_mul _]
  exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm

/-- **The derivative of the mean of `Z Ψ(W/Z)`.** -/
theorem hasDerivAt_ratio [DecidableEq X] (hA : ∀ x y, ContinuousOn (fun t => A t x y) K) (hK : IsCompact K) (hW : IsHeat A K W W₁ W₂) (hZ : IsHeat A K Z Z₁ Z₂) (hc : 0 < c)
    (hcZ : ∀ t ∈ K, ∀ k, c ≤ Z t k) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hp : ∃ (C : ℝ) (p : ℕ), ∀ x, |deriv (deriv Ψ) x| ≤ C * (1 + |x|) ^ p)
    {J : Set ℝ} (hJ : IsOpen J) (hJK : J ⊆ K) {B B' : ℝ → Matrix X X ℝ} (hB : ∀ t ∈ J, ∀ x y, HasDerivAt (fun t => B t x y) (B' t x y) t) {M M' : ℝ} (bB : MatBdd J B M)
    (bB' : MatBdd J B' M') (hBA : ∀ t ∈ J, B' t * (B t)ᵀ = -A t) (h : X → ℝ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun t => ∫ w, Z t (h + B t *ᵥ w) * Ψ (ratio W Z t (h + B t *ᵥ w)) ∂stdG X) (-∫ w, flux A Ψ W Z W₁ Z₁ t (h + B t *ᵥ w) ∂stdG X) t := by
  obtain ⟨d, d', -⟩ := deriv_data hΨ
  obtain ⟨c2, ⟨c1, p1⟩, p0⟩ := growth_data hΨ hp
  have hn (t : ℝ) (ht : t ∈ J) (k : X → ℝ) : Z t k ≠ 0 := (hc.trans_le (hcZ t (hJK ht) k)).ne'
  have hJp : J ×ˢ (univ : Set (X → ℝ)) ⊆ K ×ˢ univ := prod_mono hJK subset_rfl
  have w0 := weighted_data hW hZ hc hcZ hΨ.continuous p0
  have w1 := weighted_data hW hZ hc hcZ c1 p1
  have w2 := weighted_data hW hZ hc hcZ c2 hp
  have cr := continuousOn_ratio hW hZ hc hcZ
  have sr := small_ratio hW hc hcZ
  have cr₁ := continuousOn_ratio₁ hW hZ hc hcZ
  have sr₁ := small_ratio₁ hW hZ hc hcZ
  -- the factor `Ψ(f) - f Ψ'(f)`
  have ca : ContinuousOn (Function.uncurry fun t k => Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) (K ×ˢ univ) := w0.1.sub (cr.mul w1.1)
  have sa : Small K fun t k => Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k) := w0.2.sub (sr.mul w1.2)
  -- the time derivatives of the two solutions
  have cL {V : ℝ → (X → ℝ) → ℝ} {V₁ : X → ℝ → (X → ℝ) → ℝ} {V₂ : X → X → ℝ → (X → ℝ) → ℝ} (hV : IsHeat A K V V₁ V₂) :
      ContinuousOn (Function.uncurry fun t k => ∑ x, ∑ y, A t x y * V₂ x y t k) (K ×ˢ univ) :=
    continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ => (matrix_data hA hK x y).1.mul (hV.c₂ x y)
  have sL {V : ℝ → (X → ℝ) → ℝ} {V₁ : X → ℝ → (X → ℝ) → ℝ} {V₂ : X → X → ℝ → (X → ℝ) → ℝ} (hV : IsHeat A K V V₁ V₂) : Small K fun t k => ∑ x, ∑ y, A t x y * V₂ x y t k :=
    Small.sum _ fun x _ => Small.sum _ fun y _ => (matrix_data hA hK x y).2.mul (hV.s₂ x y)
  have cH (x y : X) : ContinuousOn (Function.uncurry fun t k => Z₂ x y t k * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W₂ x y t k * deriv Ψ (ratio W Z t k) +
      Z t k * (deriv (deriv Ψ) (ratio W Z t k) * (ratio₁ W Z W₁ Z₁ x t k * ratio₁ W Z W₁ Z₁ y t k))) (K ×ˢ univ) :=
    (((hZ.c₂ x y).mul ca).add ((hW.c₂ x y).mul w1.1)).add (hZ.c₀.mul (w2.1.mul ((cr₁ x).mul (cr₁ y))))
  have sH (x y : X) : Small K fun t k => Z₂ x y t k * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) + W₂ x y t k * deriv Ψ (ratio W Z t k) +
      Z t k * (deriv (deriv Ψ) (ratio W Z t k) * (ratio₁ W Z W₁ Z₁ x t k * ratio₁ W Z W₁ Z₁ y t k)) :=
    (((hZ.s₂ x y).mul sa).add ((hW.s₂ x y).mul w1.2)).add (hZ.s₀.mul (w2.2.mul ((sr₁ x).mul (sr₁ y))))
  have cT : ContinuousOn (Function.uncurry fun t k => (∑ x, ∑ y, A t x y * Z₂ x y t k) * (Ψ (ratio W Z t k) - ratio W Z t k * deriv Ψ (ratio W Z t k)) +
      (∑ x, ∑ y, A t x y * W₂ x y t k) * deriv Ψ (ratio W Z t k)) (K ×ˢ univ) := ((cL hZ).mul ca).add ((cL hW).mul w1.1)
  have sT := ((sL hZ).mul sa).add ((sL hW).mul w1.2)
  have slice {v : ℝ → (X → ℝ) → ℝ} (hv : ContinuousOn (Function.uncurry v) (K ×ˢ univ)) (t : ℝ) (ht : t ∈ J) : Continuous (v t) :=
    continuousOn_univ.1 (hv.comp (f := fun k : X → ℝ => (t, k)) (by fun_prop) fun k _ => ⟨hJK ht, mem_univ _⟩)
  have hD := hasDerivAt_mean hJ (fun t ht k => time_comp d (hW.dt t (hJK ht) k) (hZ.dt t (hJK ht) k) (hn t ht k))
    (fun t ht k => grad_comp d (hW.d₁ t (hJK ht) k) (hZ.d₁ t (hJK ht) k) (hn t ht k))
    (fun x t ht k => hess_comp d d' (hW.d₁ t (hJK ht) k) (hZ.d₁ t (hJK ht) k) (hW.d₂ x t (hJK ht) k) (hZ.d₂ x t (hJK ht) k) (hn t ht k))
    (cT.mono hJp) (fun x => (((hZ.c₁ x).mul ca).add ((hW.c₁ x).mul w1.1)).mono hJp) (fun x y t ht => slice (cH x y) t ht)
    ((hZ.s₀.mul w0.2).mono hJK) (sT.mono hJK) (fun x => (((hZ.s₁ x).mul sa).add ((hW.s₁ x).mul w1.2)).mono hJK) (fun x y => (sH x y).mono hJK) hB bB bB' h ht
  refine hD.congr_deriv ?_
  have iT := (sT.mono hJK).integrable_shift bB ht (slice cT t ht).measurable h
  have iH (x y : X) := ((sH x y).mono hJK).integrable_shift bB ht (slice (cH x y) t ht).measurable h
  simp only [hBA t ht, Matrix.neg_apply]
  refine (integral_combine (A t) iT iH).trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [flux, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end Phi44Eps.Proofs.Scale
