module

public import Phi44Eps.Statements.Foundations.FndB.HeatBathIsing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One step of the heat-bath dynamics

Paper `paper/phi44eps.tex`, lines 9342 and 9376–9383. `resample b J h x f` is the function `f` of the configuration after the spin at `x` has been replaced by a sample from its
conditional law. The generator is `∑ₓ (resample x - 1)` (`isingRate_mulVec`). The conditional probability `plusProb` lies in `[0,1]`, it does not depend on the spin at `x`, it
increases with the other spins if the bonds are nonnegative, and a flip at `z` changes it by at most `b J(x,z)`.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

/-! ### The hyperbolic tangent -/

private theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [he] at h
  convert h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]
  ring

theorem continuous_tanh : Continuous Real.tanh := continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

theorem tanh_mono : Monotone Real.tanh :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_tanh x).differentiableAt) fun x => by rw [(hasDerivAt_tanh x).deriv]; positivity

theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh) (f' := fun x => 1 / Real.cosh x ^ 2) (C := 1) (s := Set.univ)
    (fun z _ => (hasDerivAt_tanh z).hasDerivWithinAt) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · simpa using h
  · rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    exact one_le_pow₀ (Real.one_le_cosh z)

/-- `(1 + tanh a)/2 = e^a / (e^a + e^{-a})`. -/
theorem half_one_add_tanh (a : ℝ) : (1 + Real.tanh a) / 2 * (Real.exp a + Real.exp (-a)) = Real.exp a := by
  have hc := (Real.cosh_pos a).ne'
  have h1 : Real.exp a + Real.exp (-a) = 2 * Real.cosh a := by rw [Real.cosh_eq]; ring
  have h2 : Real.exp a = Real.cosh a + Real.sinh a := (Real.cosh_add_sinh a).symm
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem tanh_mem (a : ℝ) : -1 ≤ Real.tanh a ∧ Real.tanh a ≤ 1 := by
  have h := half_one_add_tanh a
  have h1 := Real.exp_pos a
  have h2 := Real.exp_pos (-a)
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

/-! ### The spins -/

variable {X : Type*} [DecidableEq X]

/-- The value `± √b` of a spin. -/
def spinValue (b : ℝ) (s : Bool) : ℝ := if s then √b else -√b

omit [DecidableEq X] in
theorem spinField_apply (b : ℝ) (σ : X → Bool) (x : X) : spinField b σ x = spinValue b (σ x) := rfl

theorem spinField_update (b : ℝ) (σ : X → Bool) (x : X) (s : Bool) : spinField b (Function.update σ x s) = Function.update (spinField b σ) x (spinValue b s) := by
  funext y
  rcases eq_or_ne y x with rfl | hy
  · simp [spinField_apply]
  · simp [spinField_apply, hy]

theorem abs_spinValue (b : ℝ) (s : Bool) : |spinValue b s| = √b := by
  cases s <;> simp [spinValue]

theorem spinValue_mono (b : ℝ) : Monotone (spinValue b) := by
  intro s t hst
  have := Real.sqrt_nonneg b
  cases s <;> cases t
  · exact le_rfl
  · simp only [spinValue, ite_true, Bool.false_eq_true, ite_false]
    linarith
  · exact absurd hst (by decide)
  · exact le_rfl

omit [DecidableEq X] in
theorem spinField_mono (b : ℝ) : Monotone (spinField b : (X → Bool) → X → ℝ) := fun _ _ h x => spinValue_mono b (h x)

omit [DecidableEq X] in
theorem spinField_injective {b : ℝ} (hb : 0 < b) : Function.Injective (spinField b : (X → Bool) → X → ℝ) := by
  intro σ τ h
  funext x
  have hx := congrFun h x
  have hs := Real.sqrt_pos.2 hb
  rw [spinField_apply, spinField_apply] at hx
  cases hσ : σ x <;> cases hτ : τ x <;> simp only [hσ, hτ, spinValue] at hx <;> first | rfl | (simp at hx; linarith)

variable [Fintype X]

theorem mulVec_update (A : Matrix X X ℝ) (v : X → ℝ) (x z : X) (s : ℝ) : (A *ᵥ Function.update v z s) x = (A *ᵥ Function.update v z 0) x + A x z * s := by
  have h : Function.update v z s = Function.update v z 0 + Pi.single z s := by
    funext y
    rcases eq_or_ne y z with rfl | hy
    · simp
    · simp [hy]
  rw [h, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single]
  simp

omit [Fintype X] in
theorem bondMatrix_self (J : Matrix X X ℝ) (x : X) : bondMatrix J x x = 0 := by simp [bondMatrix]

omit [Fintype X] in
theorem bondMatrix_of_ne (J : Matrix X X ℝ) {x y : X} (h : x ≠ y) : bondMatrix J x y = J x y := by simp [bondMatrix, h]

omit [Fintype X] in
theorem bondMatrix_nonneg {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x y : X) : 0 ≤ bondMatrix J x y := by
  rcases eq_or_ne x y with rfl | h
  · rw [bondMatrix_self]
  · rw [bondMatrix_of_ne J h]
    exact hJ.2 x y h

omit [Fintype X] in
theorem bondMatrix_symm {J : Matrix X X ℝ} (hJ : J.IsSymm) (x y : X) : bondMatrix J x y = bondMatrix J y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [bondMatrix_of_ne J h, bondMatrix_of_ne J h.symm, hJ.apply]

/-! ### The conditional probability -/

variable (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ)

theorem plusProb_nonneg (x : X) (σ : X → Bool) : 0 ≤ plusProb b J h x σ := by
  have := (tanh_mem (√b * ((bondMatrix J *ᵥ spinField b σ) x + h x))).1
  rw [plusProb]
  linarith

theorem plusProb_le_one (x : X) (σ : X → Bool) : plusProb b J h x σ ≤ 1 := by
  have := (tanh_mem (√b * ((bondMatrix J *ᵥ spinField b σ) x + h x))).2
  rw [plusProb]
  linarith

/-- The conditional probability does not depend on the spin itself. -/
theorem plusProb_update_self (x : X) (σ : X → Bool) (s : Bool) : plusProb b J h x (Function.update σ x s) = plusProb b J h x σ := by
  have hu : (bondMatrix J *ᵥ spinField b (Function.update σ x s)) x = (bondMatrix J *ᵥ spinField b σ) x := by
    rw [spinField_update, mulVec_update, bondMatrix_self, zero_mul, add_zero]
    conv_rhs => rw [← Function.update_eq_self x (spinField b σ), mulVec_update, bondMatrix_self, zero_mul, add_zero]
  rw [plusProb, plusProb, hu]

variable {b J}

theorem plusProb_mono (hJ : IsFerromagnetic J) (x : X) : Monotone (plusProb b J h x) := by
  intro σ τ hστ
  rw [plusProb, plusProb]
  have h1 : (bondMatrix J *ᵥ spinField b σ) x ≤ (bondMatrix J *ᵥ spinField b τ) x :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (spinField_mono b hστ y) (bondMatrix_nonneg hJ x y)
  have h2 := tanh_mono (mul_le_mul_of_nonneg_left (add_le_add_left h1 (h x)) (Real.sqrt_nonneg b))
  linarith

/-- A flip of the spin at `z` changes the conditional probability at `x` by at most `b J(x,z)` (line 9377). -/
theorem abs_plusProb_flip_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (x z : X) (σ : X → Bool) :
    |plusProb b J h x (Function.update σ z true) - plusProb b J h x (Function.update σ z false)| ≤ b * bondMatrix J x z := by
  have hs := Real.mul_self_sqrt hb
  rw [plusProb, plusProb, spinField_update, spinField_update, mulVec_update, mulVec_update _ _ _ _ (spinValue b false)]
  set A := (bondMatrix J *ᵥ Function.update (spinField b σ) z 0) x
  have h1 := abs_tanh_sub_le (√b * (A + bondMatrix J x z * spinValue b true + h x)) (√b * (A + bondMatrix J x z * spinValue b false + h x))
  have h2 : √b * (A + bondMatrix J x z * spinValue b true + h x) - √b * (A + bondMatrix J x z * spinValue b false + h x) = 2 * (b * bondMatrix J x z) := by
    simp only [spinValue, ite_true, Bool.false_eq_true, ite_false]
    linear_combination 2 * bondMatrix J x z * hs
  rw [h2, abs_of_nonneg (mul_nonneg two_pos.le (mul_nonneg hb (bondMatrix_nonneg hJ x z)))] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ### The resampling of one spin -/

variable (b J)

/-- The mean of `f` after the spin at `x` is replaced by a sample from its conditional law. -/
def resample (x : X) (f : (X → Bool) → ℝ) (σ : X → Bool) : ℝ :=
  plusProb b J h x σ * f (Function.update σ x true) + (1 - plusProb b J h x σ) * f (Function.update σ x false)

theorem resample_update (x : X) (f : (X → Bool) → ℝ) (σ : X → Bool) (s : Bool) : resample b J h x f (Function.update σ x s) = resample b J h x f σ := by
  simp only [resample, plusProb_update_self, Function.update_idem]

/-- The generator is `∑ₓ (resample x - 1)` (line 9342). -/
theorem isingRate_mulVec (f : (X → Bool) → ℝ) (σ : X → Bool) : (isingRate b J h *ᵥ f) σ = ∑ x, (resample b J h x f σ - f σ) := by
  simp only [Matrix.mulVec, dotProduct, isingRate, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_mul, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    resample]

/-- The semigroup applied to a function of the configuration. -/
theorem isingMean_eq (t : ℝ) (F : (X → ℝ) → ℝ) : isingMean b J h t F = isingHeatBath b J h t *ᵥ fun σ => F (spinField b σ) := rfl

/-- A function that does not depend on the spin at `x` is not changed. -/
theorem resample_of_forall (x : X) {f : (X → Bool) → ℝ} (hf : ∀ σ s, f (Function.update σ x s) = f σ) : resample b J h x f = f := by
  funext σ
  rw [resample, hf, hf]
  ring

end Phi44Eps.Proofs.HeatBath
