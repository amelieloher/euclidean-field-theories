module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The derivatives of the energy of the spins

Paper `paper/phi44eps.tex`, lines 5673 and 5867. The energy is `U(φ) = (g/4) ∑ φ⁴ - ½⟨φ,Jφ⟩ - ⟨h,φ⟩ + const` with a symmetric matrix `J`.

* `spinGradient_spinEnergy`: `∂U(φ) = g φ³ - Jφ - h`;
* `spinHessian_spinEnergy`: `∂²U(φ) = 3g φ² - J`;
* `spinEnergy_semiconvex`: `∂²U ≥ -∑|J|`;
* `spinEnergy_growth_gradient`: `∂U` is bounded by a polynomial of degree three.
-/

public section

open scoped ENNReal Matrix ContDiff

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

theorem contDiff_spinEnergy (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {n : ℕ∞ω} : ContDiff ℝ n (spinEnergy g b J h) := by
  unfold spinEnergy ferroExponent
  fun_prop

/-- For a symmetric matrix the derivative of `½⟨φ,Jφ⟩` is `⟨Jφ,·⟩`. -/
private theorem sum_sum_symm {J : Matrix X X ℝ} (hJ : J.IsSymm) (φ v : X → ℝ) :
    ∑ x, ∑ y, (J x y * φ x * v y + φ y * (J x y * v x)) = 2 * ∑ x, (J *ᵥ φ) x * v x := by
  have h1 : ∑ x, ∑ y, J x y * φ x * v y = ∑ x, (J *ᵥ φ) x * v x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by rw [hJ.apply]
  have h2 : ∑ x, ∑ y, φ y * (J x y * v x) = ∑ x, (J *ᵥ φ) x * v x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, two_mul]

omit [Fintype X] in
private theorem hasFDerivAt_coord (φ : X → ℝ) (x : X) :
    HasFDerivAt (fun ψ : X → ℝ => ψ x) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) φ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).hasFDerivAt

private theorem fderiv_spinEnergy (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h φ v : X → ℝ) :
    fderiv ℝ (spinEnergy g b J h) φ v = ∑ x, (g.toReal * φ x ^ 3 - (J *ᵥ φ) x - h x) * v x := by
  have hq := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => (hasFDerivAt_coord φ x).pow 4).const_mul (g.toReal / 4)
  have hJ' := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => HasFDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    ((hasFDerivAt_coord φ x).const_mul (J x y)).mul (hasFDerivAt_coord φ y)).mul_const (2⁻¹ : ℝ)
  have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => (hasFDerivAt_coord φ x).const_mul (h x)
  have H := (hq.sub (hJ'.add hh)).add_const (Real.log (ferroPartition g b J h).toReal)
  have e : spinEnergy g b J h = fun ψ => g.toReal / 4 * ∑ x, ψ x ^ 4 -
      ((∑ x, ∑ y, J x y * ψ x * ψ y) * 2⁻¹ + ∑ x, h x * ψ x) + Real.log (ferroPartition g b J h).toReal := by
    funext ψ
    simp only [spinEnergy, ferroExponent, div_eq_mul_inv]
  have H' := H.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun e))
  rw [H'.fderiv]
  simp only [sub_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
  rw [sum_sum_symm hJ, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

variable [DecidableEq X]

/-- `∂U(φ) = g φ³ - Jφ - h`. -/
theorem spinGradient_spinEnergy (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h φ : X → ℝ) (x : X) :
    spinGradient (spinEnergy g b J h) φ x = g.toReal * φ x ^ 3 - (J *ᵥ φ) x - h x := by
  rw [spinGradient, fderiv_spinEnergy g b hJ, Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero]) (by simp),
    Pi.single_eq_same, mul_one]

/-- `∂²U(φ) = 3g φ² - J`. -/
theorem spinHessian_spinEnergy (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h φ : X → ℝ) :
    spinHessian (spinEnergy g b J h) φ = Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) - J := by
  ext x y
  have e : (fun ψ => spinGradient (spinEnergy g b J h) ψ y) = fun ψ => g.toReal * ψ y ^ 3 - ∑ z, J y z * ψ z - h y := by
    funext ψ
    rw [spinGradient_spinEnergy g b hJ]
    rfl
  have H := ((((hasFDerivAt_coord φ y).pow 3).const_mul g.toReal).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun z _ => (hasFDerivAt_coord φ z).const_mul (J y z))).sub_const (h y)
  have H' := H.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun e))
  rw [spinHessian, H'.fderiv]
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Matrix.sub_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by rw [Pi.single_eq_of_ne hz, mul_zero]) (by simp), Pi.single_eq_same, mul_one, hJ.apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, Pi.single_eq_same]
    push_cast
    ring
  · rw [Matrix.diagonal_apply_ne _ hxy, Pi.single_eq_of_ne (Ne.symm hxy)]
    ring

omit [DecidableEq X] in
/-- A quadratic form is bounded by the sum of the entries. (As in `Foundations/DiffusionPath/ExistsUnique.lean`, where it is private.) -/
private theorem quadratic_le (M : Matrix X X ℝ) (d : X → ℝ) : d ⬝ᵥ (M *ᵥ d) ≤ (∑ i, ∑ j, |M i j|) * (d ⬝ᵥ d) := by
  have hs (i : X) : d i ^ 2 ≤ d ⬝ᵥ d := by
    rw [dotProduct, pow_two]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
  generalize d ⬝ᵥ d = q at hs ⊢
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 : |d i * d j| ≤ q := by
    rw [abs_mul]
    nlinarith only [hs i, hs j, sq_abs (d i), sq_abs (d j), sq_nonneg (|d i| - |d j|)]
  calc d i * (M i j * d j) = M i j * (d i * d j) := by ring
    _ ≤ |M i j| * |d i * d j| := (le_abs_self _).trans (abs_mul _ _).le
    _ ≤ |M i j| * q := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- `∂²U ≥ -∑|J|`: the quartic term is convex. -/
theorem spinEnergy_semiconvex (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) :
    HessianBoundedBelow (-(∑ x, ∑ y, |J x y|) • (1 : Matrix X X ℝ)) (spinEnergy g b J h) := by
  intro φ
  rw [spinHessian_spinEnergy g b hJ]
  set K := ∑ x, ∑ y, |J x y|
  have hD : (Matrix.diagonal fun x => 3 * g.toReal * φ x ^ 2).PosSemidef := Matrix.PosSemidef.diagonal fun x => by
    have := ENNReal.toReal_nonneg (a := g)
    change 0 ≤ 3 * g.toReal * φ x ^ 2
    positivity
  have hK : (K • (1 : Matrix X X ℝ) - J).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hJ.eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      exact sub_nonneg.mpr (quadratic_le J d)
  have e : Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) - J - -K • (1 : Matrix X X ℝ) =
      Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) + (K • (1 : Matrix X X ℝ) - J) := by
    rw [neg_smul]
    abel
  rw [e]
  exact hD.add hK

/-- `∂U` is bounded by a polynomial of degree three. -/
theorem spinEnergy_growth_gradient (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) :
    HasPolyGrowth (spinGradient (spinEnergy g b J h)) := by
  have hg := ENNReal.toReal_nonneg (a := g)
  set K := ∑ x, ∑ y, |J x y| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨g.toReal + K + ‖h‖, 3, fun φ => ?_⟩
  have hn := norm_nonneg φ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [spinGradient_spinEnergy g b hJ, Real.norm_eq_abs]
  have hφ : ∀ y, |φ y| ≤ ‖φ‖ := fun y => norm_le_pi_norm φ y
  have h1 : |g.toReal * φ x ^ 3| ≤ g.toReal * ‖φ‖ ^ 3 := by
    rw [abs_mul, abs_of_nonneg hg, abs_pow]
    gcongr
    exact hφ x
  have h2 : |(J *ᵥ φ) x| ≤ K * ‖φ‖ := by
    calc |(J *ᵥ φ) x| ≤ ∑ y, |J x y * φ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, |J x y| * ‖φ‖ := Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)
      _ = (∑ y, |J x y|) * ‖φ‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K * ‖φ‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun x => ∑ y, |J x y|) (fun _ _ => by positivity) (Finset.mem_univ x)) hn
  have h3 : |h x| ≤ ‖h‖ := norm_le_pi_norm h x
  have p1 : ‖φ‖ ^ 3 ≤ (1 + ‖φ‖) ^ 3 := by gcongr; linarith
  have p2 : ‖φ‖ ≤ (1 + ‖φ‖) ^ 3 := by nlinarith only [hn, pow_nonneg hn 2, pow_nonneg hn 3]
  have p3 : 1 ≤ (1 + ‖φ‖) ^ 3 := one_le_pow₀ (by linarith)
  calc |g.toReal * φ x ^ 3 - (J *ᵥ φ) x - h x| ≤ |g.toReal * φ x ^ 3| + |(J *ᵥ φ) x| + |h x| :=
        (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ g.toReal * ‖φ‖ ^ 3 + K * ‖φ‖ + ‖h‖ := by gcongr
    _ ≤ g.toReal * (1 + ‖φ‖) ^ 3 + K * (1 + ‖φ‖) ^ 3 + ‖h‖ * (1 + ‖φ‖) ^ 3 := by
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg h) p3
    _ = (g.toReal + K + ‖h‖) * (1 + ‖φ‖) ^ 3 := by ring

end Phi44Eps.Proofs
