module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import SigmaModel.Proofs.Bg.Gauss.Measure.ExponentialMoment
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Gaussian estimates for FailureBound

The covariance bound passes to coordinate restrictions. The joint exponential moment
gives a tail bound (L1585–L1589) and the polynomial weight is controlled by
Cauchy–Schwarz (L1670–L1675).
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SigmaModel.ExpFailure

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of squares of a finite set of coordinates. -/
@[expose] def coordEnergy (U : Finset ι) (z : ι → ℝ) : ℝ := ∑ i ∈ U, z i ^ 2

private theorem marginal (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (U : Finset ι) :
    Measure.map (fun z : ι → ℝ => WithLp.toLp 2 fun i : U => z i.val)
      (Bg.gaussianCoords 0 S) =
      multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val) := by
  let R : Matrix U ι ℝ := Matrix.of fun i j => if j = i.val then 1 else 0
  have hr (z : ι → ℝ) (i : U) : (R *ᵥ z) i = z i.val := by
    simp [R, mulVec, dotProduct, Finset.sum_ite_eq', ite_mul]
  have hRS : R * S * Rᵀ = S.submatrix Subtype.val Subtype.val := by
    ext i j
    simp [R, Matrix.mul_apply, Matrix.transpose_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq']
  let F := fun z : ι → ℝ => WithLp.toLp 2 fun i : U => z i.val
  have hF : Measurable F :=
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [Bg.gaussianCoords, Measure.map_map hF (WithLp.measurable_ofLp _ _)]
  have hmap := Bg.GaussianAffineImage.proof (0 : EuclideanSpace ℝ ι)
    (0 : EuclideanSpace ℝ U) S R hS
  simp only [zero_add, map_zero, hRS] at hmap
  change Measure.map (F ∘ WithLp.ofLp) (multivariateGaussian 0 S) = _
  rw [← hmap]
  congr 1
  funext z
  change WithLp.toLp 2 (fun i => z.ofLp i.val) = WithLp.toLp 2 (R *ᵥ z.ofLp)
  exact congrArg (WithLp.toLp 2) (funext fun i => (hr z.ofLp i).symm)

private theorem sub_covariance_le (S : Matrix ι ι ℝ) {C : ℝ}
    (hS : S.PosSemidef) (hupper : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z))
    (U : Finset ι) :
    ∀ z, z ⬝ᵥ (S.submatrix (fun i : U => i.val) Subtype.val *ᵥ z) ≤ C * (z ⬝ᵥ z) := by
  have hQ : (C • (1 : Matrix ι ι ℝ) - S).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨
      ((Matrix.isHermitian_one).smul (IsSelfAdjoint.all C)).sub hS.isHermitian, fun z => ?_⟩
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hupper z
  have h := hQ.submatrix (fun i : U => i.val)
  have he : (C • (1 : Matrix ι ι ℝ) - S).submatrix (fun i : U => i.val)
      (fun i : U => i.val) =
        C • (1 : Matrix U U ℝ) - S.submatrix (fun i : U => i.val) (fun i : U => i.val) := by
    ext i j
    simp [Matrix.one_apply]
  rw [he] at h
  intro z
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using h.dotProduct_mulVec_nonneg z

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_sq_marginal (U : Finset ι) (z : ι → ℝ) :
    ‖(WithLp.toLp 2 (fun i : U => z i.val) : EuclideanSpace ℝ U)‖ ^ 2 =
      coordEnergy U z := by
  rw [EuclideanSpace.real_norm_sq_eq, coordEnergy]
  exact (Finset.sum_subtype U (fun _ => Iff.rfl) (fun i => z i ^ 2)).symm

private theorem lintegral_marginal (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (U : Finset ι) (f : EuclideanSpace ℝ U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (WithLp.toLp 2 fun i : U => z i.val) ∂Bg.gaussianCoords 0 S) =
      ∫⁻ w, f w ∂multivariateGaussian 0 (S.submatrix (fun i : U => i.val) Subtype.val) := by
  rw [← marginal S hS U]
  exact (lintegral_map hf ((WithLp.measurable_toLp _ _).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _))).symm

private theorem exp_moment_le (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (haC : 4 * a * C ≤ 1)
    (hupper : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z)) (U : Finset ι) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (a * coordEnergy U z)) ∂Bg.gaussianCoords 0 S) ≤
      ENNReal.ofReal (Real.exp U.card) := by
  have hm := Bg.GaussianExponentialMoment.proof (S.submatrix (fun i : U => i.val)
    (fun i : U => i.val)) C a (hS.submatrix _) hC ha haC (sub_covariance_le S hS hupper U)
  let f := fun w : EuclideanSpace ℝ U => ENNReal.ofReal (Real.exp (a * ‖w‖ ^ 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  calc
    _ = ∫⁻ w, f w ∂multivariateGaussian 0 (S.submatrix (fun i : U => i.val) Subtype.val) := by
      rw [← lintegral_marginal S hS U f hf]
      simp only [f, norm_sq_marginal]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((Fintype.card U : ℝ) / 2)) := by
      dsimp [f]
      rw [← ofReal_integral_eq_lintegral_ofReal hm.1
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hm.2.1
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp, Fintype.card_coe]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      nlinarith [mul_nonneg (show 0 ≤ (U.card : ℝ) by positivity)
        (show 0 ≤ 1 - Real.log 2 by linarith)]

theorem event_tail (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (haC : 4 * a * C ≤ 1)
    (hupper : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z)) (U : Finset ι)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) (t : ℝ)
    (ht : ∀ z ∈ A, t ≤ coordEnergy U z) :
    Bg.gaussianCoords 0 S A ≤ ENNReal.ofReal (Real.exp (U.card - a * t)) := by
  let ν := Bg.gaussianCoords 0 S
  let f := fun z => ENNReal.ofReal (Real.exp (a * coordEnergy U z))
  have hf : Measurable f := by dsimp [f, coordEnergy]; fun_prop
  have hbound : ∀ z, A.indicator (fun _ => (1 : ENNReal)) z ≤
      ENNReal.ofReal (Real.exp (-a * t)) * f z := by
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      dsimp [f]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (ht z hz) ha]
    · simp [Set.indicator_of_notMem hz]
  calc
    ν A = ∫⁻ z, A.indicator (fun _ => (1 : ENNReal)) z ∂ν := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-a * t)) * f z ∂ν := lintegral_mono hbound
    _ ≤ _ := by
      rw [lintegral_const_mul _ hf, sub_eq_add_neg, add_comm, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ← neg_mul]
      exact mul_le_mul_right (exp_moment_le S hS C a hC ha haC hupper U) _

/-- A polynomial of the coordinate energy has a polynomial moment. -/
theorem energy_moment (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (C : ℝ) (_hC : 0 ≤ C) (hdiag : ∀ i, S i i ≤ C) (e : ℕ) (D : ℝ)
    (_hD : 0 < D)
    (hpoly : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ),
      A.PosSemidef → (∀ i, A i i ≤ C) →
      Integrable (fun x : EuclideanSpace ℝ κ => (1 + ‖x‖) ^ (4 * e))
        (multivariateGaussian 0 A) ∧
      (∫ x : EuclideanSpace ℝ κ, (1 + ‖x‖) ^ (4 * e)
        ∂multivariateGaussian 0 A) ≤ D * (1 + (Fintype.card κ : ℝ)) ^ (4 * e) *
          (1 + Real.sqrt C) ^ (4 * e))
    (U : Finset ι) :
    (∫⁻ z, ENNReal.ofReal ((1 + coordEnergy U z) ^ (2 * e)) ∂Bg.gaussianCoords 0 S) ≤
      ENNReal.ofReal (D * (1 + (U.card : ℝ)) ^ (4 * e) *
        (1 + Real.sqrt C) ^ (4 * e)) := by
  let A := S.submatrix (fun i : U => i.val) (fun i : U => i.val)
  have hm := hpoly A (hS.submatrix _) fun i => hdiag i.val
  let f := fun x : EuclideanSpace ℝ U => ENNReal.ofReal ((1 + ‖x‖) ^ (4 * e))
  have hf : Measurable f := by dsimp [f]; fun_prop
  calc
    _ ≤ ∫⁻ z, f (WithLp.toLp 2 fun i : U => z i.val) ∂Bg.gaussianCoords 0 S := by
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      rw [← norm_sq_marginal]
      have hh : 1 + ‖(WithLp.toLp 2 (fun i : U => z i.val) : EuclideanSpace ℝ U)‖ ^ 2 ≤
          (1 + ‖(WithLp.toLp 2 (fun i : U => z i.val) : EuclideanSpace ℝ U)‖) ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : U => z i.val) : EuclideanSpace ℝ U)]
      calc
        _ ≤ ((1 + ‖(WithLp.toLp 2 (fun i : U => z i.val) : EuclideanSpace ℝ U)‖) ^ 2) ^
            (2 * e) := pow_le_pow_left₀ (by positivity) hh _
        _ = _ := by rw [← pow_mul]; congr 1; omega
    _ ≤ _ := by
      rw [lintegral_marginal S hS U f hf]
      dsimp [f]
      rw [← ofReal_integral_eq_lintegral_ofReal hm.1
        (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hm.2)

/-- Cauchy–Schwarz for a nonnegative weight on a measurable event. -/
theorem weighted_event {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A) (f : Ω → ℝ) (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hm : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂ν) ≤ ENNReal.ofReal C)
    (hp : ν A ≤ ENNReal.ofReal P) :
    (∫⁻ z in A, ENNReal.ofReal (f z) ∂ν) ≤ ENNReal.ofReal (Real.sqrt P * Real.sqrt C) := by
  let g := A.indicator (fun _ => (1 : ℝ≥0∞))
  let h := fun z => ENNReal.ofReal (f z)
  have hg : Measurable g := measurable_const.indicator hA
  have hh : Measurable h := hf.ennreal_ofReal
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hg.aemeasurable hh.aemeasurable
  have hgg : (fun z => g z ^ (2 : ℝ)) = g := by
    funext z
    by_cases hz : z ∈ A <;> simp [g, hz]
  have hhh : (fun z => h z ^ (2 : ℝ)) = fun z => ENNReal.ofReal (f z ^ 2) := by
    funext z
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (hf₀ z)]
  have hgint : (∫⁻ z, g z ∂ν) = ν A := by
    dsimp [g]
    rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hgh : g * h = A.indicator h := by
    funext z
    by_cases hz : z ∈ A <;> simp [g, hz]
  rw [hgh, lintegral_indicator hA, hgg, hhh, hgint] at hle
  refine hle.trans ?_
  calc
    _ ≤ ENNReal.ofReal P ^ (1 / (2 : ℝ)) * ENNReal.ofReal C ^ (1 / (2 : ℝ)) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hp (by norm_num)) (ENNReal.rpow_le_rpow hm (by norm_num))
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hP (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end

end SigmaModel.ExpFailure


