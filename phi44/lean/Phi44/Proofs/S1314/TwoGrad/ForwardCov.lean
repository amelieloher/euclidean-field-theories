module

public import Phi44.Defs.S12.Forward
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform covariance bound for forward observations

The Gaussian noise in the composed observation at paper lines 3831–3835
has covariance at most twice the identity. This is the bound needed for
Gaussian Poincaré at line 5311.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs.TwoGrad

private theorem bind_map_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (f : α × β → γ) (hf : Measurable f) :
    μ.bind (fun x => ν.map fun y => f (x, y)) = (μ.prod ν).map f := by
  have hm : Measurable (fun x => ν.map fun y => f (x, y)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
    funext x
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro x
  exact Measure.map_apply (hf.comp measurable_prodMk_left) hs

section Gaussian

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private noncomputable def fieldGaussian (m : X → ℝ) (S : Matrix X X ℝ) :
    Measure (X → ℝ) :=
  (multivariateGaussian 0 S).map (fun x => m + WithLp.ofLp x)

private instance (m : X → ℝ) (S : Matrix X X ℝ) :
    IsProbabilityMeasure (fieldGaussian m S) := by
  unfold fieldGaussian
  infer_instance

private noncomputable def fieldChar (t x : X → ℝ) : ℂ :=
  Complex.exp ((↑(t ⬝ᵥ x) : ℂ) * Complex.I)

omit [DecidableEq X] in
private theorem measurable_fieldChar (t : X → ℝ) : Measurable (fieldChar t) := by
  unfold fieldChar dotProduct
  fun_prop

omit [DecidableEq X] in
private theorem norm_fieldChar (t x : X → ℝ) : ‖fieldChar t x‖ = 1 := by
  simp [fieldChar, Complex.norm_exp]

omit [DecidableEq X] in
private theorem fieldChar_add (t x y : X → ℝ) :
    fieldChar t (x + y) = fieldChar t x * fieldChar t y := by
  rw [fieldChar, dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

omit [DecidableEq X] in
private theorem charFun_map_toLp (μ : Measure (X → ℝ)) (t : EuclideanSpace ℝ X) :
    charFun (μ.map (WithLp.toLp 2)) t = ∫ x, fieldChar (WithLp.ofLp t) x ∂μ := by
  rw [charFun, integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop)]
  rfl

private theorem integral_fieldChar_gaussian (m t : X → ℝ) (S : Matrix X X ℝ)
    (hS : S.PosSemidef) :
    ∫ x, fieldChar t x ∂fieldGaussian m S =
      fieldChar t m * Complex.exp (-(↑(t ⬝ᵥ S *ᵥ t) : ℂ) / 2) := by
  rw [fieldGaussian, integral_map (by fun_prop) (measurable_fieldChar t).aestronglyMeasurable]
  simp_rw [fieldChar_add, integral_const_mul]
  congr 1
  have h := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ X)) hS (WithLp.toLp 2 t)
  change (∫ x, fieldChar (WithLp.ofLp (WithLp.toLp 2 t)) (WithLp.ofLp x) ∂_) = _
  have he (x : EuclideanSpace ℝ X) : fieldChar t (WithLp.ofLp x) =
      Complex.exp ((↑⟪x, WithLp.toLp 2 t⟫ : ℂ) * Complex.I) := by
    simp [fieldChar, PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [he]
  change charFun (multivariateGaussian 0 S) (WithLp.toLp 2 t) = _
  simpa only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div] using h

private theorem fieldGaussian_bind (m : X → ℝ) (S : Matrix X X ℝ)
    (T : Matrix Y X ℝ) (R : Matrix Y Y ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    (fieldGaussian m S).bind (fun x => fieldGaussian (T *ᵥ x) R) =
      fieldGaussian (T *ᵥ m) (T * S * Tᵀ + R) := by
  let f (z : (X → ℝ) × EuclideanSpace ℝ Y) := T *ᵥ z.1 + WithLp.ofLp z.2
  have hf : Measurable f := by unfold f mulVec dotProduct; fun_prop
  rw [show (fun x => fieldGaussian (T *ᵥ x) R) =
    (fun x => (multivariateGaussian 0 R).map fun y => f (x, y)) from rfl,
    bind_map_prod _ _ f hf]
  have hSR : (T * S * Tᵀ + R).PosSemidef :=
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same T : (T * S * Tᵀ).PosSemidef).add hR
  apply MeasurableEquiv.map_measurableEquiv_injective (MeasurableEquiv.toLp 2 (Y → ℝ))
  apply Measure.ext_of_charFun
  funext t
  rw [MeasurableEquiv.coe_toLp, charFun_map_toLp, charFun_map_toLp,
    integral_map hf.aemeasurable (measurable_fieldChar _).aestronglyMeasurable]
  let v : Y → ℝ := WithLp.ofLp t
  have ht (x : X → ℝ) : fieldChar v (T *ᵥ x) = fieldChar (Tᵀ *ᵥ v) x := by
    rw [fieldChar, fieldChar, dotProduct_comm (Tᵀ *ᵥ v), dotProduct_transpose_mulVec]
  change (∫ z, fieldChar v (T *ᵥ z.1 + WithLp.ofLp z.2)
      ∂((fieldGaussian m S).prod (multivariateGaussian 0 R))) = _
  simp_rw [fieldChar_add, ht]
  have hleft : Integrable (fieldChar (Tᵀ *ᵥ v)) (fieldGaussian m S) :=
    Integrable.of_bound (measurable_fieldChar _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_fieldChar _ x).le)
  have hright : Integrable (fun y : EuclideanSpace ℝ Y => fieldChar v (WithLp.ofLp y))
      (multivariateGaussian 0 R) :=
    Integrable.of_bound ((measurable_fieldChar v).comp (WithLp.measurable_ofLp _ _)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun y => (norm_fieldChar v (WithLp.ofLp y)).le)
  rw [integral_prod _ (hleft.mul_prod hright)]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [integral_fieldChar_gaussian _ _ _ hS, integral_fieldChar_gaussian _ _ _ hSR, ← ht m]
  have hnoise : ∫ y, fieldChar v (WithLp.ofLp y) ∂multivariateGaussian 0 R =
      Complex.exp (-(↑(v ⬝ᵥ R *ᵥ v) : ℂ) / 2) := by
    have h := integral_fieldChar_gaussian (0 : Y → ℝ) v R hR
    rw [fieldGaussian, integral_map (by fun_prop) (measurable_fieldChar v).aestronglyMeasurable] at h
    simpa [fieldChar] using h
  have hquad : v ⬝ᵥ (T * S * Tᵀ) *ᵥ v = (Tᵀ *ᵥ v) ⬝ᵥ S *ᵥ (Tᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simpa only [transpose_transpose, dotProduct_comm (S *ᵥ (Tᵀ *ᵥ v))] using
      (dotProduct_transpose_mulVec (A := Tᵀ) (x := v) (y := S *ᵥ (Tᵀ *ᵥ v)))
  change (fieldChar v (T *ᵥ m) * _) * _ = fieldChar v (T *ᵥ m) *
    Complex.exp (-(↑(v ⬝ᵥ (T * S * Tᵀ + R) *ᵥ v) : ℂ) / 2)
  rw [hnoise, mul_assoc, ← Complex.exp_add, add_mulVec, dotProduct_add, hquad,
    Complex.ofReal_add]
  congr 2
  ring

end Gaussian

private theorem noiseCov_posDef (C : ObservationChain) (e : ℕ) :
    (C.noiseCov e).PosDef := by
  cases e with
  | zero =>
    exact (referenceMatricesPosDef (C.side 0)).1.smul (by norm_num)
  | succ e => exact Matrix.PosDef.one

private theorem directional_energy {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    (∑ x, f x * (2 * f x - f (x + a) - f (x - a))) = ∑ x, (f (x + a) - f x) ^ 2 := by
  have hsq : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
  have hcross : (∑ x, f x * f (x - a)) = ∑ x, f x * f (x + a) := by
    calc
      _ = ∑ x, f (x + a) * f (x + a - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, mul_comm (f (_ + a))]
  have hl (x : TorusSite N) : f x * (2 * f x - f (x + a) - f (x - a)) =
      2 * f x ^ 2 - f x * f (x + a) - f x * f (x - a) := by ring
  have hr (x : TorusSite N) : (f (x + a) - f x) ^ 2 =
      f (x + a) ^ 2 + f x ^ 2 - 2 * (f x * f (x + a)) := by ring
  simp_rw [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
  ring

private theorem laplacian_energy {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) = ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← directional_energy f (unitSite k)]
  apply Finset.sum_congr rfl
  intro x _
  ring


private theorem smoothing_quad_le {N : ℕ} [NeZero N] (v : TorusField N) :
    v ⬝ᵥ smoothing N *ᵥ v ≤ v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v) := by
    rw [laplacian_energy]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [neg_mulVec, dotProduct_neg] at hn
  simp only [smoothing, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith

private theorem castBlock_mul_transpose (b N L : ℕ) [NeZero b] [NeZero N] [NeZero L]
    (hb : Odd b) (hL : L = b * N) :
    let T : Matrix (TorusSite N) (TorusSite L) ℝ :=
      Matrix.of fun y x => blockAvg b N y (castSite hL x)
    T * Tᵀ = ((b : ℝ) ^ 2)⁻¹ • 1 := by
  subst L
  exact blockAvgMulTranspose b hb N

/-- The normalized average of a single observation step has orthogonal rows. -/
public theorem stepMean_mul_transpose (C : ObservationChain) (hb : Odd C.b)
    (e : ℕ) (he : e + 1 ≤ C.M) :
    C.stepMean (e + 1) he * (C.stepMean (e + 1) he)ᵀ =
      ((C.b : ℝ) ^ 2)⁻¹ • 1 :=
  castBlock_mul_transpose C.b (C.side (e + 1)) (C.side e) hb (C.side_step e (by omega))

private theorem quad_compress {X Y : Type*} [Fintype X] [Fintype Y]
    (T : Matrix Y X ℝ) (S : Matrix X X ℝ) (v : Y → ℝ) :
    v ⬝ᵥ (T * S * Tᵀ) *ᵥ v = (Tᵀ *ᵥ v) ⬝ᵥ S *ᵥ (Tᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simpa only [transpose_transpose, dotProduct_comm (S *ᵥ (Tᵀ *ᵥ v))] using
    (dotProduct_transpose_mulVec (A := Tᵀ) (x := v) (y := S *ᵥ (Tᵀ *ᵥ v)))

private theorem step_cov_quad (C : ObservationChain) (hb : Odd C.b) (hb₂ : 2 ≤ C.b)
    (n : ℕ) (hn : n ≤ C.M)
    (S : Matrix (TorusSite (C.extSide n)) (TorusSite (C.extSide n)) ℝ)
    (hzero : n = 0 → S = 0)
    (hbound : ∀ v, v ⬝ᵥ S *ᵥ v ≤ 2 * (v ⬝ᵥ v))
    (v : TorusSite (C.extSide (n + 1)) → ℝ) :
    v ⬝ᵥ (C.stepMean n hn * S * (C.stepMean n hn)ᵀ + C.noiseCov n) *ᵥ v ≤
      2 * (v ⬝ᵥ v) := by
  have hv : 0 ≤ v ⬝ᵥ v := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg v
  cases n with
  | zero =>
    change TorusField (C.side 0) at v
    simp only [hzero rfl, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    change v ⬝ᵥ ((64 : ℝ)⁻¹ • smoothing (C.side 0)) *ᵥ v ≤ _
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (smoothing_quad_le v) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hv)
  | succ r =>
    let T := C.stepMean (r + 1) hn
    change v ⬝ᵥ (T * S * Tᵀ + 1) *ᵥ v ≤ _
    rw [add_mulVec, dotProduct_add, quad_compress, one_mulVec]
    have hnorm : (Tᵀ *ᵥ v) ⬝ᵥ (Tᵀ *ᵥ v) = ((C.b : ℝ) ^ 2)⁻¹ * (v ⬝ᵥ v) := by
      have hq := quad_compress T 1 v
      rw [Matrix.mul_one, stepMean_mul_transpose C hb r hn, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, one_mulVec] at hq
      exact hq.symm
    have hbReal : (2 : ℝ) ≤ C.b := by exact_mod_cast hb₂
    have hc : ((C.b : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hstep := hbound (Tᵀ *ᵥ v)
    rw [hnorm] at hstep
    linarith only [hstep, mul_le_mul_of_nonneg_right hc hv]

private theorem forwardLaw_cov_aux (C : ObservationChain) (hb : Odd C.b) (hb₂ : 2 ≤ C.b)
    (e d : ℕ) (h : e + d ≤ C.M + 1) :
    ∃ S : Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide (e + d))) ℝ,
      S.PosSemidef ∧ (d = 0 → S = 0) ∧
      (∀ v, v ⬝ᵥ S *ᵥ v ≤ 2 * (v ⬝ᵥ v)) ∧
      ∀ φ, C.forwardLaw e d h φ = (multivariateGaussian 0 S).map
        fun ξ => C.meanMap e d h *ᵥ φ + WithLp.ofLp ξ := by
  induction d with
  | zero =>
    refine ⟨0, Matrix.PosSemidef.zero, fun _ => rfl, fun v => ?_, fun φ => ?_⟩
    · simp only [zero_mulVec, dotProduct_zero]
      exact mul_nonneg (by norm_num) (by simpa only [star_trivial] using dotProduct_star_self_nonneg v)
    · rw [ObservationChain.forwardLaw, ObservationChain.meanMap, one_mulVec]
      simp [multivariateGaussian, CFC.sqrt]
  | succ d ih =>
    obtain ⟨S, hS, hzero, hbound, hLaw⟩ := ih (by omega)
    let T := C.stepMean (e + d) (by omega)
    let R := C.noiseCov (e + d)
    have hR : R.PosSemidef := (noiseCov_posDef C _).posSemidef
    have hP : (T * S * Tᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same T
    refine ⟨T * S * Tᵀ + R, hP.add hR, fun hd => (Nat.succ_ne_zero d hd).elim, ?_, ?_⟩
    · exact step_cov_quad C hb hb₂ (e + d) (by omega) S
        (fun hn => hzero (by omega)) hbound
    · intro φ
      rw [ObservationChain.forwardLaw, hLaw, ObservationChain.meanMap, ← mulVec_mulVec]
      exact fieldGaussian_bind _ S T R hS hR

/-- The covariance bound for the forward conditional law in Step 6. -/
public theorem forwardLaw_cov_le (C : ObservationChain) (hb : Odd C.b) (hb₂ : 2 ≤ C.b)
    (e d : ℕ) (h : e + d ≤ C.M + 1) :
    ∃ S : Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide (e + d))) ℝ,
      S.PosSemidef ∧
      (∀ v, v ⬝ᵥ S *ᵥ v ≤ 2 * (v ⬝ᵥ v)) ∧
      ∀ φ, C.forwardLaw e d h φ = (multivariateGaussian 0 S).map
        fun ξ => C.meanMap e d h *ᵥ φ + WithLp.ofLp ξ := by
  obtain ⟨S, hS, _, hbound, hlaw⟩ := forwardLaw_cov_aux C hb hb₂ e d h
  exact ⟨S, hS, hbound, hlaw⟩

end Phi44.Proofs.TwoGrad
