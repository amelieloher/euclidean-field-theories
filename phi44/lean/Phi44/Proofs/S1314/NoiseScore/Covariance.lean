module

public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S1314.NoiseScore.Geometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A lower bound for the forward covariance. At the first observation use
the noise of paper line 396. At every later observation retain the independent
standard Gaussian from line 282. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs.NoiseScore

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

private theorem quad_self_nonneg {X : Type*} [Fintype X] (v : X → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

private theorem noise_lower (C : ObservationChain) (e : ℕ)
    (v : TorusField (C.extSide (e + 1))) :
    (1 / 128 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C.noiseCov e *ᵥ v) := by
  cases e with
  | zero => exact firstNoise_lower v
  | succ e =>
    rw [ObservationChain.noiseCov, one_mulVec]
    linarith only [quad_self_nonneg v]

private theorem noise_posDef (C : ObservationChain) (e : ℕ) :
    (C.noiseCov e).PosDef := by
  cases e with
  | zero =>
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · change (((64 : ℝ)⁻¹ • smoothing (C.side 0))).IsHermitian
      apply Matrix.IsHermitian.smul _ (by simp)
      apply Matrix.isHermitian_iff_isSymm.mpr
      ext x y
      simp only [Matrix.transpose_apply, smoothing, Matrix.add_apply, Matrix.smul_apply,
        laplacian, Matrix.of_apply, Matrix.one_apply]
      have hp (k : Fin 4) : (x = y + unitSite k) ↔ (y = x - unitSite k) :=
        ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
      have hm (k : Fin 4) : (x = y - unitSite k) ↔ (y = x + unitSite k) :=
        ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
      simp_rw [hp, hm, add_comm, eq_comm (a := x) (b := y)]
    · intro v hv
      have hp : 0 < v ⬝ᵥ v := by
        simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hv
      rw [star_trivial]
      exact (mul_pos (by norm_num) hp).trans_le (noise_lower C 0 v)
  | succ e => exact Matrix.PosDef.one

/-- The covariance witnesses the explicit forward law and dominates `1/128` times the identity. -/
public theorem forward_covariance_lower (hLift : LiftLaw.Stmt) (C : ObservationChain)
    (j : ℕ) (h : 0 + (j + 1) ≤ C.M + 1) :
    ∃ S : Matrix (TorusSite (C.extSide (0 + (j + 1)))) (TorusSite (C.extSide (0 + (j + 1)))) ℝ,
      S.PosDef ∧ (∀ v, (1 / 128 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) ∧
      ∀ φ, C.forwardLaw 0 (j + 1) h φ = (multivariateGaussian 0 S).map
        fun ξ => C.meanMap 0 (j + 1) h *ᵥ φ + WithLp.ofLp ξ := by
  obtain ⟨S, hS, _, hLaw⟩ := hLift C 0 j (by omega)
  let T := C.stepMean (0 + j) (by omega)
  let R := C.noiseCov (0 + j)
  have hP : (T * S * Tᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same T
  have hR : R.PosDef := noise_posDef C _
  refine ⟨T * S * Tᵀ + R, hR.posSemidef_add hP, ?_, ?_⟩
  · intro v
    rw [add_mulVec, dotProduct_add]
    have hn : 0 ≤ v ⬝ᵥ (T * S * Tᵀ) *ᵥ v := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v
    exact (noise_lower C (0 + j) v).trans (le_add_of_nonneg_left hn)
  · intro φ
    rw [ObservationChain.forwardLaw, hLaw, ObservationChain.meanMap, ← mulVec_mulVec]
    exact fieldGaussian_bind _ S T R hS hR.posSemidef

end Phi44.Proofs.NoiseScore
