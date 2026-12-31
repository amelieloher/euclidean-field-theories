module

public import SigmaModel.Proofs.FieldLimit.Increments.ReverseBridge
public import SigmaModel.Proofs.Field.Reverse.FieldReverse
public import SigmaModel.Proofs.Model.Closable.Core
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Trace and time-increment estimates for the smooth anchor, L8181–L8185. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingDirection

open FieldIncrement

/-- The absolute trace is bounded by the number of diagonal entries times
the Frobenius norm. -/
theorem abs_trace_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace| ≤ n * ‖A‖ := by
  have hentry (i : Fin n) : |A i i| ≤ ‖A‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.le_sqrt (by positivity) (by positivity)]
    have h₁ : |A i i| ^ 2 ≤ ∑ j, ‖A i j‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        (Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have h₂ : (∑ j, ‖A i j‖ ^ 2) ≤ ∑ j, ∑ k, ‖A j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ∑ k, ‖A j k‖ ^ 2)
        (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.rpow_two] using h₁.trans h₂
  calc
    _ ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ => hentry i
    _ = _ := by simp

/-- The trace of the projection used in the field covariance estimate is at
most the ambient dimension. -/
theorem projection_trace_le {n : ℕ} (v : Amb n) : (mobProjection v).trace ≤ n := by
  classical
  simp only [mobProjection, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
    Matrix.one_apply, ite_true, Matrix.vecMulVec_apply]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (v i)]
    _ = _ := by simp

variable {n R : ℕ} [NeZero R] {β r : ℝ}

private theorem trace_nonneg {G : (Site R R → Amb n) → Amb n}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hT : 0 ≤ pointTime β r) (q : Config (Site R R) n) :
    0 ≤ (fieldGamma (pointTime β r) G G q).trace := by
  rw [← coordTest_trace G hG]
  positivity

/-- An L² covariance error gives a uniform L¹ trace-energy bound for the
underlying smooth observable, in the stationary law. -/
theorem trace_energy_bound [IsProbabilityMeasure (torusLaw β R R n)]
    {G : (Site R R → Amb n) → Amb n} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hT : 0 ≤ pointTime β r) (v : Config (Site R R) n → Amb n)
    (I D : ℝ) (hI : 0 ≤ I) (hD : 0 ≤ D)
    (herr : eLpNorm (fun q => fieldGamma (pointTime β r) G G q -
      I • mobProjection (v q)) 2 (torusLaw β R R n) ≤ ENNReal.ofReal D) :
    eLpNorm (fun q => (fieldGamma (pointTime β r) G G q).trace) 1
      (torusLaw β R R n) ≤ ENNReal.ofReal (n * (I + D)) := by
  let μ := torusLaw β R R n
  let A := fun q => fieldGamma (pointTime β r) G G q
  let E := fun q => A q - I • mobProjection (v q)
  have hA : Continuous (fun q => (A q).trace) := by
    simp only [A, ← coordTest_trace G hG]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun s _ =>
        (ModelClosable.continuous_grad (coordTest G hG i) s).norm.pow _)
  let f : Config (Site R R) n → ℝ := fun q => ‖E q‖
  have htrace (q : Config (Site R R) n) : ‖(A q).trace‖ ≤ n * I + n * f q := by
    rw [Real.norm_eq_abs, abs_of_nonneg (trace_nonneg hG hT q)]
    have he : (A q).trace = (E q).trace + I * (mobProjection (v q)).trace := by
      simp [E, Matrix.trace_sub, Matrix.trace_smul]
    rw [he]
    linarith [le_abs_self (E q).trace, abs_trace_le (E q),
      mul_le_mul_of_nonneg_left (projection_trace_le (v q)) hI]
  have hE : AEStronglyMeasurable E μ := by
    by_contra he
    change eLpNorm E 2 μ ≤ _ at herr
    simp [eLpNorm, he] at herr
  have hnorm : eLpNorm f 1 μ ≤ ENNReal.ofReal D := by
    apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    rw [show eLpNorm f 2 μ = eLpNorm E 2 μ from eLpNorm_norm E hE]
    exact herr
  calc
    _ ≤ eLpNorm ((fun _ => (n : ℝ) * I) + (n : ℝ) • f) 1 μ :=
      eLpNorm_mono_real hA.aestronglyMeasurable htrace
    _ ≤ eLpNorm (fun _ => (n : ℝ) * I) 1 μ + eLpNorm ((n : ℝ) • f) 1 μ :=
      eLpNorm_add_le le_rfl
    _ ≤ ENNReal.ofReal (n * (I + D)) := by
      rw [eLpNorm_const _ one_ne_zero (MeasureTheory.IsProbabilityMeasure.ne_zero μ),
        eLpNorm_const_smul]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * I),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) n),
        ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) n)]
      exact add_le_add_right (mul_le_mul' le_rfl hnorm) _

/-- A real Euclidean observable can be used in the complex-coordinate
reversal estimate. -/
theorem reverse_vector (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ≥0 → Ω → Config (Site R R) n} (hq : IsLangevin β R P q)
    {D : ℝ} (hrev : ∀ (G : Fin n → LocalFun (Site R R) n) (t d : ℝ≥0),
      let τ := (r ^ 2 / β).toNNReal
      eLpNorm (fun o => (WithLp.toLp 2 fun i =>
        (G i).val (q ((t + d) * τ) o) - (G i).val (q (t * τ) o) :
        EuclideanSpace ℂ (Fin n))) 2 P ≤
        ENNReal.ofReal (D * Real.sqrt d) *
          (eLpNorm (fun η => (τ : ℝ) * ∑ i, ∑ x : Site R R, ‖(G i).grad η x‖ ^ 2)
            1 (torusLaw β R R n)) ^ (1 / 2 : ℝ))
    {G : (Site R R → Amb n) → Amb n} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {u : ℝ} (hu : 0 ≤ u) :
    eLpNorm (fun o => G (ambient (q ((u * pointTime β r).toNNReal) o)) -
      G (ambient (q 0 o))) 2 P ≤
        ENNReal.ofReal (D * Real.sqrt u) *
          (eLpNorm (fun η => (fieldGamma (pointTime β r) G G η).trace)
            1 (torusLaw β R R n)) ^ (1 / 2 : ℝ) := by
  have hT : 0 ≤ pointTime β r := by unfold pointTime; positivity
  have h := hrev (coordTest G hG) 0 u.toNNReal
  dsimp only at h
  have ht : (r ^ 2 / β).toNNReal = (pointTime β r).toNNReal := rfl
  rw [ht] at h
  simp only [zero_add, zero_mul, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hT,
    coordTest_trace, coordTest_val] at h
  rw [Real.toNNReal_mul hu]
  refine le_trans (eLpNorm_mono ?_ fun o => ?_) h
  · have hc : Continuous fun η : Config (Site R R) n => G (ambient η) :=
      hG.continuous.comp (continuous_pi fun _ => continuous_subtype_val.comp
        (continuous_apply _))
    exact ((hc.measurable.comp (hq.measurable _)).sub
      (hc.measurable.comp (hq.measurable _))).aestronglyMeasurable
  · apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [← Complex.ofReal_sub, Complex.norm_real]

end SigmaModel.FieldCouplingDirection
