module

public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The tangential rotation wedges of L4827 and L4860. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace SigmaModel.CostExteriorTwo

open FormCalc

variable {n : ℕ}

private theorem skew_dot_self (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (e : Fin n → ℝ) : e ⬝ᵥ (A *ᵥ e) = 0 := by
  have h := calc
    e ⬝ᵥ (A *ᵥ e) = (e ᵥ* A) ⬝ᵥ e := Matrix.dotProduct_mulVec ..
    _ = (A.transpose *ᵥ e) ⬝ᵥ e := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = -(e ⬝ᵥ (A *ᵥ e)) := by
      rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- A wedge of two tangent one-forms satisfies the fibre conditions. -/
theorem wedge_fibre {ι : Type} [Fintype ι] (q : Config ι n) (X Y : ι × Fin n → ℝ)
    (hX : ∀ z, ∑ i, (q z : Amb n) i * X (z, i) = 0)
    (hY : ∀ z, ∑ i, (q z : Amb n) i * Y (z, i) = 0) :
    arr (wedgeArr X Y) ∈ fibre ℝ q 2 := by
  classical
  constructor
  · intro I k l hkl
    fin_cases k <;> fin_cases l
    all_goals first | contradiction |
      (norm_num [arr, wedgeArr, Bg.wedgeCoeffs, Function.comp_def]; ring)
  · intro I k z
    let a : ℝ := (Real.sqrt (2 : ℕ).factorial)⁻¹
    change (∑ i, (q z : Amb n) i * (a * wedgeArr X Y (Function.update I k (z, i)))) = 0
    fin_cases k
    · have he (i : Fin n) :
          (q z : Amb n) i * (a * wedgeArr X Y (Function.update I 0 (z, i))) =
          (a * Y (I 1)) * ((q z : Amb n) i * X (z, i)) -
          (a * X (I 1)) * ((q z : Amb n) i * Y (z, i)) := by
        simp only [wedgeArr, Bg.wedgeCoeffs, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        ring
      change (∑ i, (q z : Amb n) i * (a * wedgeArr X Y (Function.update I 0 (z, i)))) = 0
      rw [Finset.sum_congr rfl (fun i _ => he i)]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hX, hY, mul_zero, sub_self]
    · have he (i : Fin n) :
          (q z : Amb n) i * (a * wedgeArr X Y (Function.update I 1 (z, i))) =
          (a * X (I 0)) * ((q z : Amb n) i * Y (z, i)) -
          (a * Y (I 0)) * ((q z : Amb n) i * X (z, i)) := by
        simp only [wedgeArr, Bg.wedgeCoeffs, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring
      change (∑ i, (q z : Amb n) i * (a * wedgeArr X Y (Function.update I 1 (z, i)))) = 0
      rw [Finset.sum_congr rfl (fun i _ => he i)]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hX, hY, mul_zero, sub_self]

theorem rotation_tangent {ι : Type} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (q : Config ι n) (z : ι) :
    ∑ i, (q z : Amb n) i * rotField A q z i = 0 := by
  change dotProduct (q z : Amb n).ofLp (Matrix.toEuclideanLin A (q z : Amb n)).ofLp = 0
  exact skew_dot_self A hA _

/-- The rotation field supported on the designated cell. -/
@[expose] noncomputable def supportedRotation {ι : Type} (E : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) (xi : ι × Fin n) : ℝ := by
  classical
  exact if xi.1 ∈ E then rotField A q xi.1 xi.2 else 0

/-- The localized two-label source is a tangent alternating array. -/
theorem supportedWedge_fibre {t w : ℕ} (Q E E' : Finset (Site t w))
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hB : B.transpose = -B)
    (η : Config (Site t w) n) (q : Config Q n) :
    arr (boxArr Q (fun q => wedgeArr (supportedRotation E A q) (supportedRotation E' B q))
      η q) ∈ fibre ℝ q 2 := by
  let X (xi : Q × Fin n) := supportedRotation E A (glue Q q η) (xi.1.val, xi.2)
  let Y (xi : Q × Fin n) := supportedRotation E' B (glue Q q η) (xi.1.val, xi.2)
  change arr (wedgeArr X Y) ∈ fibre ℝ q 2
  have ht (E : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
      (hA : A.transpose = -A) (z : Q) :
      ∑ i, (q z : Amb n) i * supportedRotation E A (glue Q q η) (z.val, i) = 0 := by
    by_cases hz : z.val ∈ E
    · simp only [supportedRotation, hz, ite_true]
      have h := rotation_tangent A hA (glue Q q η) z.val
      rw [glue_of_mem q η z.property] at h
      exact h
    · simp [supportedRotation, hz]
  exact wedge_fibre q X Y (ht E A hA) (ht E' B hB)

theorem supportedRotation_continuous {ι : Type} (E : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (xi : ι × Fin n) :
    Continuous fun q : Config ι n => supportedRotation E A q xi := by
  classical
  by_cases h : xi.1 ∈ E
  · simp only [supportedRotation, h, ite_true, rotField]
    exact (PiLp.continuous_apply 2 _ xi.2).comp
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (continuous_apply xi.1)))
  · simpa only [supportedRotation, h, ite_false] using (continuous_const (y := (0 : ℝ)) :
      Continuous fun _ : Config ι n => (0 : ℝ))

/-- A supported rotation represents a square-integrable one-form in every conditional law. -/
theorem supportedRotation_class {t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q E : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (η : Config (Site t w) n) :
    IsClass (boxCls β Q (fun q => oneArr fun x i => supportedRotation E A q (x, i)) η)
      (boxArr Q (fun q => oneArr fun x i => supportedRotation E A q (x, i)) η) := by
  let F (q : Config (Site t w) n) := oneArr fun x i => supportedRotation E A q (x, i)
  let ν := condLaw β Q η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  have hc : Continuous fun q => arr (boxArr Q F η q) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro I
    exact continuous_const.mul ((supportedRotation_continuous E A _).comp
      (continuous_glue Q η))
  apply (Bg.FieldClass.proof ℝ Q n 1 ν).1 _
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  apply Filter.Eventually.of_forall
  intro q
  constructor
  · intro I k l hkl
    exact False.elim (hkl (Subsingleton.elim _ _))
  · intro I k z
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    by_cases hz : z.val ∈ E
    · simp only [arr, boxArr, F, oneArr, Function.update_self, supportedRotation, hz, ite_true,
        WithLp.ofLp_toLp, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
        RCLike.ofReal_real_eq_id, id_eq, one_mul]
      have h := rotation_tangent A hA (glue Q q η) z.val
      rw [glue_of_mem q η z.property] at h
      exact h
    · simp [arr, boxArr, F, oneArr, supportedRotation, hz]

/-- Each coordinate of a unit skew rotation is bounded by one. -/
theorem supportedRotation_norm_le {ι : Type} (E : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hN : soNormSq A ≤ 1)
    (q : Config ι n) (xi : ι × Fin n) : ‖supportedRotation E A q xi‖ ≤ 1 := by
  classical
  by_cases he : xi.1 ∈ E
  · simp only [supportedRotation, he, ite_true]
    have hs := (LabelBasis.proof Unit n).2.2.2 A (q xi.1 : Amb n) hA
    rw [mem_sphere_zero_iff_norm.mp (q xi.1).property, one_pow, mul_one] at hs
    have h := Finset.single_le_sum (f := fun i : Fin n => ‖rotField A q xi.1 i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ xi.2)
    rw [← EuclideanSpace.norm_sq_eq] at h
    have hh : ‖rotField A q xi.1 xi.2‖ ^ 2 ≤ 1 := h.trans (hs.trans hN)
    nlinarith [norm_nonneg (rotField A q xi.1 xi.2)]
  · simp [supportedRotation, he]

/-- A rotation class on a finite box has its elementary volume bound. -/
theorem supportedRotation_norm_sq_le {t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q E : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hN : soNormSq A ≤ 1) (η : Config (Site t w) n) :
    ‖boxCls β Q (fun q => oneArr fun x i => supportedRotation E A q (x, i)) η‖ ^ 2 ≤
      (Q.card : ℝ) * n := by
  let F (q : Config (Site t w) n) := oneArr fun x i => supportedRotation E A q (x, i)
  let ν := condLaw β Q η
  let V := boxCls β Q F η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  have hc : IsClass V (boxArr Q F η) := supportedRotation_class hn β Q E A hA η
  have h := (Bg.FieldClass.proof ℝ Q n 1 ν).2.1 V V _ _ hc hc
  change ‖V‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, h.2]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, RCLike.ofReal_real_eq_id,
    id_eq, one_mul, starRingEnd_apply, star_trivial]
  have hpt (q : Config Q n) :
      (∑ I : Idx Q n 1, boxArr Q F η q I * boxArr Q F η q I) ≤ (Q.card : ℝ) * n := by
    calc
      _ ≤ ∑ _ : Idx Q n 1, (1 : ℝ) := by
        refine Finset.sum_le_sum fun I _ => ?_
        have h := supportedRotation_norm_le E A hA hN (glue Q q η) ((I 0).1, (I 0).2)
        change boxArr Q F η q I * boxArr Q F η q I ≤ 1
        rw [← sq]
        have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
        simpa only [Real.norm_eq_abs, sq_abs, one_pow, boxArr, F, oneArr] using h'
      _ = _ := by simp [Idx]
  have hi : Integrable (fun q => ∑ I : Idx Q n 1,
      boxArr Q F η q I * boxArr Q F η q I) ν := by
    simpa only [starRingEnd_apply, star_trivial] using h.1
  calc
    _ ≤ ∫ _ : Config Q n, (Q.card : ℝ) * n ∂ν :=
      integral_mono hi (integrable_const _) hpt
    _ = _ := by simp

end SigmaModel.CostExteriorTwo

