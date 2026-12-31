module

public import SigmaModel.Defs.Exp.Terms
public import SigmaModel.Proofs.Bg.Gauss.Algebra.LogDet
import Mathlib.Analysis.Matrix.Normed
import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-! # Gaussian matrix series (L1133–L1144, L1458–L1463). -/

public section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.FreeGaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem norm_le_rows (U : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i, ∑ j, |U i j| ≤ q) : ‖U‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun i : ι => ∑ j, ‖U i j‖₊) ≤ q.toNNReal :=
    Finset.sup_le fun i _ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal q hq]
      simpa only [coe_nnnorm, Real.norm_eq_abs] using h i
  exact (NNReal.coe_le_coe.2 hs).trans_eq (Real.coe_toNNReal q hq)

theorem geometric_matrix (M C : Matrix ι ι ℝ) (hM : ‖M‖ < 1) :
    HasSum (fun j : ℕ => (-M) ^ j * C) ((1 + M)⁻¹ * C) := by
  have hn : ‖-M‖ < 1 := by simpa only [norm_neg] using hM
  have hu := isUnit_one_sub_of_norm_lt_one hn
  have h := hasSum_geom_series_inverse (-M) hn
  have he : (1 - -M)⁻¹ = Ring.inverse (1 - -M) :=
    Matrix.inv_eq_right_inv (Ring.mul_inverse_cancel _ hu)
  rw [← he, sub_neg_eq_add] at h
  exact h.mul_right C

theorem traceTerm_sum (C N : Matrix ι ι ℝ) (h : ‖C * N‖ < 1) :
    (∀ x, Summable (fun j => traceTerm C N j x)) ∧
      (∑ x, ∑' j, traceTerm C N j x) = Real.log (1 + C * N).det / 2 := by
  have hq : 0 ≤ ‖C * N‖ := norm_nonneg _
  have hr (i : ι) : ∑ j, |(C * N) i j| ≤ ‖C * N‖ := by
    rw [Matrix.linfty_opNorm_def]
    simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using
      (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i : ι => ∑ j, ‖(C * N) i j‖₊)
        (Finset.mem_univ i)))
  have hlog := Bg.LogDetSeries.proof (C * N) ‖C * N‖ hq h hr
  have hs (x : ι) : Summable (fun j => traceTerm C N j x) := by
    have hp := (summable_geometric_of_norm_lt_one h).norm
    have hp' := (summable_nat_add_iff 1).2 hp
    refine Summable.of_norm_bounded hp' (fun j => ?_)
    unfold traceTerm
    rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hd : (1 : ℝ) ≤ |2 * ((j : ℝ) + 1)| := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have he : ‖((C * N) ^ (j + 1)) x x‖ ≤ ‖(C * N) ^ (j + 1)‖ := by
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (fun y _ => abs_nonneg (((C * N) ^ (j + 1)) x y))
        (Finset.mem_univ x)).trans (by
          rw [Matrix.linfty_opNorm_def]
          simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using
            (NNReal.coe_le_coe.2 (Finset.le_sup
              (f := fun i : ι => ∑ j', ‖((C * N) ^ (j + 1)) i j'‖₊)
                (Finset.mem_univ x))))
    exact (mul_le_mul_of_nonneg_right
      (div_le_one (lt_of_lt_of_le zero_lt_one hd) |>.mpr hd) (norm_nonneg _)).trans
      (by simpa only [one_mul] using he)
  refine ⟨hs, ?_⟩
  rw [← (hasSum_sum (fun x _ => (hs x).hasSum)).tsum_eq, hlog.2.2, ← tsum_div_const]
  apply tsum_congr
  intro j
  simp_rw [traceTerm, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
  field_simp


theorem tangentTerm_sum (b : ℝ) (H C N : Matrix ι ι ℝ) (T : ι → Sph n)
    (z : ι → Amb n) (h : ‖C * N‖ < 1) (x : ι) :
    HasSum (fun j => tangentTerm b H C N T z j x)
      (-(b / 2) * ∑ y, ∑ w, ∑ w', ((1 + C * N)⁻¹ * C) w w' *
        inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x) *
        inner ℝ (H y w' • tang (T y : Amb n) (T w')) (z y)) := by
  have hs (w w' : ι) := (geometric_matrix (C * N) C h).map
    (Matrix.entryAddMonoidHom ℝ w w') (continuous_id.matrix_elem w w')
  unfold tangentTerm
  exact (hasSum_sum fun y _ => hasSum_sum fun w _ => hasSum_sum fun w' _ =>
    ((hs w w').mul_right (inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x))).mul_right
      (inner ℝ (H y w' • tang (T y : Amb n) (T w')) (z y))).mul_left (-(b / 2))

theorem radial_inverse (C : Matrix ι ι ℝ) (N : Matrix ι ι ℝ)
    (hC : C.PosDef) (h : ‖C * N‖ < 1) :
    (C⁻¹ + N)⁻¹ = (1 + C * N)⁻¹ * C := by
  have hu : IsUnit (1 + C * N) := by
    simpa only [sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (show ‖-(C * N)‖ < 1 by simpa only [norm_neg] using h)
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc]
  have he : (C⁻¹ + N) = C⁻¹ * (1 + C * N) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mul]
  rw [he]
  calc
    _ = C⁻¹ * ((1 + C * N) * (1 + C * N)⁻¹) * C := by noncomm_ring
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]

theorem tangent_form {ρ : Type} [Fintype ρ] (b : ℝ) (D : Matrix ρ ι ℝ)
    (C : Matrix ι ι ℝ) (T : ι → Sph n)
    (z : TangentFields T) (hC : C.PosDef) (h : ‖C * radialError C T‖ < 1) :
    b / 2 * fieldForm (tangentError D C T) (fun x => (z x : Amb n)) =
      ∑ x, (b / 2 * ∑ y, (C⁻¹ - Dᵀ * D) x y * inner ℝ (z x : Amb n) (z y) +
      ∑' j, tangentTerm b C⁻¹ C (radialError C T) T (fun x => (z x : Amb n)) j x) := by
  have hs x := (tangentTerm_sum b C⁻¹ C (radialError C T) T
    (fun x => (z x : Amb n)) h x).tsum_eq
  simp_rw [hs, ← radial_inverse C (radialError C T) hC h]
  unfold fieldForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hentry (y : ι) :
      inner ℝ (z x : Amb n) (tangentError D C T x y (z y)) =
        (C⁻¹ - Dᵀ * D) x y * inner ℝ (z x : Amb n) (z y) -
          ∑ w, ∑ w', (C⁻¹ + radialError C T)⁻¹ w w' *
            inner ℝ (mixedError C T x w) (z x) * inner ℝ (mixedError C T y w') (z y) := by
    unfold tangentError
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      _root_.sum_apply, inner_sub_right, inner_smul_right, inner_sum,
      GaussianCoordinates.tang_apply, GaussianCoordinates.tang_eq_self,
      GaussianCoordinates.inner_tang, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro w' _
    rw [real_inner_comm (z x : Amb n)]
    ring
  simp_rw [hentry, Finset.sum_sub_distrib, mixedError]
  ring


theorem sum_matrix_terms (b : ℝ) (A H C : Matrix ι ι ℝ) (T : ι → Sph n)
    (z μ : ι → Amb n) (x : ι)
    (hA : ‖C * chordMat A T‖ < 1) (hH : ‖C * chordMat H T‖ < 1) :
    let na := chordMat A T
    let nh := chordMat H T
    let t (J N : Matrix ι ι ℝ) (v : ι → Amb n) j := tangentTerm b J C N T v j x
    let f j := traceTerm C na j x + (t A na z j - t A na μ j)
    f 0 + f 1 + (∑' j, f (j + 2)) +
      (∑' j, (traceTerm C nh j x - traceTerm C na j x)) +
      ((b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) +
        ∑' j, (t H nh z j - t A na z j)) -
       (b / 2 * ∑ y, (H - A) x y * inner ℝ (μ x) (μ y) +
        ∑' j, (t H nh μ j - t A na μ j))) =
      (∑' j, traceTerm C nh j x) +
      (b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) + ∑' j, t H nh z j) -
      (b / 2 * ∑ y, (H - A) x y * inner ℝ (μ x) (μ y) + ∑' j, t H nh μ j) := by
  intro na nh t f
  have hta := (traceTerm_sum C na hA).1 x
  have hth := (traceTerm_sum C nh hH).1 x
  have haz := (tangentTerm_sum b A C na T z hA x).summable
  have ham := (tangentTerm_sum b A C na T μ hA x).summable
  have hhz := (tangentTerm_sum b H C nh T z hH x).summable
  have hhm := (tangentTerm_sum b H C nh T μ hH x).summable
  have hf : Summable f := hta.add (haz.sub ham)
  have he := hf.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at he
  rw [show f 0 + f 1 + (∑' j, f (j + 2)) = ∑' j, f j from he]
  simp only [f, t] at *
  rw [hta.tsum_add (haz.sub ham), haz.tsum_sub ham, hth.tsum_sub hta,
    hhz.tsum_sub haz, hhm.tsum_sub ham]
  ring


theorem full_matrix_sum {ρ : Type} [Fintype ρ] (b : ℝ) (D : Matrix ρ ι ℝ)
    (C : Matrix ι ι ℝ) (T : ι → Sph n) (z μ : TangentFields T)
    (w : ι → ℝ) (hC : C.PosDef) (hA : ‖C * chordMat (Dᵀ * D) T‖ < 1)
    (hH : ‖C * radialError C T‖ < 1) :
    let A := Dᵀ * D
    let H := C⁻¹
    let na := chordMat A T
    let nh := chordMat H T
    let t (J N : Matrix ι ι ℝ) (v : TangentFields T) j x :=
      tangentTerm b J C N T (fun i => (v i : Amb n)) j x
    let f j x := traceTerm C na j x + (t A na z j x - t A na μ j x)
    let g (v : TangentFields T) (x : ι) :=
      b / 2 * ∑ y, (H - A) x y * inner ℝ (v x : Amb n) (v y)
    (∑ x, (f 0 x + f 1 x + (∑' j, f (j + 2) x) +
      (w x + (∑' j, (traceTerm C nh j x - traceTerm C na j x)) +
        ((g z x + ∑' j, (t H nh z j x - t A na z j x)) -
          (g μ x + ∑' j, (t H nh μ j x - t A na μ j x)))))) =
      (∑ x, w x) + Real.log (1 + C * nh).det / 2 +
        b / 2 * (fieldForm (tangentError D C T) (fun x => (z x : Amb n)) -
          fieldForm (tangentError D C T) (fun x => (μ x : Amb n))) := by
  intro A H na nh t f g
  have h (x : ι) :=
    sum_matrix_terms b A H C T (fun i => (z i : Amb n)) (fun i => (μ i : Amb n))
      x hA hH
  let d (v : TangentFields T) x := g v x + ∑' j, t H nh v j x
  have he (x : ι) :
      f 0 x + f 1 x + (∑' j, f (j + 2) x) +
        (w x + (∑' j, (traceTerm C nh j x - traceTerm C na j x)) +
          ((g z x + ∑' j, (t H nh z j x - t A na z j x)) -
            (g μ x + ∑' j, (t H nh μ j x - t A na μ j x)))) =
        w x + (∑' j, traceTerm C nh j x) + d z x - d μ x := by
    dsimp only [f, g, d, t, na, nh]
    have hh := h x
    dsimp only at hh
    linear_combination hh
  rw [Finset.sum_congr rfl (fun x _ => he x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hz := tangent_form b D C T z hC hH
  have hμ := tangent_form b D C T μ hC hH
  change _ = ∑ x, d z x at hz
  change _ = ∑ x, d μ x at hμ
  rw [(traceTerm_sum C nh hH).2, ← hz, ← hμ]
  ring

end SigmaModel.FreeGaussian


