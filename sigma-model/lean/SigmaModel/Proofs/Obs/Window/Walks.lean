module

public import SigmaModel.Proofs.Obs.Window.Budget
public import SigmaModel.Proofs.Bg.Gauss.Algebra.LogDet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Walk expansions and their integral majorant
For `WindowLogDet`, paper L1171–L1175 and L1195–L1199.
-/

@[expose] public section

open Matrix Finset MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.ObsWindow

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def absMatrix (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => |X i j|

omit [DecidableEq ι] in
theorem abs_mul_entry_le {X Y P Q : Matrix ι ι ℝ} (hP : ∀ i j, |X i j| ≤ P i j)
    (hQ : ∀ i j, |Y i j| ≤ Q i j) (i j : ι) :
    |(X * Y) i j| ≤ (P * Q) i j := by
  simp only [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))

theorem abs_pow_entry_le (U : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    |(U ^ n) i j| ≤ (absMatrix U ^ n) i j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [pow_succ]
    exact abs_mul_entry_le ih (fun _ _ => le_rfl) i j

theorem abs_walk_bound (X U : Matrix ι ι ℝ) {p q : ℝ} (hq : 0 ≤ q)
    (hX : ∀ i, ∑ j, |X i j| ≤ p) (hU : ∀ i, ∑ j, |U i j| ≤ q) (n : ℕ) (i j : ι) :
    (absMatrix X * absMatrix U ^ n) i j ≤ p * q ^ n := by
  let d : ι → ι → ℝ := fun _ _ => 0
  have hd (i j k : ι) : d i k ≤ d i j + d j k := by simp [d]
  have hx : RowBudget d 0 (absMatrix X) p := by
    intro i
    simpa only [zero_mul, Real.exp_zero, one_mul, absMatrix, of_apply, abs_abs] using hX i
  have hu : RowBudget d 0 (absMatrix U) q := by
    intro i
    simpa only [zero_mul, Real.exp_zero, one_mul, absMatrix, of_apply, abs_abs] using hU i
  have hpow : ∀ n : ℕ, RowBudget d 0 (absMatrix U ^ n) (q ^ n) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using (matrix_one_budget d 0 (fun _ => rfl)).1
    | succ n ih =>
      simp only [pow_succ]
      exact ih.mul hu le_rfl hq hd
  have hb := hx.mul (hpow n) le_rfl (pow_nonneg hq _) hd i
  have he : |(absMatrix X * absMatrix U ^ n) i j| ≤ p * q ^ n := by
    refine (Finset.single_le_sum (f := fun k => |(absMatrix X * absMatrix U ^ n) i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
    simpa only [zero_mul, Real.exp_zero, one_mul] using hb
  exact (le_abs_self _).trans he

private theorem operator_le_of_rows (X : Matrix ι ι ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hX : ∀ i, ∑ j, |X i j| ≤ q) : ‖X‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun i : ι => ∑ j, ‖X i j‖₊) ≤ q.toNNReal :=
    Finset.sup_le fun i _ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal q hq]
      simpa only [coe_nnnorm, Real.norm_eq_abs] using hX i
  exact (NNReal.coe_le_coe.2 hs).trans_eq (Real.coe_toNNReal q hq)

theorem resolvent_walks (B C U : Matrix ι ι ℝ) (hU : U = B * C - 1)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hrow : ∀ i, ∑ j, |U i j| ≤ q) (i : ι) :
    HasSum (fun n : ℕ => (C * (-U) ^ (n + 1)) i i) (B⁻¹ i i - C i i) := by
  have hnorm : ‖-U‖ < 1 := by
    rw [norm_neg]
    exact (operator_le_of_rows U hq hrow).trans_lt hq₁
  let T := (1 - -U)⁻¹
  have hsum : HasSum (fun n : ℕ => (-U) ^ n) T := by
    have hunit := isUnit_one_sub_of_norm_lt_one hnorm
    have he : T = Ring.inverse (1 - -U) :=
      Matrix.inv_eq_right_inv (Ring.mul_inverse_cancel _ hunit)
    exact he ▸ hasSum_geom_series_inverse (-U) hnorm
  have he : C * T = B⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← show 1 - -U = B * C by rw [hU]; abel]
    exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_norm_lt_one hnorm))
  have hm := hsum.mul_left C
  have hi : HasSum (fun n : ℕ => (C * (-U) ^ n) i i) (B⁻¹ i i) := by
    rw [← he]
    exact hm.map (entryAddMonoidHom ℝ i i) (continuous_apply_apply i i)
  have hit := (hasSum_nat_add_iff' 1).2 hi
  simpa using hit

end Finite

section Integral

variable {g w : ℕ → ℝ → ℝ} {P q : ℝ}

private theorem integrable_majorant (a : ℝ) :
    IntegrableOn (fun v : ℝ => a * (1 + v ^ 2)⁻¹) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), a * (1 + v ^ 2)⁻¹ = a * (Real.pi / 2) := by
  refine ⟨integrable_inv_one_add_sq.integrableOn.const_mul _, ?_⟩
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

theorem walk_integrals (hq : 0 ≤ q) (hq₁ : q < 1)
    (hg : ∀ j, ContinuousOn (g j) (Set.Ioi 0)) (hw : ∀ j, ContinuousOn (w j) (Set.Ioi 0))
    (hb : ∀ j v, 0 < v → |g j v| ≤ w j v ∧
      w j v ≤ P * q ^ (j + 1) * (1 + v ^ 2)⁻¹) :
    (∀ j, IntegrableOn (w j) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), w j v ≤ P * (Real.pi / 2) * q ^ (j + 1)) ∧
    ∑' j, (∫ v in Set.Ioi (0 : ℝ), g j v) = ∫ v in Set.Ioi (0 : ℝ), ∑' j, g j v := by
  let s := Set.Ioi (0 : ℝ)
  let m := fun j (v : ℝ) => P * q ^ (j + 1) * (1 + v ^ 2)⁻¹
  have hmaj (j : ℕ) := integrable_majorant (P * q ^ (j + 1))
  have hnorm (j : ℕ) : ∀ᵐ v ∂volume.restrict s, ‖g j v‖ ≤ w j v ∧ ‖w j v‖ ≤ m j v := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet s)] with v hv
    obtain ⟨h₁, h₂⟩ := hb j v hv
    have hn := (abs_nonneg _).trans h₁
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using And.intro h₁ h₂
  have hwi (j : ℕ) : IntegrableOn (w j) s :=
    (hmaj j).1.mono' ((hw j).aestronglyMeasurable measurableSet_Ioi)
      ((hnorm j).mono fun _ h => h.2)
  have hgi (j : ℕ) : IntegrableOn (g j) s :=
    (hwi j).mono' ((hg j).aestronglyMeasurable measurableSet_Ioi)
      ((hnorm j).mono fun _ h => h.1)
  have hW (j : ℕ) : ∫ v in s, w j v ≤ P * (Real.pi / 2) * q ^ (j + 1) := by
    calc
      _ ≤ ∫ v in s, m j v := integral_mono_ae (hwi j) (hmaj j).1
        ((hnorm j).mono fun v h => (le_abs_self _).trans h.2)
      _ = _ := by rw [(hmaj j).2]; ring
  refine ⟨fun j => ⟨hwi j, hW j⟩, integral_tsum_of_summable_integral_norm hgi ?_⟩
  have hs : Summable (fun j : ℕ => P * (Real.pi / 2) * q ^ (j + 1)) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one hq hq₁).mul_left (P * (Real.pi / 2) * q)
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j => (integral_mono_ae (hgi j).norm (hwi j) ((hnorm j).mono fun _ h => h.1)).trans
      (hW j)) hs

end Integral

end SigmaModel.ObsWindow
