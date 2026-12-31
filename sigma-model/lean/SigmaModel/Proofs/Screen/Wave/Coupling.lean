module

public import SigmaModel.Defs.FormCalc.Labels
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bounded label coupling for `ScreenWaveLayer`
The row and column sums control the norm of the mixed blocks at L5983.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenWaveProof

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

theorem sum_one_index {M : Type*} [AddCommMonoid M] (f : Idx ι n 1 → M) :
    ∑ I, f I = ∑ x : ι, ∑ i : Fin n, f (fun _ => (x, i)) := by
  classical
  calc
    _ = ∑ xi : ι × Fin n, f (fun _ => xi) :=
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (ι × Fin n)).symm f).symm
    _ = _ := Fintype.sum_prod_type (fun xi : ι × Fin n => f (fun _ => xi))

private noncomputable def arrayCoupling (a : ι → ι → ℝ) : Arr ℂ ι n 1 →L[ℂ] Arr ℂ ι n 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun I => ∑ y, (a (I 0).1 y : ℂ) * v (fun _ => (y, (I 0).2))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro I
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z v
        apply PiLp.ext
        intro I
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _ }

private theorem arrayCoupling_apply (a : ι → ι → ℝ) (v : Arr ℂ ι n 1) (I : Idx ι n 1) :
    arrayCoupling a v I = ∑ y, (a (I 0).1 y : ℂ) * v (fun _ => (y, (I 0).2)) := rfl

private theorem weighted_row (a : ι → ℝ) (v : ι → ℂ) {D : ℝ}
    (ha : ∀ y, 0 ≤ a y) (hr : ∑ y, a y ≤ D) :
    ‖∑ y, (a y : ℂ) * v y‖ ^ 2 ≤ D * ∑ y, a y * ‖v y‖ ^ 2 := by
  have he : ‖∑ y, (a y : ℂ) * v y‖ ≤ ∑ y, a y * ‖v y‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using
      (norm_sum_le Finset.univ fun y => (a y : ℂ) * v y)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun y _ => ha y) (fun y _ => mul_nonneg (ha y) (sq_nonneg ‖v y‖)) ?_).trans ?_
  · intro y _
    exact (by ring : (a y * ‖v y‖) ^ 2 = a y * (a y * ‖v y‖ ^ 2)).le
  · exact mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun y _ =>
      mul_nonneg (ha y) (sq_nonneg ‖v y‖))

private theorem arrayCoupling_norm (a : ι → ι → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ x y, 0 ≤ a x y) (hr : ∀ x, ∑ y, a x y ≤ D) (hc : ∀ y, ∑ x, a x y ≤ D) :
    ‖arrayCoupling (n := n) a‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ hD fun v => ?_
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity : 0 ≤ D * ‖v‖)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_one_index, sum_one_index]
  simp only [arrayCoupling_apply]
  calc
    _ ≤ ∑ x, ∑ i : Fin n, D * ∑ y, a x y * ‖v (fun _ => (y, i))‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
        weighted_row (a x) (fun y => v (fun _ => (y, i))) (ha x) (hr x)
    _ = D * ∑ y, ∑ i : Fin n, (∑ x, a x y) * ‖v (fun _ => (y, i))‖ ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ i : Fin n, ∑ x, ∑ y, D * (a x y * ‖v (fun _ => (y, i))‖ ^ 2) :=
          Finset.sum_comm
        _ = ∑ i : Fin n, ∑ y, ∑ x, D * (a x y * ‖v (fun _ => (y, i))‖ ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hD
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hc y) (sq_nonneg _)

/-- Lift the constant coordinate matrix to square-integrable arrays. -/
noncomputable def couplingLp (ν : Measure (Config ι n)) (a : ι → ι → ℝ) :
    Lp (Arr ℂ ι n 1) 2 ν →L[ℂ] Lp (Arr ℂ ι n 1) 2 ν :=
  (arrayCoupling a).compLpL 2 ν

theorem couplingLp_apply (a : ι → ι → ℝ) (v : Lp (Arr ℂ ι n 1) 2 ν) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n 1,
      couplingLp ν a v q I = ∑ y, (a (I 0).1 y : ℂ) * v q (fun _ => (y, (I 0).2)) := by
  filter_upwards [(arrayCoupling a).coeFn_compLpL v] with q hq
  intro I
  exact (congrArg (fun u : Arr ℂ ι n 1 => u I) hq).trans (arrayCoupling_apply a _ I)

/-- The coupling on forms is the coordinate matrix followed by tangential projection. -/
noncomputable def coupling (ν : Measure (Config ι n)) (a : ι → ι → ℝ) :
    FormSp ℂ ν 1 →L[ℂ] FormSp ℂ ν 1 :=
  (formSpace ℂ ν 1).orthogonalProjectionOnto.comp
    ((couplingLp ν a).comp (formSpace ℂ ν 1).subtypeL)

theorem inner_coupling (a : ι → ι → ℝ) (u v : FormSp ℂ ν 1) :
    ⟪u, coupling ν a v⟫_ℂ = ⟪u.val, couplingLp ν a v.val⟫_ℂ :=
  (formSpace ℂ ν 1).inner_orthogonalProjectionOnto_eq_of_mem_left u _

theorem coupling_apply_le (a : ι → ι → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ x y, 0 ≤ a x y) (hr : ∀ x, ∑ y, a x y ≤ D) (hc : ∀ y, ∑ x, a x y ≤ D)
    (v : FormSp ℂ ν 1) : ‖coupling ν a v‖ ≤ D * ‖v‖ := by
  exact ((formSpace ℂ ν 1).norm_orthogonalProjectionOnto_apply_le _).trans
    (((arrayCoupling a).norm_compLp_le v.val).trans
      (mul_le_mul_of_nonneg_right (arrayCoupling_norm a hD ha hr hc) (norm_nonneg _)))

theorem coupling_eq_of_ae (a : ι → ι → ℝ) (u v : FormSp ℂ ν 1)
    (h : ∀ᵐ q ∂ν, ∀ x y i, a x y ≠ 0 → u.val q (fun _ => (y, i)) = v.val q (fun _ => (y, i))) :
    coupling ν a u = coupling ν a v := by
  have he : couplingLp ν a u.val = couplingLp ν a v.val := by
    apply Lp.ext
    filter_upwards [couplingLp_apply a u.val, couplingLp_apply a v.val, h] with q hu hv hq
    apply PiLp.ext
    intro I
    rw [hu I, hv I]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hc : a (I 0).1 y = 0
    · simp [hc]
    · rw [hq _ _ _ hc]
  exact congrArg ((formSpace ℂ ν 1).orthogonalProjectionOnto) he

end SigmaModel.ScreenWaveProof
