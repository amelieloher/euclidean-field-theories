module

public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The finite Dirichlet box energy and its differentiated drift, for the zero exterior field
at paper line 4981. -/

public section

noncomputable section

open InnerProductSpace
open scoped Gradient

namespace Phi44.Proofs.LocalApprox

open TorusRev.Infra

abbrev BoxE (S : Finset Site) := EuclideanSpace ℝ S

/-- Extend a box field by zero. -/
@[expose] def boxExtend {S : Finset Site} (a : BoxE S) (x : Site) : ℝ :=
  if hx : x ∈ S then a ⟨x, hx⟩ else 0

/-- The box Dirichlet Laplacian uses all neighbours, with exterior spins set to zero. -/
@[expose] def boxLap {S : Finset Site} (a : BoxE S) (x : S) : ℝ :=
  latticeLaplacian (boxExtend a) x.1

private theorem sum_boxExtend_shift (S : Finset Site) (a b : BoxE S) (k : Fin 4) :
    (∑ x : S, boxExtend a (x.1 + unitVec k) * b x) =
      ∑ y : S, a y * boxExtend b (y.1 - unitVec k) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset S) (fun x => x.1 + unitVec k ∈ S)
    (fun x => boxExtend a (x.1 + unitVec k) * b x)]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset S) (fun y => y.1 - unitVec k ∈ S)
    (fun y => a y * boxExtend b (y.1 - unitVec k))]
  have hleft : (∑ x ∈ Finset.univ.filter (fun x : S => ¬ x.1 + unitVec k ∈ S),
      boxExtend a (x.1 + unitVec k) * b x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [boxExtend, (Finset.mem_filter.mp hx).2]
  have hright : (∑ y ∈ Finset.univ.filter (fun y : S => ¬ y.1 - unitVec k ∈ S),
      a y * boxExtend b (y.1 - unitVec k)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [boxExtend, (Finset.mem_filter.mp hy).2]
  rw [hleft, hright, add_zero, add_zero]
  refine Finset.sum_bij (fun x hx => ⟨x.1 + unitVec k, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp [x.2]
  · intro x hx y hy he
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  · intro y hy
    refine ⟨⟨y.1 - unitVec k, (Finset.mem_filter.mp hy).2⟩, ?_, ?_⟩
    · simp [y.2]
    · exact Subtype.ext (sub_add_cancel _ _)
  · intro x hx
    simp [boxExtend, (Finset.mem_filter.mp hx).2, x.2, mul_comm]

private theorem boxExtend_inside {S : Finset Site} (a : BoxE S) (x : S) :
    boxExtend a x.1 = a x := dite_eq_left x.2

private theorem boxLap_symm {S : Finset Site} (a b : BoxE S) :
    (∑ x : S, boxLap a x * b x) = ∑ x : S, boxLap b x * a x := by
  simp only [boxLap, latticeLaplacian, Finset.sum_mul]
  calc
    _ = ∑ k : Fin 4, ∑ x : S,
        (boxExtend a (x.1 + unitVec k) + boxExtend a (x.1 - unitVec k) - 2 * a x) * b x := by
      rw [Finset.sum_comm]
      simp only [boxExtend_inside]
    _ = ∑ k : Fin 4, ∑ x : S,
        (boxExtend b (x.1 + unitVec k) + boxExtend b (x.1 - unitVec k) - 2 * b x) * a x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_boxExtend_shift S a b k, sum_boxExtend_shift S b a k]
      have hdiag : (∑ x : S, 2 * a x * b x) = ∑ x : S, 2 * b x * a x :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiag, sub_left_inj]
      simp_rw [mul_comm (a _), mul_comm (b _)]
      exact add_comm _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [boxExtend_inside]

private theorem boxExtend_shift_sq_le {S : Finset Site} (a : BoxE S) (k : Fin 4) :
    (∑ x : S, boxExtend a (x.1 + unitVec k) ^ 2) ≤ ∑ y : S, a y ^ 2 := by
  let a2 : BoxE S := WithLp.toLp 2 fun x : S => a x ^ 2
  let one : BoxE S := WithLp.toLp 2 fun _ => 1
  have he (z : Site) : boxExtend a z ^ 2 = boxExtend a2 z := by
    by_cases hz : z ∈ S <;> simp [boxExtend, hz, a2]
  simp_rw [he]
  have h := sum_boxExtend_shift S a2 one k
  change (∑ x : S, boxExtend a2 (x.1 + unitVec k) * 1) =
    ∑ y : S, a y ^ 2 * boxExtend one (y.1 - unitVec k) at h
  simp only [mul_one] at h
  rw [h]
  refine Finset.sum_le_sum fun y _ => ?_
  conv_rhs => rw [← mul_one (a y ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases hy : y.1 - unitVec k ∈ S <;> simp [boxExtend, hy, one]

private theorem boxLap_nonpos {S : Finset Site} (a : BoxE S) :
    (∑ x : S, boxLap a x * a x) ≤ 0 := by
  simp only [boxLap, latticeLaplacian, Finset.sum_mul, boxExtend_inside]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro k _
  have hab (x : S) : 2 * (boxExtend a (x.1 + unitVec k) * a x) ≤
      boxExtend a (x.1 + unitVec k) ^ 2 + a x ^ 2 := by nlinarith [sq_nonneg (boxExtend a (x.1 + unitVec k) - a x)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hab x
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hb := sum_boxExtend_shift S a a k
  have hdiag : (∑ x : S, 2 * a x * a x) = 2 * ∑ x : S, a x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hb, hdiag]
  simp_rw [mul_comm (boxExtend a (_ - unitVec k))]
  rw [← hb]
  linarith [boxExtend_shift_sq_le a k]

/-- The box energy, with Dirichlet quadratic term and the same onsite terms as on the torus. -/
@[expose] def boxPotential {S : Finset Site} (m g : ℝ) (a : BoxE S) : ℝ :=
  ∑ x : S, ((-(boxLap a x * a x) / 2 + m / 2 * a x ^ 2) + g / 4 * a x ^ 4)

private def boxEval (S : Finset Site) (x : Site) : BoxE S →L[ℝ] ℝ :=
  if hx : x ∈ S then PiLp.proj 2 (fun _ : S => ℝ) ⟨x, hx⟩ else 0

private theorem boxEval_apply {S : Finset Site} (x : Site) (a : BoxE S) :
    boxEval S x a = boxExtend a x := by
  by_cases hx : x ∈ S <;> simp [boxEval, boxExtend, hx]

private def boxLapEval (S : Finset Site) (x : S) : BoxE S →L[ℝ] ℝ :=
  ∑ k : Fin 4, (boxEval S (x.1 + unitVec k) + boxEval S (x.1 - unitVec k) - (2 : ℝ) • boxEval S x.1)

private theorem boxLapEval_apply {S : Finset Site} (x : S) (a : BoxE S) :
    boxLapEval S x a = boxLap a x := by
  simp [boxLapEval, boxLap, latticeLaplacian, boxEval_apply, two_mul]

/-- Every box potential is (C^2). -/
theorem contDiff_boxPotential {S : Finset Site} (m g : ℝ) :
    ContDiff ℝ 2 (boxPotential (S := S) m g) := by
  unfold boxPotential
  simp_rw [← boxLapEval_apply]
  fun_prop

private def boxForce {S : Finset Site} (m g : ℝ) (a : BoxE S) : BoxE S :=
  WithLp.toLp 2 fun x => -boxLap a x + m * a x + g * a x ^ 3

private theorem box_inner {S : Finset Site} (a b : BoxE S) : ⟪a, b⟫_ℝ = ∑ x, a x * b x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem boxPotential_hasFDerivAt {S : Finset Site} (m g : ℝ) (a : BoxE S) :
    HasFDerivAt (boxPotential m g) (toDual ℝ _ (boxForce m g a)) a := by
  have hp (x : S) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : S => ℝ) 2 a x
  have hl (x : S) : HasFDerivAt (fun v => boxLap v x) (boxLapEval S x) a := by
    exact ((boxLapEval S x).hasFDerivAt (x := a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (boxLapEval_apply x v).symm)
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    ((((hl x).mul (hp x)).const_mul (-1 / 2 : ℝ)).add
      (((hp x).pow 2).const_mul (m / 2))).add (((hp x).pow 4).const_mul (g / 4))
  convert hd using 1
  · funext v
    unfold boxPotential
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.mul_apply]; ring
  · ext v
    rw [toDual_apply_apply, box_inner]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, smul_eq_mul, PiLp.proj_apply, boxLapEval_apply, nsmul_eq_mul]
    have hterm (x : S) : (boxForce m g a x) * v x =
        -boxLap a x * v x + m * a x * v x + g * a x ^ 3 * v x := by
      change (-boxLap a x + m * a x + g * a x ^ 3) * v x = _
      ring
    simp_rw [hterm]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul]
    have hcalc : (∑ x : S, (boxLap a x * v x * (1 / 2) + a x * boxLap v x * (1 / 2))) =
        ∑ x : S, boxLap a x * v x := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      simp_rw [mul_comm (a _)]
      rw [boxLap_symm v a]
      ring
    simp_rw [show ∀ x : S, (1 / 2 : ℝ) * (boxLap a x * v x + a x * boxLap v x) =
      boxLap a x * v x * (1 / 2) + a x * boxLap v x * (1 / 2) from fun _ => by ring,
      show ∀ x : S, m / 2 * (2 * a x ^ 1 * v x) = m * a x * v x from fun _ => by ring,
      show ∀ x : S, g / 4 * (4 * a x ^ 3 * v x) = g * a x ^ 3 * v x from fun _ => by ring,
      hcalc]

private theorem gradient_boxPotential {S : Finset Site} (m g : ℝ) :
    ∇ (boxPotential (S := S) m g) = boxForce m g :=
  funext fun a => ((hasGradientAt_iff_hasFDerivAt).2 (boxPotential_hasFDerivAt m g a)).gradient

private def boxForceDeriv {S : Finset Site} (m g : ℝ) (a : BoxE S) : BoxE S →L[ℝ] BoxE S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun x : S =>
      -boxLapEval S x + (m + 3 * g * a x ^ 2) • PiLp.proj 2 (fun _ : S => ℝ) x)

private theorem hasFDerivAt_boxForce {S : Finset Site} (m g : ℝ) (a : BoxE S) :
    HasFDerivAt (boxForce m g) (boxForceDeriv m g a) a := by
  have hp (x : S) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : S => ℝ) 2 a x
  have hl (x : S) : HasFDerivAt (fun v => boxLap v x) (boxLapEval S x) a := by
    exact ((boxLapEval S x).hasFDerivAt (x := a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (boxLapEval_apply x v).symm)
  have hd := hasFDerivAt_pi.mpr fun x : S =>
    (((hl x).neg.add ((hp x).const_mul m)).add (((hp x).pow 3).const_mul g))
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm.toContinuousLinearMap
  have hc := e.hasFDerivAt.comp a hd
  refine HasFDerivAt.congr_fderiv (f := boxForce m g) hc ?_
  dsimp only [e]
  ext v x
  simp only [boxForceDeriv, ContinuousLinearMap.comp_apply, nsmul_eq_mul]
  norm_num
  ring

/-- Component formula for the Hessian used in the killed first variation equation. -/
theorem hess_boxPotential_apply {S : Finset Site} (m g : ℝ) (a v : BoxE S) (x : S) :
    (HelfferSjostrand.hess (boxPotential m g) a v) x =
      -boxLap v x + (m + 3 * g * a x ^ 2) * v x := by
  rw [HelfferSjostrand.hess, gradient_boxPotential, (hasFDerivAt_boxForce m g a).fderiv]
  simp [boxForceDeriv, boxLapEval_apply]

/-- The negative gradient is the drift of line 4452 on the zero extended box field. -/
theorem neg_gradient_boxPotential_apply {S : Finset Site} (m g : ℝ) (a : BoxE S) (x : S) :
    (-∇ (boxPotential m g) a) x = langevinDrift m g (boxExtend a) x.1 := by
  rw [gradient_boxPotential]
  change -(-boxLap a x + m * a x + g * a x ^ 3) = _
  simp only [langevinDrift, boxExtend_inside, boxLap]
  ring

/-- The Hessian is bounded below by the mass, uniformly over the Dirichlet box. -/
theorem boxPotential_hess {S : Finset Site} (m g : ℝ) (hg : 0 ≤ g) (a v : BoxE S) :
    -(-m) * ‖v‖ ^ 2 ≤ ⟪v, HelfferSjostrand.hess (boxPotential m g) a v⟫_ℝ := by
  rw [box_inner, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, neg_neg, hess_boxPotential_apply]
  have hid (x : S) : v x * (-boxLap v x + (m + 3 * g * a x ^ 2) * v x) =
      -(boxLap v x * v x) + m * v x ^ 2 + 3 * g * a x ^ 2 * v x ^ 2 := by ring
  simp only [hid, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpos : 0 ≤ ∑ x : S, 3 * g * a x ^ 2 * v x ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith [boxLap_nonpos v]

end Phi44.Proofs.LocalApprox
