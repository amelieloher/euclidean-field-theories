module

public import SigmaModel.Proofs.Mob.RadialReduction.TensorProduct
public import SigmaModel.Proofs.Spin.Contraction.LawRotation
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Contracting the radial monomials
L5188–L5192 and L5237. Pairwise contractions of the tensor slots commute with
orthogonal maps and give the usual radial monomials on tensor powers.
-/

public section

namespace SigmaModel.MobRadialReduction

open Bg SpinContraction
open scoped RealInnerProductSpace

noncomputable section

/-- The Euclidean metric as a rank-two tensor. -/
def metricTensor (n : ℕ) : Tensor n 2 :=
  WithLp.toLp 2 fun I => if I 0 = I 1 then 1 else 0

private theorem rotation_rows {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (i j : Fin n) :
    ∑ a, g (EuclideanSpace.single a 1) i * g (EuclideanSpace.single a 1) j =
      if i = j then 1 else 0 := by
  let e := fun i : Fin n => (EuclideanSpace.single i 1 : Amb n)
  have he (a i : Fin n) : g (e a) i = g.symm (e i) a := by
    have h := g.inner_map_eq_flip (e a) (e i)
    simpa [e,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h
  simp_rw [show ∀ a : Fin n, g (EuclideanSpace.single a 1) i = g.symm (e i) a from fun a => he a i,
    show ∀ a : Fin n, g (EuclideanSpace.single a 1) j = g.symm (e j) a from fun a => he a j]
  calc
    _ = inner ℝ (g.symm (e j)) (g.symm (e i)) := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply]
    _ = inner ℝ (e j) (e i) := g.symm.inner_map_map _ _
    _ = _ := by simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

theorem metricTensor_rotate {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    tensorRot g (metricTensor n) = metricTensor n := by
  classical
  ext I
  change (∑ J : Fin 2 → Fin n, (if J 0 = J 1 then (1:ℝ) else 0) *
    ∏ a, g (EuclideanSpace.single (J a) 1) (I a)) = _
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv,Fin.prod_univ_two]
  change (∑ x : Fin n, ∑ y : Fin n, (if x=y then (1:ℝ) else 0) *
    (g (EuclideanSpace.single x 1) (I 0) * g (EuclideanSpace.single y 1) (I 1))) =
    if I 0 = I 1 then 1 else 0
  simp only [ite_mul,one_mul,zero_mul]
  calc
    _ = ∑ x : Fin n, g (EuclideanSpace.single x 1) (I 0) *
        g (EuclideanSpace.single x 1) (I 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_ite_eq]
      simp
    _ = _ := rotation_rows g (I 0) (I 1)

/-- Inserting the metric on two slots, as a continuous linear map. -/
def insertMetric {n a c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin 2) :
    Tensor n a →L[ℝ] Tensor n c :=
  (tensorJoinCLM e).flip (metricTensor n)

/-- Contract two slots using the Euclidean metric. -/
def pairTrace {n a c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin 2) :
    Tensor n c →L[ℝ] Tensor n a :=
  (insertMetric e).adjoint

theorem pairTrace_rotate {n a c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin 2)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Tensor n c) :
    pairTrace e (tensorRot g v) = tensorRot g (pairTrace e v) := by
  let R := tensorRotationIsometry (l := a) g
  have hs : Function.Surjective R :=
    LinearMap.injective_iff_surjective.mp R.injective
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := hs w
  change inner ℝ (pairTrace e (tensorRot g v)) (tensorRot g z) =
    inner ℝ (tensorRot g (pairTrace e v)) (tensorRot g z)
  have ht (x : Tensor n a) : insertMetric e (tensorRot g x) =
      tensorRot g (insertMetric e x) := by
    simp only [insertMetric,ContinuousLinearMap.flip_apply,tensorJoinCLM_apply]
    calc
      _ = tensorJoin e (tensorRot g x) (tensorRot g (metricTensor n)) := by
        rw [metricTensor_rotate]
      _ = _ := tensorJoin_rotate _ _ _ _
  rw [pairTrace,ContinuousLinearMap.adjoint_inner_left,ht]
  rw [show inner ℝ (tensorRot g v) (tensorRot g (insertMetric e z)) =
    inner ℝ v (insertMetric e z) from (tensorRotationIsometry (l := c) g).inner_map_map _ _]
  rw [show inner ℝ (tensorRot g ((insertMetric e).adjoint v)) (tensorRot g z) =
    inner ℝ ((insertMetric e).adjoint v) z from R.inner_map_map _ _]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

private theorem power_metric_inner {n : ℕ} (v : Amb n) :
    inner ℝ (tensorPow 2 v) (metricTensor n) = ‖v‖^2 := by
  classical
  rw [PiLp.inner_apply]
  change (∑ J : Fin 2 → Fin n, (if J 0 = J 1 then (1:ℝ) else 0) *
    ∏ a, v (J a)) = _
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp,Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv,Fin.prod_univ_two]
  change (∑ x : Fin n, ∑ y : Fin n, (if x=y then (1:ℝ) else 0)* (v x*v y)) = _
  simp only [ite_mul,one_mul,zero_mul]
  calc
    _ = ∑ x : Fin n, (v x)^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_ite_eq]
      simp [pow_two]
    _ = _ := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Real.norm_eq_abs,sq_abs]

/-- Contracting two slots of a tensor power multiplies it by the squared length. -/
theorem pairTrace_power {n a c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin 2) (v : Amb n) :
    pairTrace e (tensorPow c v) = ‖v‖^2 • tensorPow a v := by
  apply ext_inner_right ℝ
  intro z
  rw [pairTrace,ContinuousLinearMap.adjoint_inner_left,insertMetric,
    ContinuousLinearMap.flip_apply,tensorJoinCLM_apply]
  rw [← tensorJoin_power e v,tensorJoin_inner,power_metric_inner,real_inner_smul_left]
  ring

private def lastPair (d : ℕ) : Fin (2*(d+1)+1) ≃ Fin (2*d+1) ⊕ Fin 2 :=
  (finCongr (show 2*(d+1)+1 = (2*d+1)+2 by omega)).trans finSumFinEquiv.symm

/-- The single tensor slot, expressed by its ordinary vector coordinates. -/
def radialDegreeOne (n : ℕ) : Amb n ≃ₗᵢ[ℝ] Tensor n 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n)).symm

/-- The contraction for the monomial `‖x‖^(2*d) • x`. -/
def radialContract (n : ℕ) : (d : ℕ) → Tensor n (2*d+1) →L[ℝ] Amb n
  | 0 => (radialDegreeOne n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | d+1 => (radialContract n d).comp (pairTrace (lastPair d))

private theorem degree_one_power {n : ℕ} (v : Amb n) :
    tensorPow 1 v = radialDegreeOne n v := by
  ext I
  change (∏ a : Fin 1, v (I a)) = v (I default)
  exact Fin.prod_univ_one _

/-- The contracted tensor power is the radial monomial. -/
theorem radialContract_power {n : ℕ} (d : ℕ) (v : Amb n) :
    radialContract n d (tensorPow (2*d+1) v) = (‖v‖^2)^d • v := by
  induction d with
  | zero =>
    change (radialDegreeOne n).symm (tensorPow 1 v) = (‖v‖^2)^0 • v
    rw [degree_one_power,LinearIsometryEquiv.symm_apply_apply,pow_zero,one_smul]
  | succ d ih =>
    rw [radialContract,ContinuousLinearMap.comp_apply,pairTrace_power,map_smul,ih,
      smul_smul, mul_comm (‖v‖^2), ← pow_succ]

/-- A radial contraction is equivariant for the full tensor orthogonal action. -/
theorem radialContract_rotate {n : ℕ} (d : ℕ) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : Tensor n (2*d+1)) :
    radialContract n d (tensorRot g v) = g (radialContract n d v) := by
  induction d with
  | zero =>
    have he : v = tensorPow 1 ((radialDegreeOne n).symm v) := by
      rw [degree_one_power,LinearIsometryEquiv.apply_symm_apply]
    nth_rw 1 [he]
    have hrot : tensorRot g (tensorPow 1 ((radialDegreeOne n).symm v)) =
        tensorPow 1 (g ((radialDegreeOne n).symm v)) :=
      (Bg.Harmonics.spinPower_rotate (l := 1) g _).symm
    rw [hrot]
    change (radialContract n 0) (tensorPow (2*0+1) (g ((radialDegreeOne n).symm v))) =
      g ((radialDegreeOne n).symm v)
    rw [radialContract_power,pow_zero,one_smul]
  | succ d ih =>
    simp only [radialContract,ContinuousLinearMap.comp_apply,pairTrace_rotate,ih]

/-- Expand the Taylor polynomial into a finite sum of contractions of odd
tensor powers. -/
theorem radial_polynomial_tensor {n : ℕ} (r : ℕ) (c : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, ∀ x : Amb n,
      (∑ j ∈ Finset.range (r+1), c j*(‖x‖^2-1)^j) • x =
      ∑ j ∈ Finset.range (r+1), a j • radialContract n j (tensorPow (2*j+1) x) := by
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (r+1),
    Polynomial.C (c j)*(Polynomial.X-Polynomial.C 1)^j
  have hP : P.natDegree ≤ r := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C,zero_add]
    refine le_trans Polynomial.natDegree_pow_le ?_
    have h : (Polynomial.X-Polynomial.C (1:ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ h).trans
      (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨P.coeff,fun x => ?_⟩
  have he := Polynomial.eval_eq_sum_range' (n := r+1) (by omega : P.natDegree < r+1) (‖x‖^2)
  have heval : P.eval (‖x‖^2) = ∑ j ∈ Finset.range (r+1), c j*(‖x‖^2-1)^j := by
    simp [P,Polynomial.eval_finsetSum]
  rw [heval] at he
  rw [he,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [radialContract_power,smul_smul]

/-- A product of individual vector factors in their prescribed tensor slots. -/
def tensorTuple {n d : ℕ} (v : Fin d → Amb n) : Tensor n d :=
  WithLp.toLp 2 fun I => ∏ a, v a (I a)

@[simp] theorem tensorTuple_apply {n d : ℕ} (v : Fin d → Amb n) (I : Fin d → Fin n) :
    tensorTuple v I = ∏ a, v a (I a) := by
  unfold tensorTuple
  rfl

/-- Expanding a tensor power of a finite weighted sum produces the tuple
average of L5192, including all repetitions. -/
theorem tensorPow_weighted_sum {n d : ℕ} {S : Type} [Fintype S]
    (v : S → Amb n) (c : S → ℝ) :
    tensorPow d (∑ x, c x • v x) =
      ∑ τ : Fin d → S, (∏ a, c (τ a)) • tensorTuple (fun a => v (τ a)) := by
  ext I
  change (∏ a, (∑ x, c x • v x) (I a)) =
    (∑ τ : Fin d → S, (∏ a, c (τ a)) • tensorTuple (fun a => v (τ a))) I
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro τ _
  change (∏ i, c (τ i)*v (τ i) (I i)) =
    (∏ i, c (τ i))*(∏ i, v (τ i) (I i))
  exact Finset.prod_mul_distrib

end

end SigmaModel.MobRadialReduction
