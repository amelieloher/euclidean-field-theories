module

public import SigmaModel.Statements.Stable.Cone
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

import SigmaModel.Statements.Stable.Assembly
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import SigmaModel.Proofs.Stable.Lines.StableAxis
import SigmaModel.Proofs.Stable.Cone.Quadratic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Complex.Convex

public section

open MvPolynomial Filter Set Topology
open scoped Polynomial

namespace SigmaModel
namespace RotorQuadratic

/-! ### Homogeneous components of the collision equation -/

private theorem component_partial {σ : Type*} (j : σ) (n : ℕ) (p : MvPolynomial σ ℝ) :
    homogeneousComponent n (pderiv j p) =
      pderiv j (homogeneousComponent (n + 1) p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_pderiv, map_add, Finsupp.degree_single,
    Nat.add_right_cancel_iff]
  split_ifs <;> simp

private theorem component_axis {V : Type*} [Fintype V] {d : ℕ} (n : ℕ) (p : RotorPoly V d) :
    homogeneousComponent n (rotorAxisDeriv d p) =
      rotorAxisDeriv d (homogeneousComponent (n + 1) p) := by
  simp only [rotorAxisDeriv, rotorPartial, LinearMap.sum_apply, Derivation.coeFn_coe,
    map_sum, component_partial]

private theorem partial_commute {V : Type*} {d : ℕ} (i j : V × Fin (d + 1)) :
    Commute (rotorPartial i) (rotorPartial j) := by
  classical
  apply LinearMap.ext
  intro p
  apply MvPolynomial.ext
  intro m
  change (pderiv i (pderiv j p)).coeff m = (pderiv j (pderiv i p)).coeff m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m, mul_right_comm]

private noncomputable def secondPartials (V : Type*) (d : ℕ) :
    Submodule ℝ (Module.End ℝ (RotorPoly V d)) :=
  Submodule.span ℝ (Set.range fun jk : (V × Fin (d + 1)) × (V × Fin (d + 1)) =>
    rotorPartial jk.1 * rotorPartial jk.2)

private theorem secondPartial_mem {V : Type*} {d : ℕ} (i j : V × Fin (d + 1)) :
    rotorPartial i * rotorPartial j ∈ secondPartials V d :=
  Submodule.subset_span ⟨(i, j), rfl⟩

private theorem collision_mem {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ) :
    g.collisionOp d N δ t ∈ secondPartials V d := by
  have hb (i j : V) : rotorBondDeriv d i j ∈ secondPartials V d := by
    apply Submodule.sub_mem _ (secondPartial_mem _ _)
    exact Submodule.sum_mem _ fun _ _ => secondPartial_mem _ _
  unfold SpinGraph.collisionOp SpinGraph.deformationOp SpinGraph.bondOp
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · apply Submodule.smul_mem
    simp only [rotorAxisDeriv, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => secondPartial_mem _ _
  · apply Submodule.smul_mem
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (hb e.1 e.2)
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i i)

private theorem component_secondPartials {V : Type*} {d : ℕ}
    {D : Module.End ℝ (RotorPoly V d)} (hD : D ∈ secondPartials V d)
    (n : ℕ) (p : RotorPoly V d) :
    homogeneousComponent n (D p) = D (homogeneousComponent (n + 2) p) := by
  induction hD using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hB
    simp only [Module.End.mul_apply, rotorPartial, Derivation.coeFn_coe, component_partial]
  | zero => simp
  | add B C _ _ hB hC => simp only [LinearMap.add_apply, map_add, hB, hC]
  | smul r B _ hB => simp only [LinearMap.smul_apply, map_smul, hB]

private theorem collision_commutes_axis {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ) :
    Commute (g.collisionOp d N δ t) (rotorAxisDeriv d) := by
  have h (i : V × Fin (d + 1)) : Commute (rotorPartial i) (rotorAxisDeriv d) := by
    exact Commute.sum_right _ _ _ fun j _ => partial_commute i (j, 0)
  suffices ∀ {D : Module.End ℝ (RotorPoly V d)}, D ∈ secondPartials V d →
      Commute D (rotorAxisDeriv d) from this (collision_mem g N δ t)
  intro D hD
  induction hD using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hB
    exact (h i).mul_left (h j)
  | zero => exact Commute.zero_left _
  | add B C _ _ hB hC => exact hB.add_left hC
  | smul r B _ hB => exact hB.smul_left r

private theorem component_euler {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) (n : ℕ)
    (h₀ : homogeneousComponent n p = 0) (h₁ : homogeneousComponent (n + 1) p = 0) :
    homogeneousComponent n (rotorEuler a p) = 0 := by
  classical
  unfold rotorEuler
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp only [add_mul, map_add, homogeneousComponent_C_mul, rotorPartial,
    Derivation.coeFn_coe, component_partial, h₁, map_zero, mul_zero, add_zero]
  ext m
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hm
  swap
  · rfl
  rw [coeff_X_mul']
  split_ifs with hj
  swap
  · rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))]
  have h : p.coeff m = 0 := by
    simpa [coeff_homogeneousComponent, hm] using
      congrArg (fun q : RotorPoly V d => q.coeff m) h₀
  simp [h]

private theorem collision_lowest_component {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ) (a : V × Fin (d + 1) → ℝ)
    (m k : ℕ) (F : RotorPoly V d) (hk : 2 ≤ k)
    (hmin : ∀ j < k, homogeneousComponent j F = 0)
    (hpde : g.collisionOp d N δ t F = (1 / 2 : ℝ) • (rotorEuler a F - (m : ℝ) • F)) :
    g.collisionOp d N δ t (homogeneousComponent k F) = 0 := by
  have h := congrArg (homogeneousComponent (k - 2)) hpde
  rw [component_secondPartials (collision_mem g N δ t), Nat.sub_add_cancel hk] at h
  simpa only [map_smul, map_sub,
    component_euler a F (k - 2) (hmin _ (by omega)) (hmin _ (by omega)),
    hmin (k - 2) (by omega), smul_zero, sub_zero] using h

private theorem axis_homogeneous {V : Type*} [Fintype V] {d n : ℕ} {p : RotorPoly V d}
    (hp : p.IsHomogeneous n) : (rotorAxisDeriv d p).IsHomogeneous (n - 1) := by
  classical
  change rotorAxisDeriv d p ∈ homogeneousSubmodule _ _ (n - 1)
  simp only [rotorAxisDeriv, LinearMap.sum_apply, rotorPartial, Derivation.coeFn_coe]
  exact Submodule.sum_mem _ fun j _ => hp.pderiv

private theorem constant_component_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : eval 0 p = 0) : homogeneousComponent 0 p = 0 := by
  simpa [homogeneousComponent_zero, eval_zero, constantCoeff] using
    congrArg (C (σ := σ)) hp

private theorem linear_component_axis_zero {V : Type*} [Fintype V] {d : ℕ} {p : RotorPoly V d}
    (h₁ : eval 0 (rotorAxisDeriv d p) = 0) :
    eval (rotorAxis V d) (homogeneousComponent 1 p) = 0 := by
  have he := constant_component_zero h₁
  rw [component_axis] at he
  have hhom := homogeneousComponent_isHomogeneous 1 p
  have hX := hhom.sum_X_mul_pderiv
  -- Testing on the axis kills the transverse Euler terms.
  have hEval := congrArg (eval (rotorAxis V d)) hX
  simp only [map_sum, map_mul, eval_X, one_nsmul, rotorAxis] at hEval
  rw [← hEval, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, ite_true, one_mul, Fin.succ_ne_zero, ite_false,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [← map_sum]
  simpa [rotorAxisDeriv, rotorPartial, LinearMap.sum_apply] using
    congrArg (eval (rotorAxis V d)) he

/-! ### The lowest homogeneous component is stable -/

private theorem aeval_ofReal {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℝ) :
    aeval (fun j => (x j : ℂ)) p = (eval x p : ℂ) := by
  simpa using (comp_aeval_apply x (Algebra.ofId ℝ ℂ) p).symm

private theorem aeval_scale {σ : Type*} {p : MvPolynomial σ ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (s : ℂ) (z : σ → ℂ) :
    aeval (fun j => s * z j) p = s ^ n * aeval z p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_def, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn := hp.degree_eq_sum_deg_support hm
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hmn]
  ring

private theorem imag_axis_mem {V : Type} {d : ℕ} :
    (fun j => Complex.I * (rotorAxis V d j : ℂ)) ∈ rotorTube V d := by
  intro i
  simp [rotorAxis, Fin.succ_ne_zero]

private theorem homogeneous_axis_ne_zero {V : Type} {d n : ℕ} {p : RotorPoly V d}
    (hh : p.IsHomogeneous n) (hs : p.Stable) : eval (rotorAxis V d) p ≠ 0 := by
  intro he
  have h := hs _ (imag_axis_mem (V := V) (d := d))
  dsimp only at h
  rw [aeval_scale hh, aeval_ofReal, he, Complex.ofReal_zero, mul_zero] at h
  exact h rfl

private noncomputable def scaledSum {V : Type} {d : ℕ}
    (p : RotorPoly V d) (k : ℕ) (r : ℝ) (z : V × Fin (d + 1) → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (p.totalDegree + 1),
    (r : ℂ) ^ (n - k) * aeval z (homogeneousComponent n p)

private theorem scaledSum_at_zero {V : Type} {d : ℕ}
    (p : RotorPoly V d) (k : ℕ) (hk : k ≤ p.totalDegree)
    (hmin : ∀ n < k, homogeneousComponent n p = 0) (z : V × Fin (d + 1) → ℂ) :
    scaledSum p k 0 z = aeval z (homogeneousComponent k p) := by
  unfold scaledSum
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp
  · intro n _ hn
    rcases lt_or_gt_of_ne hn with h | h
    · simp [hmin n h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]

private theorem scaledSum_mul {V : Type} {d : ℕ}
    (p : RotorPoly V d) (k : ℕ)
    (hmin : ∀ n < k, homogeneousComponent n p = 0) (r : ℝ) (z : V × Fin (d + 1) → ℂ) :
    (r : ℂ) ^ k * scaledSum p k r z = aeval (fun j => (r : ℂ) * z j) p := by
  rw [scaledSum, Finset.mul_sum]
  conv_rhs => rw [← sum_homogeneousComponent p]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [aeval_scale (homogeneousComponent_isHomogeneous n p)]
  by_cases h : k ≤ n
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · simp [hmin n (Nat.lt_of_not_ge h)]

private theorem scaledSum_stable {V : Type} {d : ℕ}
    {p : RotorPoly V d} (hp : p.Stable) (k : ℕ)
    (hmin : ∀ n < k, homogeneousComponent n p = 0) (r : ℝ) (hr : 0 < r) :
    RotorStable (scaledSum p k r) := by
  intro z hz hz₀
  have ht : (fun j => (r : ℂ) * z j) ∈ rotorTube V d := by
    intro i
    obtain ⟨hi, hi'⟩ := hz i
    change 0 < ((r : ℂ) * z (i, 0)).im ∧
      ∑ j : Fin d, ((r : ℂ) * z (i, j.succ)).im ^ 2 < ((r : ℂ) * z (i, 0)).im ^ 2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_pow, ← Finset.mul_sum]
    exact ⟨mul_pos hr hi, mul_lt_mul_of_pos_left hi' (pow_pos hr _)⟩
  apply hp _ ht
  change aeval (fun j => (r : ℂ) * z j) p = 0
  rw [← scaledSum_mul p k hmin, hz₀, mul_zero]

private theorem scaledSum_differentiable {V : Type} [Fintype V] {d : ℕ}
    (p : RotorPoly V d) (k : ℕ) (r : ℝ) : Differentiable ℂ (scaledSum p k r) := by
  unfold scaledSum
  exact Differentiable.fun_sum fun n _ =>
    (differentiable_rotorPoly_aeval (homogeneousComponent n p)).const_mul _

private theorem scaledSum_continuous {V : Type} [Fintype V] {d : ℕ}
    (p : RotorPoly V d) (k : ℕ) : Continuous (Function.uncurry (scaledSum p k)) := by
  unfold Function.uncurry scaledSum
  refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ ?_
  · exact (Complex.continuous_ofReal.comp continuous_fst).pow _
  · exact (differentiable_rotorPoly_aeval (homogeneousComponent n p)).continuous.comp
      continuous_snd

private theorem lowest_component_stable {V : Type} [Fintype V] {d : ℕ}
    {p : RotorPoly V d} (hp : p.Stable) (k : ℕ) (hk : homogeneousComponent k p ≠ 0)
    (hmin : ∀ n < k, homogeneousComponent n p = 0) :
    RotorPoly.Stable (homogeneousComponent k p) := by
  have hkd : k ≤ p.totalDegree := by
    by_contra! h
    exact hk (homogeneousComponent_eq_zero _ _ h)
  let G (r : ℝ) : C(V × Fin (d + 1) → ℂ, ℂ) :=
    ⟨scaledSum p k r, (scaledSum_differentiable p k r).continuous⟩
  have hG : Continuous G :=
    ContinuousMap.continuous_of_continuous_uncurry _ (scaledSum_continuous p k)
  have hlim : TendstoLocallyUniformly (scaledSum p k) (scaledSum p k 0) (𝓝[>] (0 : ℝ)) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((hG.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), RotorStable (scaledSum p k r) :=
    eventually_mem_nhdsWithin.mono fun r hr => scaledSum_stable hp k hmin r hr
  obtain ⟨w, hw⟩ := exists_rotorPoly_aeval_ne_zero hk
  have hw' : scaledSum p k 0 w ≠ 0 := by rwa [scaledSum_at_zero p k hkd hmin]
  intro z hz
  change aeval z (homogeneousComponent k p) ≠ 0
  rw [← scaledSum_at_zero p k hkd hmin]
  exact Bg.HurwitzTube.proof _ (isOpen_rotorTube V d) _ _
    (scaledSum_differentiable p k) hlim hs ⟨w, hw'⟩ z hz

/-! ### Longitudinal differentiation -/

private noncomputable def axisLine {V : Type} {d : ℕ} (z : V × Fin (d + 1) → ℂ) :
    RotorPoly V d →ₐ[ℝ] ℂ[X] :=
  aeval fun j => Polynomial.C (z j) + Polynomial.C (rotorAxis V d j : ℂ) * Polynomial.X

private theorem eval_axisLine {V : Type} {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) (p : RotorPoly V d) (s : ℂ) :
    (axisLine z p).eval s = aeval (fun j => z j + s * (rotorAxis V d j : ℂ)) p := by
  rw [← Polynomial.coe_aeval_eq_eval, axisLine, ← AlgHom.restrictScalars_apply ℝ, comp_aeval_apply]
  congr 2
  funext j
  simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, mul_comm s]
  rfl

private theorem axisDeriv_apply {V : Type} [Fintype V] {d : ℕ} (p : RotorPoly V d) :
    rotorAxisDeriv d p = ∑ i : V, pderiv (i, (0 : Fin (d + 1))) p := by
  simp only [rotorAxisDeriv, rotorPartial, LinearMap.sum_apply, Derivation.coeFn_coe]

private theorem axisDeriv_X {V : Type} [Fintype V] {d : ℕ} (j : V × Fin (d + 1)) :
    rotorAxisDeriv d (X j : RotorPoly V d) = C (rotorAxis V d j) := by
  classical
  rw [axisDeriv_apply]
  obtain ⟨i, a⟩ := j
  by_cases h : a = 0
  · subst a
    rw [Finset.sum_eq_single i]
    · simp [rotorAxis]
    · intro k _ hk
      exact pderiv_X_of_ne (fun hki => hk (congrArg Prod.fst hki).symm)
    · simp
  · simp only [rotorAxis, h, ite_false, map_zero]
    exact Finset.sum_eq_zero fun k _ =>
      pderiv_X_of_ne (fun hj => h (congrArg Prod.snd hj))

private theorem derivative_axisLine {V : Type} [Fintype V] {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) (p : RotorPoly V d) :
    (axisLine z p).derivative = axisLine z (rotorAxisDeriv d p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [axisLine, axisDeriv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hmul : rotorAxisDeriv d (p * X j) =
        rotorAxisDeriv d p * X j + p * rotorAxisDeriv d (X j) := by
      simp only [axisDeriv_apply, pderiv_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
    have hj : (axisLine z (X j)).derivative = axisLine z (rotorAxisDeriv d (X j)) := by
      simp [axisDeriv_X, axisLine]
    rw [map_mul, Polynomial.derivative_mul, hp, hj, hmul, map_add, map_mul, map_mul]

private theorem coeff_prod_degree {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (w : ι → ℕ)
    (h : ∀ j ∈ s, (f j).natDegree ≤ w j) :
    (∏ j ∈ s, f j).coeff (∑ j ∈ s, w j) = ∏ j ∈ s, (f j).coeff (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs (i : ι) (hi : i ∈ s) := h i (Finset.mem_insert_of_mem hi)
    have hp := (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum hs)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h j (Finset.mem_insert_self j s)) hp, ih hs]

private theorem coeff_axisLine {V : Type} {d n : ℕ} {p : RotorPoly V d}
    (hp : p.IsHomogeneous n) (z : V × Fin (d + 1) → ℂ) :
    (axisLine z p).coeff n = (eval (rotorAxis V d) p : ℂ) := by
  rw [← aeval_ofReal]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  change Polynomial.lcoeff ℂ n _ = _
  simp only [map_sum]
  change (∑ m ∈ p.support, (axisLine z (monomial m (p.coeff m))).coeff n) = _
  apply Finset.sum_congr rfl
  intro m hm
  let L := fun j => Polynomial.C (z j) + Polynomial.C (rotorAxis V d j : ℂ) * Polynomial.X
  have hL (j) : (L j).natDegree ≤ 1 := by
    dsimp [L]
    rw [add_comm, Polynomial.natDegree_add_C]
    exact Polynomial.natDegree_C_mul_le _ _ |>.trans Polynomial.natDegree_X_le
  have hcoeff (j) : (L j).coeff 1 = (rotorAxis V d j : ℂ) := by
    simp [L, Polynomial.coeff_add]
  rw [axisLine, aeval_monomial, aeval_monomial]
  change (Polynomial.C (p.coeff m : ℂ) * ∏ j ∈ m.support, L j ^ m j).coeff n =
    (p.coeff m : ℂ) * ∏ j ∈ m.support, (rotorAxis V d j : ℂ) ^ m j
  rw [Polynomial.coeff_C_mul, hp.degree_eq_sum_deg_support hm,
    coeff_prod_degree _ _ _ (fun j _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m j) (hL j)))]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simpa only [mul_one, hcoeff] using
    (Polynomial.coeff_pow_of_natDegree_le (m := m j) (hL j))

private theorem axis_translate_mem {V : Type} {d : ℕ} {z : V × Fin (d + 1) → ℂ}
    (hz : z ∈ rotorTube V d) {s : ℂ} (hs : 0 ≤ s.im) :
    (fun j => z j + s * (rotorAxis V d j : ℂ)) ∈ rotorTube V d := by
  intro i
  obtain ⟨hi, hi'⟩ := hz i
  simp only [rotorAxis, Fin.succ_ne_zero, ite_true, ite_false, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, Complex.add_im]
  exact ⟨lt_of_lt_of_le hi (le_add_of_nonneg_right hs),
    hi'.trans_le (pow_le_pow_left₀ hi.le (le_add_of_nonneg_right hs) _)⟩

private theorem axis_stable {V : Type} [Fintype V] {d n : ℕ} {p : RotorPoly V d}
    (hh : p.IsHomogeneous (n + 1)) (hp : p.Stable) : (rotorAxisDeriv d p).Stable := by
  intro z hz
  let L := axisLine z p
  have hcoeff := coeff_axisLine hh z
  have hn : L.coeff (n + 1) ≠ 0 :=
    hcoeff.trans_ne (Complex.ofReal_ne_zero.mpr (homogeneous_axis_ne_zero hh hp))
  have hdeg : 0 < L.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    ((Nat.succ_pos n).trans_le (Polynomial.le_natDegree_of_ne_zero hn))
  have hderiv : L.derivative ≠ 0 := by
    have h : L.derivative.coeff n ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      exact mul_ne_zero hn (by exact_mod_cast (Nat.succ_ne_zero n))
    exact fun he => h (by simp [he])
  have hneg : L.rootSet ℂ ⊆ {s : ℂ | s.im < 0} := by
    intro s hs
    have hroot := (Polynomial.mem_rootSet.mp hs).2
    rw [Polynomial.coe_aeval_eq_eval, eval_axisLine] at hroot
    exact lt_of_not_ge fun him => hp _ (axis_translate_mem hz him) hroot
  intro hzero
  have hroot : (0 : ℂ) ∈ L.derivative.rootSet ℂ := by
    refine Polynomial.mem_rootSet.mpr ⟨hderiv, ?_⟩
    rw [Polynomial.coe_aeval_eq_eval, derivative_axisLine, eval_axisLine]
    simpa using hzero
  have hconv := Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hroot
  have hlt := convexHull_min hneg (convex_halfSpace_im_lt 0) hconv
  exact (lt_irrefl (0 : ℝ)) (show (0 : ℂ).im < 0 from hlt)

private theorem axis_iterate_quadratic {V : Type} [Fintype V] {d : ℕ}
    (n : ℕ) (p : RotorPoly V d) (hh : p.IsHomogeneous (n + 2)) (hp : p.Stable) :
    ((rotorAxisDeriv d ^ n) p).IsHomogeneous 2 ∧ ((rotorAxisDeriv d ^ n) p).Stable := by
  induction n generalizing p with
  | zero => simpa using And.intro hh hp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (axis_homogeneous hh) (axis_stable hh hp)

/-! ### Signs of the normalized quadratic -/

private theorem quadratic_axisLine {V : Type} {d : ℕ} {G : RotorPoly V d}
    {B : ((V × Fin (d + 1)) → ℝ) →ₗ[ℝ] ((V × Fin (d + 1)) → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ x y, B x y = B y x) (hd : ∀ x, B x x = eval x G)
    (hn : eval (rotorAxis V d) G = 1) (x : V × Fin (d + 1) → ℝ) :
    axisLine (fun j => (x j : ℂ)) G =
      Polynomial.X ^ 2 + Polynomial.C (2 * (B (rotorAxis V d) x : ℂ)) * Polynomial.X +
        Polynomial.C (B x x : ℂ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro _ ⟨r, rfl⟩
  have hf : (fun j => (x j : ℂ) + (r : ℂ) * (rotorAxis V d j : ℂ)) =
      fun j => ((x + r • rotorAxis V d) j : ℂ) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul]
  change (axisLine (fun j => (x j : ℂ)) G).eval (r : ℂ) = _
  rw [eval_axisLine, hf, aeval_ofReal, ← hd]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs x (rotorAxis V d), hd (rotorAxis V d), hn, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem discriminant_nonneg {b c : ℝ}
    (hroot : ∀ s : ℂ, s ^ 2 + 2 * (b : ℂ) * s + (c : ℂ) = 0 → s.im = 0) :
    0 ≤ b ^ 2 - c := by
  by_contra! h
  let r := Real.sqrt (c - b ^ 2)
  have hr : 0 < r := Real.sqrt_pos_of_pos (by linarith)
  have hr₂ : (r : ℂ) ^ 2 = (c : ℂ) - (b : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ c - b ^ 2 by linarith)
  let s : ℂ := -(b : ℂ) + Complex.I * (r : ℂ)
  have hs : s ^ 2 + 2 * (b : ℂ) * s + (c : ℂ) = 0 := by
    dsimp only [s]
    calc
      _ = Complex.I ^ 2 * (r : ℂ) ^ 2 + (c : ℂ) - (b : ℂ) ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq, hr₂]; ring
  have hz : r = 0 := by simpa [s, Complex.mul_im] using hroot s hs
  exact hr.ne' hz

private theorem imag_shift_mem {V : Type} {d : ℕ} {x : V × Fin (d + 1) → ℝ}
    (hx : x ∈ rotorCone V d) {r : ℝ} (hr : 0 < r) :
    (fun j => Complex.I * ((x + r • rotorAxis V d) j : ℂ)) ∈ rotorTube V d := by
  intro i
  obtain ⟨hi, hi'⟩ := hx i
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
    one_mul, mul_one, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rotorAxis,
    Fin.succ_ne_zero, ite_true, ite_false, mul_zero, add_zero]
  exact ⟨add_pos_of_nonneg_of_pos hi hr,
    hi'.trans_lt (pow_lt_pow_left₀ (lt_add_of_pos_right _ hr) hi (by decide))⟩

private theorem eval_axis_shift_ne {V : Type} {d n : ℕ} {G : RotorPoly V d}
    (hh : G.IsHomogeneous n) (hs : G.Stable) {x : V × Fin (d + 1) → ℝ}
    (hx : x ∈ rotorCone V d) {r : ℝ} (hr : 0 < r) :
    eval (x + r • rotorAxis V d) G ≠ 0 := by
  intro hzero
  have h := hs _ (imag_shift_mem hx hr)
  dsimp only at h
  rw [aeval_scale hh, aeval_ofReal, hzero, Complex.ofReal_zero, mul_zero] at h
  exact h rfl

private theorem cone_quad_of_stable {V : Type} {d : ℕ} {G : RotorPoly V d}
    (hh : G.IsHomogeneous 2) (hn : eval (rotorAxis V d) G = 1) (hg : G.Stable) :
    RotorConeQuadratic G := by
  obtain ⟨B, hs, hd⟩ := RotorCone.exists_bilinear hh
  have hline (x : V × Fin (d + 1) → ℝ) (s : ℂ) :
      aeval (fun j => (x j : ℂ) + s * (rotorAxis V d j : ℂ)) G =
        s ^ 2 + 2 * (B (rotorAxis V d) x : ℂ) * s + (B x x : ℂ) := by
    rw [← eval_axisLine, quadratic_axisLine hs hd hn]
    simp
  have hdisc (x : V × Fin (d + 1) → ℝ) : 0 ≤ B (rotorAxis V d) x ^ 2 - B x x :=
    discriminant_nonneg (fun s hs => RotorStableAxis.proof d V G hg x s ((hline x s).trans hs))
  refine ⟨hh, hn, ?_, ?_⟩
  · intro x
    rw [RotorCone.polar_eq hs hd, ← hd]
    exact sub_nonneg.mp (hdisc x)
  · intro x hx
    rw [RotorCone.polar_eq hs hd, ← hd]
    let b := B (rotorAxis V d) x
    let r := Real.sqrt (b ^ 2 - B x x)
    have hr := Real.sqrt_nonneg (b ^ 2 - B x x)
    have hr₂ : r ^ 2 = b ^ 2 - B x x := Real.sq_sqrt (hdisc x)
    have hle : r ≤ b := by
      by_contra! h
      have hzero : aeval (fun j => (x j : ℂ) + ((r - b : ℝ) : ℂ) *
          (rotorAxis V d j : ℂ)) G = 0 := by
        rw [hline]
        have hr₂' : (r : ℂ) ^ 2 = (b : ℂ) ^ 2 - (B x x : ℂ) := by exact_mod_cast hr₂
        change ((r - b : ℝ) : ℂ) ^ 2 + 2 * (b : ℂ) * ((r - b : ℝ) : ℂ) + _ = 0
        push_cast
        calc
          _ = (r : ℂ) ^ 2 - (b : ℂ) ^ 2 + (B x x : ℂ) := by ring
          _ = 0 := by rw [hr₂']; ring
      apply eval_axis_shift_ne hh hg hx (sub_pos.mpr h)
      apply Complex.ofReal_eq_zero.mp
      rw [← aeval_ofReal]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul] using hzero
    refine ⟨?_, hr.trans hle⟩
    have hp := pow_le_pow_left₀ hr hle 2
    linarith only [hr₂, hp]

private theorem exists_lowest {V : Type} {d : ℕ} {F : RotorPoly V d} (hF : F.Stable) :
    ∃ k, homogeneousComponent k F ≠ 0 ∧ ∀ j < k, homogeneousComponent j F = 0 := by
  classical
  have hne : F ≠ 0 := fun h => hF _ imag_axis_mem (by simp [h])
  have hex : ∃ k, homogeneousComponent k F ≠ 0 := by
    by_contra! h
    apply hne
    rw [← sum_homogeneousComponent F]
    simp [h]
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun _ hj => not_not.mp (Nat.find_min hex hj)⟩

private theorem lowest_degree_ge_two {V : Type} [Fintype V] {d : ℕ}
    {F : RotorPoly V d} {k : ℕ} (h₀ : eval 0 F = 0)
    (h₁ : eval 0 (rotorAxisDeriv d F) = 0) (hn : homogeneousComponent k F ≠ 0)
    (hs : RotorPoly.Stable (homogeneousComponent k F)) : 2 ≤ k := by
  by_contra! hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · exact hn (constant_component_zero h₀)
  · exact homogeneous_axis_ne_zero (homogeneousComponent_isHomogeneous _ _) hs
      (linear_component_axis_zero h₁)

end RotorQuadratic

theorem RotorCollisionQuadratic.proof : RotorCollisionQuadratic.Stmt := by
  intro d V _ g N δ t F a m hs h₀ h₁ hpde
  obtain ⟨k, hk, hmin⟩ := RotorQuadratic.exists_lowest hs
  have hsmin := RotorQuadratic.lowest_component_stable hs k hk hmin
  have hk₂ := RotorQuadratic.lowest_degree_ge_two h₀ h₁ hk hsmin
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk₂
  have hc := RotorQuadratic.collision_lowest_component g N δ t a m (2 + n) F
    (by omega) hmin hpde
  let H := (rotorAxisDeriv d ^ n) (homogeneousComponent (2 + n) F)
  have hh : H.IsHomogeneous 2 ∧ H.Stable := by
    apply RotorQuadratic.axis_iterate_quadratic n _ _ hsmin
    rw [Nat.add_comm n 2]
    exact homogeneousComponent_isHomogeneous _ _
  have hH : g.collisionOp d N δ t H = 0 := by
    have hcomm := (RotorQuadratic.collision_commutes_axis (d := d) g N δ t).pow_right n
    have heq := LinearMap.congr_fun hcomm.eq (homogeneousComponent (2 + n) F)
    simpa only [H, Module.End.mul_apply, hc, map_zero] using heq
  let c := (eval (rotorAxis V d) H)⁻¹
  have he := RotorQuadratic.homogeneous_axis_ne_zero hh.1 hh.2
  refine ⟨C c * H, RotorQuadratic.cone_quad_of_stable ?_ ?_ ?_, ?_⟩
  · exact hh.1.C_mul c
  · simp only [map_mul, eval_C, c, inv_mul_cancel₀ he]
  · intro z hz
    change aeval z (C c * H) ≠ 0
    rw [map_mul, aeval_C, Complex.coe_algebraMap]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero he)) (hh.2 z hz)
  · rw [C_mul', map_smul, hH, smul_zero]

end SigmaModel
