module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! # DriftFiniteConditional, L2248–2261.
The chart polynomial proof is copied from
`SigmaModel/Proofs/Drift/FiniteExpansion/Chart.lean`. -/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftFiniteConditionalAux

/-- A graph chart inner product separates the pole coordinate from the tangent directions. -/
private theorem chart_inner {d : ℕ} (u v : Amb d) :
    inner ℝ (driftChart u) (driftChart v) =
      Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) + inner ℝ u v := by
  simp only [driftChart, PiLp.inner_apply]
  rw [Fin.sum_univ_succ]
  simp [mul_comm]

private theorem chart_norm {d : ℕ} {v : Amb d} (hv : ‖v‖ < 1) : ‖driftChart v‖ = 1 := by
  have hnn : 0 ≤ (1 : ℝ) - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have he := chart_inner v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← pow_two, Real.sq_sqrt hnn] at he
  nlinarith [norm_nonneg (driftChart v)]

private theorem chart_smooth {d : ℕ} {k : WithTop ℕ∞} {v : Amb d} (hv : ‖v‖ < 1) :
    ContDiffAt ℝ k driftChart v := by
  have hh : ContDiffAt ℝ k (fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)) v := by
    apply ContDiffAt.sqrt
    · exact contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    · have hp : 0 < (1 : ℝ) - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      exact hp.ne'
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (d + 1) => ℝ).symm
  change ContDiffAt ℝ k (fun u : Amb d =>
    e (Fin.cons (Real.sqrt (1 - ‖u‖ ^ 2)) fun j => u j)) v
  apply e.contDiff.contDiffAt.comp v
  apply contDiffAt_pi.2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hh
  · change ContDiffAt ℝ k (fun u : Amb d => u j) v
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toContinuousLinearMap
      |> (ContinuousLinearMap.proj j).comp).contDiff.contDiffAt

/-- The conditional discrepancy is smooth at alignment since every averaged spin
has norm one there. -/
private theorem discrepancy_smooth {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    {k : WithTop ℕ∞} (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) :
    ContDiffAt ℝ k (fun z : (X → Amb d) × (Y → Amb d) =>
      driftChartDiscrepancy Q z.1 z.2) 0 := by
  let a (y : Y) (z : (X → Amb d) × (Y → Amb d)) := ∑ x, Q y x • driftChart (z.1 x)
  have ha (y : Y) : ContDiffAt ℝ k (a y) 0 := by
    unfold a
    apply ContDiffAt.sum
    intro x _
    have hp : ContDiffAt ℝ k (fun z : (X → Amb d) × (Y → Amb d) => z.1 x) 0 := by fun_prop
    have hc : ContDiffAt ℝ k (@driftChart d) ((fun z : (X → Amb d) × (Y → Amb d) =>
      z.1 x) 0) := chart_smooth (by simp)
    have hd := hc.comp (0 : (X → Amb d) × (Y → Amb d)) hp
    exact (contDiffAt_const (c := Q y x)).smul hd
  have hzero (y : Y) : a y 0 = driftChart 0 := by
    simp only [a, Prod.fst_zero, Pi.zero_apply, ← Finset.sum_smul, hQ, one_smul]
  have hnorm (y : Y) : ‖a y 0‖ = 1 := by
    rw [hzero, chart_norm (by simp : ‖(0 : Amb d)‖ < 1)]
  have hne (y : Y) : a y 0 ≠ 0 := by
    intro hz
    have hy := hnorm y
    rw [hz, norm_zero] at hy
    exact zero_ne_one hy
  change ContDiffAt ℝ k (fun z : (X → Amb d) × (Y → Amb d) =>
    (∑ y, ‖driftChart (z.2 y) - ‖a y z‖⁻¹ • a y z‖ ^ 2) / 2) 0
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro y _
  have hv : ContDiffAt ℝ k (fun z : (X → Amb d) × (Y → Amb d) => z.2 y) 0 := by fun_prop
  have hc : ContDiffAt ℝ k (@driftChart d) ((fun z : (X → Amb d) × (Y → Amb d) =>
    z.2 y) 0) := chart_smooth (by simp)
  have hv' := hc.comp (0 : (X → Amb d) × (Y → Amb d)) hv
  have hinv := ((ha y).norm ℝ (hne y)).inv (by rw [hnorm]; norm_num)
  exact (hv'.sub (hinv.smul (ha y))).norm_sq ℝ

/-- The diagonal Taylor coefficient can be computed by differentiation along the line. -/
private theorem ray_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (v : E) :
    iteratedFDeriv ℝ n (fun t : ℝ => f (t • v)) 0 (fun _ => 1) =
      iteratedFDeriv ℝ n f 0 (fun _ => v) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨U, hU, hU₀, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ (0 : E)), Set.univ_inter] at hfu
  have hgs : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have hpre : (0 : ℝ) ∈ g ⁻¹' U := by simpa only [Set.mem_preimage, map_zero] using hU₀
  have hf' : ContDiffAt ℝ n f (g 0) := by simpa only [map_zero] using hf
  have hg : ContDiffAt ℝ n (f ∘ g) 0 := hf'.comp 0 g.contDiff.contDiffAt
  have h := g.iteratedFDerivWithin_comp_right hfu hU.uniqueDiffOn hgs.uniqueDiffOn
    (x := 0) (by simpa only [map_zero] using hU₀) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hgs.uniqueDiffOn hg hpre] at h
  rw [map_zero, iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf hU₀] at h
  have he := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ =>
    D (fun _ => 1)) h
  simpa only [g, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using he

noncomputable section

/-- The coordinate polynomial of a multilinear diagonal. -/
private def diagonalPolynomial {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (B : ι → E) (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) :
    MvPolynomial ι ℝ :=
  ∑ I : Fin m → ι, MvPolynomial.C (D (fun j => B (I j))) * ∏ j, MvPolynomial.X (I j)

private theorem eval_diagonalPolynomial {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {m : ℕ} (B : ι → E) (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
    (z : ι → ℝ) :
    (diagonalPolynomial B D).eval z = D (fun _ => ∑ i, z i • B i) := by
  rw [D.map_sum (fun (_ : Fin m) (i : ι) => z i • B i)]
  simp only [diagonalPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_prod, MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro I _
  rw [D.map_smul_univ, smul_eq_mul, mul_comm]

private theorem diagonalPolynomial_degree_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (B : ι → E)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) :
    (diagonalPolynomial B D).totalDegree ≤ m := by
  classical
  unfold diagonalPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp)

private theorem chartTerm_diagonal {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (m : ℕ) (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m Q u v =
      iteratedFDeriv ℝ m (fun z : (X → Amb d) × (Y → Amb d) =>
        driftChartDiscrepancy Q z.1 z.2) 0 (fun _ => (u, v)) / m.factorial := by
  unfold driftChartTerm
  have h := ray_derivative (n := m) (discrepancy_smooth Q hQ) (u, v)
  exact congrArg (fun a : ℝ => a / m.factorial) h

/-- The discrepancy Taylor term is a polynomial in any finite list of
linear coordinates for the incident fields. -/
theorem chartTerm_polynomial {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (m : ℕ) (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    {ι : Type*} [Fintype ι] (B : ι → (X → Amb d) × (Y → Amb d)) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ m ∧ ∀ z : ι → ℝ,
      let q := ∑ i, z i • B i
      driftChartTerm m Q q.1 q.2 = p.eval z := by
  let D := iteratedFDeriv ℝ m (fun z : (X → Amb d) × (Y → Amb d) =>
    driftChartDiscrepancy Q z.1 z.2) 0
  refine ⟨MvPolynomial.C (m.factorial : ℝ)⁻¹ * diagonalPolynomial B D, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact diagonalPolynomial_degree_le B D
  · intro z q
    rw [chartTerm_diagonal m Q hQ, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      eval_diagonalPolynomial, div_eq_inv_mul]

end

end SigmaModel.DriftFiniteConditionalAux

