module

public import SigmaModel.Statements.Bg.Gauss.LogDet

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Log determinant and diagonal resolvent

Trace series and closed-walk budget (L1129, L1143–L1150, L1165–L1175).
Diagonal resolvent integrals (L1195–L1202).

The trace-series argument is adapted from balaban-lean (Apache-2.0, LICENSE),
`Balaban/Green/FinalLogDetLocal.lean` and
`Balaban/LargeField/Base/BaseFRWhiteLogDetSeries.lean`.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
-/

public section

open Matrix MeasureTheory

namespace SigmaModel.Bg

/-- The walk budget, as stated. -/
theorem LogDetWalkBudget.proof : LogDetWalkBudget.Stmt := by
  intro ι _ _ B q hq0 hq1 hB hr i
  have hpow : ∀ (k : ℕ), (∀ i j, 0 ≤ (B ^ k) i j) ∧ ∀ i, ∑ j, (B ^ k) i j ≤ q ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
    | succ k ih =>
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ => mul_nonneg (ih.1 i l) (hB l j)
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        calc _ ≤ ∑ l, (B ^ k) i l * q :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hr l) (ih.1 i l)
          _ = (∑ l, (B ^ k) i l) * q := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (ih.2 i) hq0
  have hd : ∀ k : ℕ, (B ^ (k + 1)) i i ≤ q ^ (k + 1) := fun k =>
    (Finset.single_le_sum (f := fun j => (B ^ (k + 1)) i j)
      (fun j _ => (hpow (k + 1)).1 i j) (Finset.mem_univ i)).trans ((hpow (k + 1)).2 i)
  have hb : ∀ k : ℕ, (B ^ (k + 1)) i i / ((k : ℝ) + 1) ≤ q * q ^ k := fun k => by
    refine (div_le_self ((hpow (k + 1)).1 i i)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).trans ?_
    rw [← pow_succ']; exact hd k
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hs : Summable fun k : ℕ => (B ^ (k + 1)) i i / ((k : ℝ) + 1) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg ((hpow (k + 1)).1 i i) (by positivity)) hb hg
  refine ⟨hd, hs, (hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

section TraceSeries

open Finset Polynomial Metric
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rowSumPowBound (K : Matrix ι ι ℝ) {q : ℝ} (hK : ∀ x, ∑ y, ‖K x y‖ ≤ q) :
    ∀ m : ℕ, ∀ x, ∑ y, ‖(K ^ m) x y‖ ≤ q ^ m := by
  have hq (x : ι) : 0 ≤ q := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hK x)
  intro m
  induction m with
  | zero =>
    intro x
    have : ∀ y, ‖(1 : Matrix ι ι ℝ) x y‖ = if x = y then 1 else 0 := fun y => by
      by_cases h : x = y <;> simp [Matrix.one_apply, h]
    simp [this]
  | succ m ih =>
    intro x
    rw [pow_succ]
    calc ∑ y, ‖(K ^ m * K) x y‖ ≤ ∑ y, ∑ z, ‖(K ^ m) x z‖ * ‖K z y‖ := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => norm_mul_le _ _)
      _ = ∑ z, ‖(K ^ m) x z‖ * ∑ y, ‖K z y‖ := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ z, ‖(K ^ m) x z‖ * q := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hK z) (norm_nonneg _)
      _ = (∑ z, ‖(K ^ m) x z‖) * q := by rw [Finset.sum_mul]
      _ ≤ q ^ m * q := by
          have : 0 ≤ q := hq x
          exact mul_le_mul_of_nonneg_right (ih x) this
      _ = q ^ (m + 1) := by ring

private theorem tracePowBound (K : Matrix ι ι ℝ) {q : ℝ} (hK : ∀ x, ∑ y, ‖K x y‖ ≤ q) (m : ℕ) :
    ‖(K ^ m).trace‖ ≤ Fintype.card ι * q ^ m := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖(K ^ m).diag x‖ ≤ ∑ _x : ι, q ^ m := Finset.sum_le_sum fun x _ => by
        refine le_trans ?_ (rowSumPowBound K hK m x)
        exact Finset.single_le_sum (f := fun y => ‖(K ^ m) x y‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ x)
    _ = _ := by simp


open scoped Matrix.Norms.Operator

private theorem operatorNormBound (K : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hK : ∀ x, ∑ y, ‖K x y‖ ≤ q) : ‖K‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i : ι => ∑ j, ‖K i j‖₊) ≤ q.toNNReal :=
    Finset.sup_le fun i _ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal q hq]
      simpa using hK i
  exact (NNReal.coe_le_coe.2 h).trans_eq (Real.coe_toNNReal q hq)

private theorem hasDerivAt_det_one_add_smul_zero (M : Matrix ι ι ℝ) :
    HasDerivAt (fun h : ℝ => (1 + h • M).det) M.trace 0 := by
  have e : (fun h : ℝ => (1 + h • M).det) = fun h => 1 + M.trace * h +
      ((det (1 + (X : ℝ[X]) • M.map C)).divX.divX).eval h * h ^ 2 := by
    funext h; exact Matrix.det_one_add_smul h M
  rw [e]
  set Q := (det (1 + (X : ℝ[X]) • M.map C)).divX.divX
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul M.trace).const_add 1
  have h2 := (Q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))
  convert h1.add h2 using 1
  · funext h; rfl
  · simp


private theorem detOneSubEqExp (K : Matrix ι ι ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hK : ∀ x, ∑ y, ‖K x y‖ ≤ q) :
    Summable (fun n : ℕ => (K ^ (n + 1)).trace / ((n : ℝ) + 1)) ∧
    (1 - K).det = Real.exp (-∑' n : ℕ, (K ^ (n + 1)).trace / ((n : ℝ) + 1)) := by
  set ρ : ℝ := 2 / (1 + q) with hρ
  have h1q : 0 < 1 + q := by linarith
  have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ h1q]; linarith
  have hρq : ρ * q < 1 := by
    rw [hρ, div_mul_eq_mul_div, div_lt_one h1q]; linarith
  have hρ0 : 0 < ρ := by linarith
  set c : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hKn : ‖K‖ ≤ q := operatorNormBound K hq0 hK
  have hgeom : Summable (fun n : ℕ => c * q * (ρ * q) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hρq).mul_left _
  have htr := tracePowBound K hK
  -- the series and its derivative
  let g : ℕ → ℝ → ℝ := fun n z => z ^ (n + 1) * ((K ^ (n + 1)).trace / ((n : ℝ) + 1))
  let g' : ℕ → ℝ → ℝ := fun n z => z ^ n * (K ^ (n + 1)).trace
  have hn1 : ∀ n : ℕ, ((n : ℝ) + 1) ≠ 0 := fun n => by exact_mod_cast Nat.succ_ne_zero n
  have hg : ∀ n z, HasDerivAt (g n) (g' n z) z := by
    intro n z
    have := (hasDerivAt_pow (n + 1) z).mul_const ((K ^ (n + 1)).trace / ((n : ℝ) + 1))
    convert this using 1
    simp only [g']
    push_cast
    field_simp [hn1 n]
  have hg'b : ∀ n, ∀ z ∈ Metric.ball (0 : ℝ) ρ, ‖g' n z‖ ≤ c * q * (ρ * q) ^ n := by
    intro n z hz
    have hz' : ‖z‖ ≤ ρ := (mem_ball_zero_iff.1 hz).le
    simp only [g', norm_mul, norm_pow]
    calc ‖z‖ ^ n * ‖(K ^ (n + 1)).trace‖ ≤ ρ ^ n * (c * q ^ (n + 1)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' _) (htr (n + 1)) (norm_nonneg _)
            (by positivity)
      _ = c * q * (ρ * q) ^ n := by ring
  have hS : ∀ z ∈ Metric.ball (0 : ℝ) ρ,
      HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n z) z := fun z hz =>
    hasDerivAt_tsum_of_isPreconnected hgeom Metric.isOpen_ball
      (convex_ball (0 : ℝ) ρ).isPreconnected (fun n y _ => hg n y) hg'b
      (Metric.mem_ball_self hρ0) (by simp [g]) hz
  -- the matrix side
  have hKbound : ∀ z ∈ Metric.ball (0 : ℝ) ρ, ‖z • K‖ < 1 := by
    intro z hz
    calc ‖z • K‖ ≤ ‖z‖ * ‖K‖ := norm_smul_le _ _
      _ ≤ ρ * q := mul_le_mul (mem_ball_zero_iff.1 hz).le hKn (norm_nonneg _) hρ0.le
      _ < 1 := hρq
  -- the resolvent
  have hres : ∀ z ∈ Metric.ball (0 : ℝ) ρ,
      HasSum (fun i => (z • K) ^ i) (∑' i, (z • K) ^ i) := fun z hz =>
    (summable_geometric_of_norm_lt_one (hKbound z hz)).hasSum
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℝ)
  have hLtr : ∀ A, L A = A.trace := fun A => rfl
  have hT : ∀ z ∈ Metric.ball (0 : ℝ) ρ,
      ∑' n, g' n z = ((∑' i, (z • K) ^ i) * K).trace := by
    intro z hz
    have h1 := L.hasSum ((hres z hz).mul_right K)
    refine (HasSum.tsum_eq ?_).trans (hLtr _)
    convert h1 using 1
    funext n
    simp only [g', hLtr, _root_.smul_pow, Matrix.smul_mul, Matrix.trace_smul,
      ← pow_succ, smul_eq_mul]
  -- the determinant
  have hdet : ∀ z ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt (fun μ : ℝ => (1 - μ • K).det)
      (-(1 - z • K).det * ∑' n, g' n z) z := by
    intro z hz
    set R : Matrix ι ι ℝ := ∑' i, (z • K) ^ i with hR
    have hR1 : (1 - z • K) * R = 1 := mul_neg_geom_series _ (hKbound z hz)
    set M : Matrix ι ι ℝ := -(R * K) with hM
    have hfac : ∀ μ : ℝ, 1 - μ • K = (1 - z • K) * (1 + (μ - z) • M) := by
      intro μ
      rw [hM, mul_add, mul_one, mul_smul_comm, mul_neg, ← mul_assoc, hR1, one_mul, smul_neg,
        sub_smul]
      abel
    have hP' : HasDerivAt (fun μ : ℝ => (1 + (μ - z) • M).det) M.trace z := by
      have hid : HasDerivAt (fun μ : ℝ => μ - z) 1 z := (hasDerivAt_id z).sub_const z
      have hP0 : HasDerivAt (fun h : ℝ => (1 + h • M).det) M.trace (z - z) := by
        simpa only [sub_self] using hasDerivAt_det_one_add_smul_zero M
      simpa [Function.comp_def] using
        HasDerivAt.comp (h₂ := fun h : ℝ => (1 + h • M).det) (h := fun μ : ℝ => μ - z)
          z hP0 hid
    have := hP'.const_mul (1 - z • K).det
    have e : (fun μ : ℝ => (1 - μ • K).det) = fun μ => (1 - z • K).det * (1 + (μ - z) • M).det := by
      funext μ; rw [hfac μ, Matrix.det_mul]
    rw [e]
    convert this using 1
    rw [hT z hz, hM, Matrix.trace_neg, ← hR]
    ring
  -- the constant
  have hF : ∀ z ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt
      (fun μ : ℝ => (1 - μ • K).det * Real.exp (∑' n, g n μ)) 0 z := by
    intro z hz
    have := (hdet z hz).mul (hS z hz).exp
    convert this using 1
    ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) ρ).isPreconnected
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hF z hz).deriv) (Metric.mem_ball_self hρ0)
    (show (1 : ℝ) ∈ Metric.ball (0 : ℝ) ρ by simpa using hρ1)
  have hsum : Summable (fun n : ℕ => (K ^ (n + 1)).trace / ((n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left (c * q))
      fun n => ?_
    rw [norm_div]
    have hn : (1 : ℝ) ≤ ‖((n : ℝ) + 1)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖(K ^ (n + 1)).trace‖ / ‖((n : ℝ) + 1)‖ ≤ ‖(K ^ (n + 1)).trace‖ :=
          div_le_self (norm_nonneg _) hn
      _ ≤ c * q ^ (n + 1) := htr (n + 1)
      _ = c * q * q ^ n := by ring
  refine ⟨hsum, ?_⟩
  simp only [one_smul, g, one_pow, one_mul, zero_smul, sub_zero, Matrix.det_one,
    zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, Real.exp_zero, mul_one] at hconst
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left hconst.symm

theorem LogDetSeries.proof : LogDetSeries.Stmt := by
  intro ι _ _ X q hq0 hq1 hX a
  obtain ⟨hs, he⟩ := detOneSubEqExp (-X) hq0 hq1 (by simpa [Real.norm_eq_abs] using hX)
  have hterm (n : ℕ) : ((-X) ^ (n + 1)).trace / ((n : ℝ) + 1) = -a n := by
    rw [show (-X) ^ (n + 1) = ((-1 : ℝ) ^ (n + 1)) • X ^ (n + 1) by
      rw [← neg_one_smul ℝ X, smul_pow], Matrix.trace_smul]
    simp only [a, pow_succ, smul_eq_mul]
    ring
  simp only [hterm] at hs he
  rw [sub_neg_eq_add, tsum_neg, neg_neg] at he
  exact ⟨he.symm ▸ Real.exp_pos _, hs.of_neg, by rw [he, Real.log_exp]⟩

end TraceSeries

section Resolvent

open Filter Set Topology

private theorem scalarResolvent (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => (1 + v)⁻¹ - (a + v)⁻¹) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), (1 + v)⁻¹ - (a + v)⁻¹) = Real.log a := by
  let f := fun v : ℝ => Real.log (1 + v) - Real.log (a + v)
  have hd (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) :
      HasDerivAt f ((1 + v)⁻¹ - (a + v)⁻¹) v := by
    have hv' : 0 ≤ v := hv
    have h₁ := (Real.hasDerivAt_log (x := 1 + v) (by positivity)).comp v
      ((hasDerivAt_id v).const_add 1)
    have h₂ := (Real.hasDerivAt_log (x := a + v) (by positivity)).comp v
      ((hasDerivAt_id v).const_add a)
    simpa [f, Function.comp_def, Pi.sub_def] using h₁.sub h₂
  have ht : Tendsto f atTop (𝓝 0) := by
    have ha' : Tendsto (fun v : ℝ => a + v) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have hinv : Tendsto (fun v : ℝ => (a + v)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ha'
    have hr : Tendsto (fun v : ℝ => 1 + (1 - a) * (a + v)⁻¹) atTop (𝓝 1) := by
      simpa using (hinv.const_mul (1 - a)).const_add 1
    have hl := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    have h₁ : 0 < 1 + v := by positivity
    have h₂ : 0 < a + v := by positivity
    dsimp [f]
    rw [← Real.log_div h₁.ne' h₂.ne']
    congr 1
    field_simp; ring
  have hzero : 0 - f 0 = Real.log a := by simp [f]
  rcases le_total 1 a with h | h
  · have hs (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ (1 + v)⁻¹ - (a + v)⁻¹ := by
      have hv' : 0 < v := hv
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) (by positivity)).2
        (by linarith))
    exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hs ht,
      (integral_Ioi_of_hasDerivAt_of_nonneg' hd hs ht).trans hzero⟩
  · have hs (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : (1 + v)⁻¹ - (a + v)⁻¹ ≤ 0 := by
      have hv' : 0 < v := hv
      exact sub_nonpos.mpr ((inv_le_inv₀ (by positivity) (by positivity)).2
        (by linarith))
    exact ⟨integrableOn_Ioi_deriv_of_nonpos' hd hs ht,
      (integral_Ioi_of_hasDerivAt_of_nonpos' hd hs ht).trans hzero⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem shiftInverse (A U : Matrix ι ι ℝ) (a : ι → ℝ)
    (hA : A = U * diagonal a * star U) (hU : U * star U = 1) (hU' : star U * U = 1)
    (v : ℝ) (ha : ∀ j, 0 < a j + v) :
    (A + v • (1 : Matrix ι ι ℝ))⁻¹ = U * diagonal (fun j => (a j + v)⁻¹) * star U := by
  have hshift : A + v • (1 : Matrix ι ι ℝ) =
      U * diagonal (fun j => a j + v) * star U := by
    have hc : diagonal (fun _ : ι => v) = v • (1 : Matrix ι ι ℝ) := by
      rw [← diagonal_one, ← diagonal_smul]
      congr 1
      funext j
      simp
    rw [← diagonal_add a (fun _ => v),
      Matrix.mul_add, Matrix.add_mul, ← hA, hc, mul_smul_comm, Matrix.mul_one,
      smul_mul_assoc, hU]
  have hd : diagonal (fun j => a j + v) * diagonal (fun j => (a j + v)⁻¹) =
      (1 : Matrix ι ι ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (ha j).ne'
  apply inv_eq_right_inv
  rw [hshift]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hU', Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), hd, Matrix.one_mul, hU]

theorem LogResolvent.proof : LogResolvent.Stmt := by
  intro ι _ _ A hA d
  let a := hA.isHermitian.eigenvalues
  let V := hA.isHermitian.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  have hU : U * star U = 1 := Unitary.coe_mul_star_self V
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self V
  have hdiag : A = U * diagonal a * star U := by
    simpa [a, V, U, Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
  let w := fun i j => U i j * (star U) j i
  have hrow (i : ι) : ∑ j, w i j = 1 := by
    simpa [w, Matrix.mul_apply] using congrFun (congrFun hU i) i
  have hcol (j : ι) : ∑ i, w i j = 1 := by
    simpa [w, Matrix.mul_apply, mul_comm] using congrFun (congrFun hU' j) j
  let f := fun j (v : ℝ) => (1 + v)⁻¹ - (a j + v)⁻¹
  have hf (j : ι) := scalarResolvent (a j) (hA.eigenvalues_pos j)
  have he (i : ι) : EqOn (d i) (fun v => ∑ j, w i j * f j v) (Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    have hpos (j : ι) : 0 < a j + v := add_pos (hA.eigenvalues_pos j) hv'
    change (1 + v)⁻¹ - ((A + v • (1 : Matrix ι ι ℝ))⁻¹) i i = _
    rw [shiftInverse A U a hdiag hU hU' v hpos, Matrix.mul_apply]
    simp only [mul_diagonal, f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow,
      one_mul, w]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hw (i j : ι) : IntegrableOn (fun v => w i j * f j v) (Ioi (0 : ℝ)) :=
    (hf j).1.const_mul _
  refine ⟨fun i => ?_, ?_⟩
  · exact (integrable_finsetSum _ (fun j _ => hw i j)).congr
      (ae_restrict_mem measurableSet_Ioi |>.mono (fun _ hv => (he i hv).symm))
  · have hi (i : ι) : (∫ v in Ioi (0 : ℝ), d i v) = ∑ j, w i j * Real.log (a j) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (he i)]
      rw [integral_finsetSum _ (fun j _ => hw i j)]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (hf j).2]
    simp_rw [hi]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact Real.log_prod fun j _ => (hA.eigenvalues_pos j).ne'

end Resolvent

end SigmaModel.Bg
