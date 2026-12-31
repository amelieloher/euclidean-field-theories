module

public import YMFlow.M456.Proofs.RootComparisons.Deriv
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: the Lie gradient of `F_{p,ξ}` at `U^♮`

From the value bound `Fpxi_model` along the lines `t ↦ tY`: the derivative differs from `f_{p,ξ}(e')` by at
most `C_pr √N ((8r+1)‖U^♮(p) - 1‖ + 2Σ_{e''∈p}‖U^♮_{e''} - 1‖)`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {L : ℕ+}

theorem norm_expSU_sub_one_le (X : Lie N) : ‖Lib.SUChart.mat (expSU X) - 1‖ ≤ Real.sqrt N * ‖X‖ := by
  have h := YMFlow.Lib.Misc.norm_exp_sub_le_F2_6 (Submodule.zero_mem (lieSub N)) (X : ↥(lieSub N)).2
  rw [NormedSpace.exp_zero, sub_zero] at h
  have e : (X : ↥(lieSub N)).1 = X.mat := rfl
  rw [e, YMFlow.Lib.SUChart.frob_lie] at h
  exact h

theorem sum_natAbs_le {r : ℕ} {b : Pt ℤ} (hb : InCube 0 r b) : (∑ k, ((b k).natAbs : ℝ)) ≤ 4 * r := by
  have h : ∀ k, ((b k).natAbs : ℝ) ≤ r := by
    intro k
    have := hb k
    simp only [Pi.zero_apply, sub_zero] at this
    have h2 : ((b k).natAbs : ℤ) ≤ r := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h2
  calc (∑ k, ((b k).natAbs : ℝ)) ≤ ∑ _k : Dir, (r : ℝ) := Finset.sum_le_sum fun k _ => h k
    _ = 4 * r := by simp

/-- `X ↦ F_{p,ξ}(exp(X at e)V)` is differentiable at `0`. -/
theorem differentiableAt_phi {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq1 : InCube 0 r q.1) (ξ : Lie N) (ε'' : Link (Torus L)) (V : Field (Torus L) (SU N)) :
    DifferentiableAt ℝ (fun X : Lie N => Fpxi z r (plaqAt z q) ξ (expMul (atLink ε'' X) V)) 0 := by
  have hF : ∀ l, DifferentiableAt ℝ (fun X : Lie N => Lib.SUChart.mat (expMul (atLink ε'' X) V l)) 0 :=
    fun l => diff_expMul_atLink V ε'' l 0
  have hφeq : (fun X : Lie N => Fpxi z r (plaqAt z q) ξ (expMul (atLink ε'' X) V)) =
      fun X => ellF ξ (Lib.SUChart.mat (pathProd (expMul (atLink ε'' X) V) z q.1 *
        hol (expMul (atLink ε'' X) V) (plaqAt z q) * (pathProd (expMul (atLink ε'' X) V) z q.1)⁻¹)) := by
    funext X
    rw [Fpxi_eq hL z hq1 ξ, real_inner_comm, ellF_apply]
    rfl
  rw [hφeq]
  exact (ellF ξ).differentiableAt.comp 0
    (diff_mul (diff_mul (diff_pathProd hF z q.1) (diff_hol hF _)) (diff_inv (diff_pathProd hF z q.1)))

/-- (e.rootderivative), pointwise. -/
theorem rootderiv_pointwise (hT : Sixth.TreeClaims N) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 r) q) {e' : Link ℤ} (he' : InBox r e') {ξ : Lie N} (hξ : ‖ξ‖ = 1)
    (U : Field (Torus L) (SU N)) :
    ‖lieGrad (Fpxi z r (plaqAt z q) ξ) (rootedField z r U) (linkAt z e') - curlTest q e' • ξ‖ ≤
      Cpr N * Real.sqrt N * ((8 * r + 1) * ‖Lib.SUChart.mat (hol (rootedField z r U) (plaqAt z q)) - 1‖ +
        2 * ∑ k, ‖Lib.SUChart.mat (rootedField z r U ((plaqAt z q).links k)) - 1‖) := by
  set V := rootedField z r U
  set σ := curlTest q e'
  set H0 := Lib.SUChart.mat (hol V (plaqAt z q))
  set S := ∑ k, ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖
  set nP := ∑ k, ((q.1 k).natAbs : ℝ)
  set A := (2 * nP + 1) * ‖H0 - 1‖ + 2 * S
  set φ : Lie N → ℝ := fun X => Fpxi z r (plaqAt z q) ξ (expMul (atLink (linkAt z e') X) V)
  have hq1 : InCube 0 r q.1 := (hq 0).1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hnP : 0 ≤ nP := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hnP4 : nP ≤ 4 * r := sum_natAbs_le hq1
  have hA : 0 ≤ A := by positivity
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hdiff : DifferentiableAt ℝ φ 0 := differentiableAt_phi hL z hq1 ξ (linkAt z e') V
  -- the bound along every line
  have hY : ∀ Y : Lie N, |fderiv ℝ φ 0 Y - ellF ξ ((σ • Y).mat)| ≤ Cpr N * Real.sqrt N * A * ‖Y‖ := by
    intro Y
    have d1 : HasDerivAt (fun t : ℝ => φ (t • Y)) (fderiv ℝ φ 0 Y) 0 := by
      have := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const Y)
        (by simp)
      rw [one_smul] at this
      exact this
    have d2 : HasDerivAt (fun t : ℝ => ellF ξ (Lib.SUChart.mat (expSU (σ • (t • Y))) - 1)) (ellF ξ ((σ • Y).mat)) 0 := by
      have e : (fun t : ℝ => ellF ξ (Lib.SUChart.mat (expSU (σ • (t • Y))) - 1)) =
          fun t : ℝ => ellF ξ (Lib.SUChart.mat (expSU (t • (σ • Y))) - 1) := by
        funext t; rw [smul_comm]
      rw [e]
      exact (ellF ξ).hasFDerivAt.comp_hasDerivAt 0
        ((YMFlow.Lib.SUChart.hasDerivAt_expSU_smul (σ • Y)).sub_const 1)
    have hb : ∀ t : ℝ, |(φ (t • Y) - ellF ξ (Lib.SUChart.mat (expSU (σ • (t • Y))) - 1)) -
        (φ ((0 : ℝ) • Y) - ellF ξ (Lib.SUChart.mat (expSU (σ • ((0 : ℝ) • Y))) - 1))| ≤
        (Cpr N * Real.sqrt N * A * ‖Y‖) * |t| + (Cpr N * 8 * nP * N * ‖Y‖ ^ 2) * t ^ 2 := by
      intro t
      have m1 := Fpxi_model hT hr hL z hq he' hξ U (t • Y)
      have m0 := Fpxi_model hT hr hL z hq he' hξ U ((0 : ℝ) • Y)
      have z0 : ‖Lib.SUChart.mat (expSU ((0 : ℝ) • Y)) - 1‖ = 0 := by
        rw [zero_smul, YMFlow.Lib.SUChart.expSU_zero']
        show ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ = 0
        rw [sub_self, norm_zero]
      rw [z0] at m0
      have hδ := norm_expSU_sub_one_le (t • Y)
      rw [norm_smul, Real.norm_eq_abs] at hδ
      set δ := ‖Lib.SUChart.mat (expSU (t • Y)) - 1‖
      have hδ0 : 0 ≤ δ := norm_nonneg _
      have hδ2 : δ ^ 2 ≤ N * (‖Y‖ ^ 2 * t ^ 2) := by
        have h1 : δ ^ 2 ≤ (Real.sqrt N * (|t| * ‖Y‖)) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), sq_abs] at h1
        linarith
      have hC := Cpr_nonneg (N := N)
      have k1 : Cpr N * (δ * A + 8 * nP * δ ^ 2) ≤
          (Cpr N * Real.sqrt N * A * ‖Y‖) * |t| + (Cpr N * 8 * nP * N * ‖Y‖ ^ 2) * t ^ 2 := by
        have a1 : δ * A ≤ Real.sqrt N * (|t| * ‖Y‖) * A := mul_le_mul_of_nonneg_right hδ hA
        have a2 : 8 * nP * δ ^ 2 ≤ 8 * nP * (N * (‖Y‖ ^ 2 * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hδ2 (by positivity)
        have a3 : Cpr N * (δ * A + 8 * nP * δ ^ 2) ≤
            Cpr N * (Real.sqrt N * (|t| * ‖Y‖) * A + 8 * nP * (N * (‖Y‖ ^ 2 * t ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
        refine a3.trans (le_of_eq ?_)
        ring
      have k0 : Cpr N * ((0 : ℝ) * A + 8 * nP * 0 ^ 2) = 0 := by ring
      simp only [φ]
      rw [k0] at m0
      have e1 : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - ellF ξ H0 - b) - (c - ellF ξ H0 - d) :=
        fun a b c d => by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      linarith
    have hC := Cpr_nonneg (N := N)
    exact abs_deriv_le (d1.sub d2) (mul_nonneg (mul_nonneg (mul_nonneg hC hsN) hA) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (by norm_num)) hnP) (Nat.cast_nonneg N))
        (sq_nonneg _)) hb
  -- the gradient
  set v := lieGrad (Fpxi z r (plaqAt z q) ξ) V (linkAt z e') - σ • ξ
  have hv : ∀ Y, inner ℝ v Y = fderiv ℝ φ 0 Y - ellF ξ ((σ • Y).mat) := by
    intro Y
    simp only [v, inner_sub_left, inner_lieGrad, real_inner_smul_left]
    rw [ellF_apply, YMFlow.Lib.SUChart.skewPart_mat, real_inner_smul_right]
  have hK : ‖v‖ ≤ Cpr N * Real.sqrt N * A := by
    have h1 := hY v
    rw [← hv, real_inner_self_eq_norm_sq] at h1
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (mul_nonneg Cpr_nonneg hsN) hA
    · have h2 : ‖v‖ ^ 2 ≤ Cpr N * Real.sqrt N * A * ‖v‖ := (le_abs_self _).trans h1
      nlinarith
  refine hK.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg Cpr_nonneg hsN))
  have : (2 * nP + 1) * ‖H0 - 1‖ ≤ (8 * r + 1) * ‖H0 - 1‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

end YMFlow.M456.Proofs.RootComparisons
