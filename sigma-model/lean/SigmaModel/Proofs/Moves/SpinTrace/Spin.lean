module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Moves.SpinTrace.Penalty
public import SigmaModel.Proofs.Moves.PairTrace.Pair
public import SigmaModel.Proofs.Moves.QuadraticTrace.Proof

/-! CompactSpinTrace, P2:L1555–1585. Combine the quadratic, remainder and penalty
trace estimates and choose the small parameters before the penalty scale. -/

public section

namespace SigmaModel
open Compact MoveSpinTrace

private theorem spin_trace_sum {R n : ℕ} [NeZero R] (d : Tests)
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (η : Site R R → ℝ) (q : Config (Site R R) n)
    (hU : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n))) :
    flowTrace η (spinEnergy d U) q =
      flowTrace η (spinQuadratic K) q + flowTrace η (remainder K U) q +
        flowTrace η d.V q := by
  have hUs : ∀ z, ContDiffAt ℝ 2 (curve η U q z) 0 :=
    fun z => curve_smooth η U q z hU
  have he : U = fun v => spinQuadratic K v + remainder K U v := by
    funext v
    unfold remainder
    ring
  unfold spinEnergy
  rw [trace_add U d.V η q hUs (penalty_curve_smooth d η q)]
  have ht := trace_add (spinQuadratic K) (remainder K U) η q
    (curve_quadratic_smooth K η q) (fun z => curve_remainder_smooth U K η q z (hUs z))
  nth_rw 1 [he]
  exact congrArg (· + flowTrace η d.V q) ht

theorem CompactSpinTrace.proof_of (hR : CompactRemainderTrace.Stmt) : CompactSpinTrace.Stmt := by
  intro n hn C c cstar Cstar csp hC hc hcstar hCstar hcsp π
  obtain ⟨aQ, DQ, haQ, hDQ, hqtrace⟩ :=
    CompactQuadraticTrace.proof n hn cstar Cstar csp hcstar hCstar hcsp
  obtain ⟨DR, τR, hDR, hτR, hτR1, hrtrace⟩ :=
    hR n (by omega) C c Cstar csp hC hc hCstar hcsp
  let ζ₀ := min 1 (aQ / (4 * (n : ℝ)))
  let τ₀ := min τR (min (1 / 2) (aQ / (4 * (DQ + DR))))
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hζ₀ : 0 < ζ₀ := lt_min (by norm_num) (div_pos haQ (by positivity))
  have hτ₀ : 0 < τ₀ := lt_min hτR (lt_min (by norm_num) (div_pos haQ (by positivity)))
  have hτ₀1 : τ₀ < 1 := (min_le_left _ _).trans_lt hτR1
  refine ⟨ζ₀, τ₀, aQ / 2, hζ₀, min_le_left _ _, hτ₀, hτ₀1,
    by positivity, ?_⟩
  intro d hd _ hζ hτ
  let M := growth (fun v => 1 - d.penProfile.f v) (2 / d.δ)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨DQ + (DQ + DR) + (n + 1 : ℝ) * M, by positivity, ?_⟩
  intro R _ hR3 U K hU hK hquad q hq η hη
  have hτpos : 0 < d.τ := hd.2.2.2.2.1
  have hτ1 : d.τ < 1 := hτ.trans_lt hτ₀1
  have hζpos : 0 ≤ d.ζ := hd.2.2.1.le
  have hζ1 : d.ζ ≤ 1 := hζ.trans (min_le_left _ _)
  have hq' : q ∈ chart d.τ := fun e => (hq e).trans_le (by linarith)
  have hQ' := hqtrace R hR3 K hquad d.τ hτpos hτ1 q hq' η hη
  have hR' := hrtrace R hR3 d.τ hτpos (hτ.trans (min_le_left _ _))
    U K hU hK hquad.2.2.2 q hq' η hη
  have hP := penalty_trace_bound CompactPairTrace.proof hn d hd η q (fun x => (hη x).1)
  have hE : 0 ≤ cutoffPower η q := Finset.sum_nonneg fun e _ =>
    mul_nonneg (mul_nonneg (hη e.1).1 (hη e.tip).1) (sq_nonneg _)
  have hD : 0 ≤ dirichlet η := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hτsmall : (DQ + DR) * d.τ ^ 2 ≤ aQ / 4 := by
    have hb := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (show 0 < 4 * (DQ + DR) by positivity)).mp hb
    have ht : d.τ ^ 2 ≤ d.τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ DQ + DR by positivity)]
  have hζsmall : d.ζ * (n - 1 : ℝ) ≤ aQ / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (n : ℝ) by positivity)).mp
      (hζ.trans (min_le_right _ _))
    nlinarith
  have hτsq : d.τ ^ 2 ≤ 1 := by nlinarith
  have hsmall := mul_le_mul_of_nonneg_right (add_le_add hτsmall hζsmall) hE
  have hloss := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτsq (show 0 ≤ DQ + DR by positivity)) hD
  have hpen := mul_le_mul_of_nonneg_right hζ1
    (show 0 ≤ (n + 1 : ℝ) * M * dirichlet η by positivity)
  rw [spin_trace_sum d U K η q
    ((CompactQuartic.smooth_at_config hU.1 hq').of_le (by decide))]
  have hneg := mul_nonneg (mul_nonneg haQ.le (show 0 ≤ (n : ℝ) - 4 by linarith)) hE
  have habs := (le_abs_self _).trans hR'
  change flowTrace η (spinQuadratic K) q + flowTrace η (remainder K U) q +
    flowTrace η d.V q ≤ _
  dsimp only [M] at hpen ⊢
  nlinarith

end SigmaModel
