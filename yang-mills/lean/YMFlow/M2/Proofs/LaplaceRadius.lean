module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Proofs.LaplaceRadius.Assemble
public import YMFlow.M2.Proofs.LaplaceRadius.Logs
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series06
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus04

/-!
# x.laplaceradius: the radius `ε₀` of the Laplace step

The logarithms and the chart come from `LogRadius` (Statement 2.8) and Fact 2.5(c) (`Logs`). On the ball
`|A|, |B| < r`, `Φ(exp A, exp B) = W^Λ(exp A) + Σ_f H_{f.2}(π_f A, B_f)` (`QTorus`); its second
derivative at `0` is `⟨D, M^Λ D⟩` (`WHess`: the cover form is the Hessian, scalar by Schur; `QHess`:
`T̄`), `M^Λ ≥ c_M` (`ClassIn`: the kernel is in the class, Statement 4.9(vi)), and the second derivative
is Lipschitz with uniform constants (`WSeries`, `QLip`), so `D²Φ ≥ ½M^Λ` for `|A|, |B| ≤ 2ε₀`
(`hess_at`); Taylor along `t ↦ Φ(tA)` gives the coercivity with `c₁ = c_M/4` (`coerc_at`).
-/

public section

namespace YMFlow.M2.Proofs.LaplaceRadius

/-- **x.laplaceradius**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K := by
  intro N ε K hFl hHaar hSU c Cj C₂
  obtain ⟨-, -, -, -, -, ⟨c₁, hlog⟩, -⟩ := hSU K.two_le_N
  obtain ⟨H⟩ := hHaar.2.2.2
  obtain ⟨rW, hrW, CW, hCW, hch⟩ := Lib.OneStep.exists_chartBound N
  obtain ⟨rQ, hrQ, MQ, hMQ, hH⟩ := Lib.Torus.exists_Hq_bounds K
  have hc₁ : 0 < c₁ := hlog.1
  have hδ : 0 < K.δ₀ := K.δ₀_pos
  by_cases hc : 0 < c
  swap
  · -- no local action has a nonpositive rate
    set ε₀ := min (K.δ₀ / 4) (min (c₁ / 4) (H.r / 4))
    have h0 : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by linarith [H.r_pos]))
    obtain ⟨hl, hch'⟩ := chart_clauses hlog H h0 ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨ε₀, h0, min_le_left _ _, hl, hch', fun W0 => absurd W0.c_pos hc, 1, one_pos,
      fun W0 => absurd W0.c_pos hc⟩
  obtain ⟨K₃, hK₃, hS3⟩ := Lib.Series.exists_S3 (N := N) hc
  obtain ⟨cM, hcM, hMl⟩ := Lib.Resolvent.exists_stepMat_lower K hFl hc Cj C₂
  set S := K₃ * max (Cj 3) 0
  have hS0 : 0 ≤ S := mul_nonneg hK₃ (le_max_right _ _)
  set G := 2 * CW * S + 16 * MQ * (Lib.Taylor.XB K).card
  have hG : 0 ≤ G := by positivity
  set ε₀ := min (min (K.δ₀ / 4) (c₁ / 4)) (min (min (H.r / 4) (rW / 4))
    (min (rQ / 4) (cM / (2 * G + 1))))
  have h0 : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by linarith [H.r_pos]) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hεδ : ε₀ ≤ K.δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεc : ε₀ ≤ c₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hεH : ε₀ ≤ H.r / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεW : ε₀ ≤ rW / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεQ : ε₀ ≤ rQ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεM : ε₀ ≤ cM / (2 * G + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεG : ε₀ * G ≤ cM / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεM
    nlinarith
  obtain ⟨hl, hch'⟩ := chart_clauses hlog H h0 hεc hεH
  -- the domain: `|A|, |B| ≤ 2ε₀`
  have hdom : ∀ {Lc : ℕ+} (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
      ‖A‖ < rW ∧ ‖A‖ < rQ ∧ ‖B‖ < rQ ∧
        CW * S * ‖A‖ + MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ cM / 2 := by
    intro Lc A B hA hB
    have hA' : ‖A‖ ≤ 2 * ε₀ := (pi_norm_le_iff_of_nonneg (by positivity)).2 hA
    have hB' : ‖B‖ ≤ 2 * ε₀ := (pi_norm_le_iff_of_nonneg (by positivity)).2 hB
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have h1 : CW * S * ‖A‖ ≤ CW * S * (2 * ε₀) :=
      mul_le_mul_of_nonneg_left hA' (mul_nonneg hCW hS0)
    have h2 : MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ MQ * (4 * ε₀) * (4 * (Lib.Taylor.XB K).card) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hMQ) (by positivity)
    have h3 : CW * S * (2 * ε₀) + MQ * (4 * ε₀) * (4 * (Lib.Taylor.XB K).card) = ε₀ * G := by ring
    linarith
  refine ⟨ε₀, h0, hεδ, hl, hch', ?_, cM / 4, by positivity, ?_⟩
  · intro W0 hW Lc A D B hA hD hAe hBf
    obtain ⟨d1, d2, d3, d4⟩ := hdom A B hAe hBf
    exact hess_at K W0 hch hCW hH (hS3 Cj W0.toLocalTerms) (hMl W0.toLocalTerms hW Lc) d1 d2 d3 d4 D hD
  · intro W0 hW Lc
    refine ⟨Fintype.card (Link (Torus Lc)) * MQ, fun A B hA hAe hBf => ?_⟩
    obtain ⟨d1, d2, d3, d4⟩ := hdom A B hAe hBf
    have h := coerc_at K W0 hch hCW hH (hS3 Cj W0.toLocalTerms) (hMl W0.toLocalTerms hW Lc)
      d1 d2 d3 d4 hA
    have hsup : 0 ≤ ⨆ f, ‖B f‖ := Real.iSup_nonneg fun f => norm_nonneg _
    have hBs : ‖B‖ ≤ ⨆ f, ‖B f‖ := (pi_norm_le_iff_of_nonneg hsup).2 fun f =>
      le_ciSup (f := fun f => ‖B f‖) (Set.finite_range _).bddAbove f
    have hAs : ‖A‖ ≤ Real.sqrt (∑ e, ‖A e‖ ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun e => by
        have := Real.abs_le_sqrt (Finset.single_le_sum (f := fun e => ‖A e‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
        rwa [abs_of_nonneg (norm_nonneg _)] at this
    have hBA : ‖B‖ * ‖A‖ ≤ (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) :=
      mul_le_mul hBs hAs (norm_nonneg _) hsup
    have hk : 0 ≤ (Fintype.card (Link (Torus Lc)) : ℝ) * MQ := mul_nonneg (Nat.cast_nonneg _) hMQ
    have := mul_le_mul_of_nonneg_left hBA hk
    nlinarith

end YMFlow.M2.Proofs.LaplaceRadius
