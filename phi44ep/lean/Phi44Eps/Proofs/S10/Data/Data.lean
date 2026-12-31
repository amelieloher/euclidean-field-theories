module

public import Phi44Eps.Statements.S10.FixedPoint
import Mathlib.Analysis.Real.Pi.Bounds
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.S10.Data.Late
import Phi44Eps.Proofs.S10.Data.Limits

/-!
# The data of the fixed point

`fixedPointData_of` proves `FixedPointData.Stmt` (paper `paper/phi44eps.tex`, lines 3341, 3384, 3396 and 3403) from Proposition 10.1. Along the lengths `N_k = k` of the critical field with `g = 1` the numbers `y_R`, `g_R` and the
measures `P_R`, `μ_{n,R}` converge to the data of the fixed point. The bounds of Theorem A, `μ_{1,R} = P_R/χ̄_R`, the total mass `6g_R` of `μ_{2,R}` and the position of the first point pass to the limit.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open FixedData

/-- **The data of the fixed point** (lines 3341, 3384, 3396 and 3403), from Proposition 10.1. -/
theorem fixedPointData_of (h1 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointUniqueness.partDerivatives.Stmt) (_h4 : Phi44Eps.FixedPointCumulants.Stmt) (_h5 : Phi44Eps.CriticalLawDecay.Stmt) : Phi44Eps.FixedPointData.Stmt := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_limits_functional h1
  obtain ⟨ε₂, hε₂, H2⟩ := exists_limits_shapes h2
  obtain ⟨R₀, -, hA⟩ := criticalPoint
  obtain ⟨_c, C, ε₃, -, hC, hε₃, H3⟩ := hA R₀ le_rfl
  have hπ : 1 ≤ 2 * Real.pi ^ 2 / 9 := by nlinarith [Real.pi_gt_three]
  set b := 2 * Real.pi ^ 2 / 9
  refine ⟨min (min ε₁ ε₂) (min ε₃ (min (1 / 10) (1 / C))), C + C * (b + C), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < 1 / 10 ∧ ε < 1 / C := by simpa only [lt_min_iff] using hlt
  obtain ⟨hwd, -, -, hbd, hlate⟩ := H3 ε h0 e3 1 one_pos
  have hp : IsFlowParam ε 1 (criticalMass ε 1) := ⟨h0.le, e4.le, one_pos, fun h => by simp at h⟩
  let N : ℕ → ℝ := fun k => k
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨-, hy, hg⟩ := H1 ε h0 e1 N hN
  obtain ⟨hP, hPc, hS⟩ := H2 ε h0 e2 N hN
  -- the numbers
  have hy1 : 1 ≤ fixedMass ε := ge_of_tendsto hy ((hN.eventually_ge_atTop R₀).mono fun k hk => (hbd _ hk).1)
  have hy2 : fixedMass ε ≤ 1 + C * fixedCoupling ε :=
    le_of_tendsto_of_tendsto hy ((hg.const_mul C).const_add 1) ((hN.eventually_ge_atTop R₀).mono fun k hk => (hbd _ hk).2.1)
  have hg1 : |fixedCoupling ε - b * ε| ≤ C * ε ^ 2 :=
    le_of_tendsto (hg.sub_const (b * ε)).abs ((hN.eventually_ge_atTop (lateLength R₀ ε 1)).mono fun k hk => (hlate _ hk).2)
  have hε1 : C * ε < 1 := by rwa [lt_div_iff₀ hC, mul_comm] at e5
  have hg2 := abs_le.1 hg1
  have hε2 : C * ε ^ 2 < ε := by nlinarith
  have hbε : ε ≤ b * ε := le_mul_of_one_le_left h0.le hπ
  have hε2' : ε < 1 := by linarith
  have hg0 : 0 < fixedCoupling ε := by linarith [hg2.1]
  have hε3 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
  refine ⟨⟨hy1, hy2.trans ?_⟩, hg1.trans ?_, hg0, hP, lintegral_norm_pow_lt_top hPc,
    fun n k hn => lintegral_weight_pow_lt_top (hS n hn) k, fun n hn => ae_limit hn (hS n (by omega)), ?_, ?_⟩
  · have h : fixedCoupling ε ≤ (b + C) * ε := by linarith [hg2.2]
    have h' := mul_le_mul_of_nonneg_left h hC.le
    have h'' : 0 ≤ C * ε := by positivity
    linarith
  · have h : 0 ≤ C * (b + C) * ε ^ 2 := by positivity
    linarith
  · -- `μ_{1,*} = P_*/χ̄_*`
    have hf1 : IsFiniteMeasure (fixedShape ε 1) := by unfold fixedShape; infer_instance
    exact shape_one_limit hp hwd.cutSusceptibility_lt_top hN (div_pos (one_pos.trans_le hy1) (cutMass_one_pos hε2')) (tendsto_scaledChi hε2' hy) hPc (hS 1 le_rfl)
  · -- the total mass of `μ_{2,*}`
    have hf : IsFiniteMeasure (fixedShape ε 2) := by unfold fixedShape; infer_instance
    exact shape_two_limit hp hwd.cutSusceptibility_lt_top hN hg (hS 2 (by norm_num))

end Phi44Eps.Proofs
