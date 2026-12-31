module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.S10.Data.Late
import Phi44Eps.Proofs.S10.Data.Symmetry

/-!
# The invariance of the fixed point

`fixedPointLimitsInvariance_of` proves the first sentence of Lemma 10.3 (`l.fix.limits`, paper `paper/phi44eps.tex`, line 3382; proof at
line 3540) from Proposition 10.1 and (e.fix.decay). The lengths are `R = kR_g`, `k ∈ ℕ`, for the critical field with `g = 1`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open FixedData

/-- **Lemma 10.3, the invariance** (`l.fix.limits`, line 3382), from Proposition 10.1 and (e.fix.decay). -/
theorem fixedPointLimitsInvariance_of (h1 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (_h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointUniqueness.partDerivatives.Stmt) (_h4 : Phi44Eps.FixedPointCumulants.Stmt) (h5 : Phi44Eps.CriticalLawDecay.Stmt) :
    Phi44Eps.FixedPointLimits.partInvariance.Stmt := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_limits_functional h1
  obtain ⟨R₀, -, hA⟩ := criticalPoint
  obtain ⟨_c, _C, ε₂, -, -, hε₂, H2⟩ := hA R₀ le_rfl
  obtain ⟨R₁, hR₁, hB⟩ := h5
  obtain ⟨c₀, -, hB⟩ := hB R₁ le_rfl
  obtain ⟨ε₃, C, hε₃, H3⟩ := hB c₀ le_rfl
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 10)), by positivity, fun ε h0 hlt q hq => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨hwd, -⟩ := H2 ε h0 e2 1 one_pos
  obtain ⟨hϖ, H3⟩ := H3 ε h0 e3
  set L := lateLength R₁ ε 1
  have hL : 0 < L := mul_pos hR₁ (Real.exp_pos _)
  let N : ℕ → ℝ := fun k => L * k
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hL
  obtain ⟨hW, hy, -⟩ := H1 ε h0 e1 N hN
  have H : Along ε N :=
    { param := ⟨h0.le, e4.le, one_pos, fun h => by simp at h⟩
      finite := hwd.cutSusceptibility_lt_top
      tendsto := hN
      lim := hW
      bounded := ⟨_, (tendsto_scaledChi (by linarith) hy).eventually_le_const (lt_add_one _)⟩ }
  refine ⟨H.translate hq, fun O => ?_⟩
  let η : ℕ → ℝ := fun k => |C| * ε ^ 2 * (k : ℝ) ^ (-rateExp c₀ ε)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hϖ).comp tendsto_natCast_atTop_atTop).const_mul (|C| * ε ^ 2)
  refine H.rotate O hη (fun k => by positivity) ?_ hq
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (le_self_add.trans (H3 1 1 L L one_pos one_pos le_rfl le_rfl O k hk')).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)

end Phi44Eps.Proofs
