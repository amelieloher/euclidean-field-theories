module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Unique.Joint
import Phi44Eps.Proofs.S10.Unique.Late
import Phi44Eps.Proofs.S10.Unique.Mean
import Phi44Eps.Proofs.S10.Unique.Moments
import Phi44Eps.Proofs.S10.Unique.Profile
import Phi44Eps.Proofs.S10.Unique.ShapeLimit

/-!
# Proposition 10.1, Uniqueness: the measures, and the cumulants of the fixed point

Paper `paper/phi44eps.tex`, `p.fix.unique`, line 3341, and (e.fix.cumulants), line 3386, with the proof at line 3536 (Step 3 of the proof of Proposition 10.1).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- **Proposition 10.1**, the measures `P_*` and `μ_{n,*}` (line 3341). -/
theorem fixedPointUniquenessShapes_of (h1 : Phi44Eps.CriticalLawDecay.Stmt) (h2 : Phi44Eps.LawComparison.Stmt) : Phi44Eps.FixedPointUniqueness.partShapes.Stmt := by
  filter_upwards [FixedUnique.exists_good h1 h2] with Cw h
  refine h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 hlt g lam S N hS => ?_⟩
  obtain ⟨e1, hy, h3, h4⟩ := h ε h0 hlt
  have H := h3 g lam S N hS
  have H₁ := h4 1 one_pos
  have e2 : ε < 1 := by linarith
  exact ⟨FixedUnique.isProbabilityMeasure_fixedProfile H₁ e2 hy, fun F hF ⟨A, p, hA⟩ => H.tendsto_profile H₁ e2 hy hF hA, fun n hn F hF ⟨A, p, hA⟩ => H.tendsto_shape H₁ e2 hy hn hF hA⟩

/-- **The cumulants of the fixed point** (e.fix.cumulants, line 3386). -/
theorem fixedPointCumulants_of (h1 : Phi44Eps.CriticalLawDecay.Stmt) (h2 : Phi44Eps.LawComparison.Stmt) : Phi44Eps.FixedPointCumulants.Stmt := by
  obtain ⟨Cw, h⟩ := (FixedUnique.exists_good h1 h2).exists
  obtain ⟨K, -, εstar, hε, h⟩ := h.exists
  refine ⟨εstar, hε, fun ε h0 hlt n hn q hq => ?_⟩
  obtain ⟨e1, hy, -, h4⟩ := h ε h0 hlt
  have H₁ := h4 1 one_pos
  have e2 : ε < 1 := by linarith
  refine ⟨fun g hg => (h4 g hg).tendsto_deriv H₁ FixedUnique.isCc_zero hq, ?_⟩
  have key := FixedUnique.integral_fixedShape H₁ e2 hy hn hq
  have hx : (fixedMass ε / cutMass ε 1) ^ (2 * n) ≠ 0 := (pow_pos (div_pos hy (FixedUnique.cutMass_one_pos e2)) _).ne'
  have hsq : ((-1 : ℝ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
  change _ = _ * ∫ z, KernelNorm.tupleInt q z ∂fixedShape ε n
  rw [key]
  calc fixedWDeriv ε 0 q = ((-1) ^ (n - 1) * (-1) ^ (n - 1)) * fixedWDeriv ε 0 q := by rw [hsq, one_mul]
    _ = _ := by field_simp

end Phi44Eps.Proofs
