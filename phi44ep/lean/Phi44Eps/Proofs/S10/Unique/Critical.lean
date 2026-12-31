module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S7.Constants
import Phi44Eps.Proofs.S10.Unique.Window

/-!
# The critical law at two late lengths

Paper `paper/phi44eps.tex`, lines 3496 and 3518. By (e.fix.decay), for the critical law with `g = 1` at the lengths `N₁R` and `N₂R`, the distance of the law at two lengths tends to zero as both lengths tend to infinity.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

/-- **The critical law with `g = 1` is Cauchy in the length** (line 3496). -/
theorem exists_critical_cauchy (h : CriticalLawDecay.Stmt) : ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ δ > (0 : ℝ), ∃ L : ℝ, 1 ≤ L ∧ ∀ R R' : ℝ, L ≤ R → L ≤ R' →
      lawDistance ε (LinearIsometryEquiv.refl ℝ Space) 1 (criticalMass ε 1) R 1 (criticalMass ε 1) R' ≤ ENNReal.ofReal δ ∧
      |runningCoupling ε 1 (criticalMass ε 1) R - runningCoupling ε 1 (criticalMass ε 1) R'| ≤ δ := by
  obtain ⟨R₀, -, h⟩ := h
  obtain ⟨c₀, -, h⟩ := h (max R₀ 1) (le_max_left _ _)
  obtain ⟨ε₀, C, hε₀, h⟩ := h c₀ le_rfl
  refine ⟨ε₀, hε₀, fun ε h0 hlt δ hδ => ?_⟩
  obtain ⟨hϖ, h⟩ := h ε h0 hlt
  have hlim : Tendsto (fun T : ℝ => C * ε ^ 2 * T ^ (-rateExp c₀ ε)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop hϖ).const_mul (C * ε ^ 2)
  obtain ⟨T, hT1, hT⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_le_const hδ)).exists
  have hT0 : 0 < T := one_pos.trans_le hT1
  set N := lateLength (max R₀ 1) ε 1 with hN
  refine ⟨max 1 (N * T), le_max_left _ _, fun R R' hR hR' => ?_⟩
  have key := h 1 1 (R / T) (R' / T) one_pos one_pos ((le_div_iff₀ hT0).2 ((le_max_right _ _).trans hR)) ((le_div_iff₀ hT0).2 ((le_max_right _ _).trans hR'))
    (LinearIsometryEquiv.refl ℝ Space) T hT1
  rw [div_mul_cancel₀ _ hT0.ne', div_mul_cancel₀ _ hT0.ne'] at key
  have key' := key.trans (ENNReal.ofReal_le_ofReal hT)
  exact ⟨(le_add_of_nonneg_right zero_le).trans key', (ENNReal.ofReal_le_ofReal_iff hδ.le).1 ((le_add_of_nonneg_left zero_le).trans key')⟩

end Phi44Eps.Proofs.FixedUnique
