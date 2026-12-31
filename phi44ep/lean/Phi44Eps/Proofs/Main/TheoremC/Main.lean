module

public import Phi44Eps.Statements.P1a.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsFixedPointCumulants
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsFixedPointLimitsInvariance
import Phi44Eps.Proofs.Closed.ProofsFixedPointRate
import Phi44Eps.Proofs.Closed.ProofsFixedPointTaylor
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Main.TheoremC.NotQuadratic
import Phi44Eps.Proofs.Main.TheoremC.Rate
import Phi44Eps.Proofs.S10.Lipschitz.Along
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# Theorem C: the fixed point

`fixedPoint` proves Theorem C (`paper/phi44eps.tex`, `t.fixed`, lines 289–298; proof at lines 3398–3404). The bound is Proposition 10.2 integrated along the sources `tf`, the invariance is Lemma 10.3, and the
functional is not quadratic because its fourth derivative at zero is negative.

The order of the constants: `R_*`, then `c₁`, then `K` and `ε_*`, as in Proposition 10.2.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open TheoremC in
/-- **Theorem C** (`t.fixed`, line 289). -/
theorem fixedPoint : Phi44Eps.FixedPoint.Stmt := by
  obtain ⟨R₀, hR₀, H⟩ := fixedPointRate
  obtain ⟨ε₁, hε₁, H1⟩ := FixedLipschitz.exists_along fixedPointUniquenessFunctional
  obtain ⟨ε₂, hε₂, H2⟩ := fixedPointLimitsInvariance
  obtain ⟨ε₃, hε₃, H3⟩ := fixedPointCumulants
  obtain ⟨ε₄, C₄, hε₄, H4⟩ := fixedPointData
  obtain ⟨ε₅, hε₅, H5⟩ := fixedPointTaylor
  refine ⟨max 1 R₀, by positivity, fun Rstar hRs => ?_⟩
  have hRs1 : 1 ≤ Rstar := (le_max_left _ _).trans hRs
  obtain ⟨c₀, hc₀, H⟩ := H Rstar ((le_max_right _ _).trans hRs)
  refine ⟨c₀, hc₀, fun c₁ hc₁ => ?_⟩
  obtain ⟨ε₀, C, Ca, hε₀, H⟩ := H c₁ hc₁
  refine ⟨min (min (min ε₀ ε₁) (min ε₂ ε₃)) (min (min ε₄ ε₅) (1 / 10)), fun a => max a 1 * (|Ca (max a 1)| * (1 + max a 1) ^ 80), by positivity, fun ε h0 hε => ?_⟩
  obtain ⟨⟨⟨e0, e1⟩, e2, e3⟩, ⟨e4, e5⟩, e6⟩ : ((ε < ε₀ ∧ ε < ε₁) ∧ ε < ε₂ ∧ ε < ε₃) ∧ (ε < ε₄ ∧ ε < ε₅) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hε
  obtain ⟨hϖ, H⟩ := H ε h0 e0
  have hcc {f : Space → ℝ} (hf : IsC2c f) : IsCc f := ⟨hf.1.continuous, hf.2⟩
  have hL (g : ℝ≥0∞) : 1 ≤ lateLength Rstar ε g := hRs1.trans (le_lateLength g (zero_le_one.trans hRs1) h0 (by linarith))
  obtain ⟨⟨hy, -⟩, -, hgs, -, -, -, -, -, hmass⟩ := H4 ε h0 e4
  refine ⟨hϖ, fun g hg => ⟨(H g hg).1, fun a f hf R hR => ?_⟩, fun f hf v => (H2 ε h0 e2 f (hcc hf)).1 v, fun f hf T => (H2 ε h0 e2 f (hcc hf)).2 T, ?_⟩
  · refine abs_runningW_sub_fixedW_le ⟨h0.le, by linarith⟩ (one_pos.trans_le hRs1) hL hϖ (le_max_right a 1) (fun g hg => ⟨(H g hg).1, fun R hR h hh q hq => ?_⟩)
      ((H1 ε h0 e1 1 one_pos).2.2 _ tendsto_natCast_atTop_atTop).2.1 (IsC2Test.mono hf (le_max_left a 1)) hg hR
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((((H g hg).2 R hR).2 h hh).2 (max a 1) 0 q q (le_max_right a 1) hq hq)
  · have hd : 0 < cutMass ε 1 := div_pos (Real.rpow_pos_of_pos one_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
    exact fixedW_not_quadratic (div_pos (one_pos.trans_le hy) hd) hgs hmass (fun q hq => (H3 ε h0 e3 2 one_le_two q hq).2) (H5 ε h0 e5)

end Phi44Eps.Proofs
