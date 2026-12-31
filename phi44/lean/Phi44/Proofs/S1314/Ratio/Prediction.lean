module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S1314.Cubic.SourceReplacement
import Phi44.Proofs.S1314.Cubic.LowRateTerms
import Phi44.Proofs.S1314.Cubic.TunedEnergy

/-!
# The projected zero-wave prediction

The projected conditional expectation carries the factor `ℓ_j g_j`
from (S5), used in the small finite-volume term at line 5344.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Ratio

/-- At zero momentum the block symbol is one. -/
public theorem zero_block_symbol {N : ℕ} [NeZero N] (ℓ : ℝ) :
    blockSymbol ℓ (0 : TorusSite N) = 1 := by
  simp [blockSymbol, torusMomentum, omegaSymbol]

/-- At zero momentum the lattice dispersion on the torus vanishes. -/
public theorem zero_torus_dispersion {N : ℕ} [NeZero N] :
    omegaSymbol (torusMomentum (0 : TorusSite N)) = 0 := by
  simp [torusMomentum, omegaSymbol]

/-- (S5) on the tuned torus, at the zero wave. -/
public theorem tuned_zero_prediction (hE : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ j (hj : j ≤ M),
        0 ≤ T.coup M j →
        let Cn := depthChain D.b D.Q M (T.lam M) g
        let μ := T.law M j
        let X := Cn.spinsTo j hj (wave 0)
        let Y := wave (0 : TorusSite (D.levSide M j))
        MemLp X 2 μ ∧ Real.sqrt (sqNorm μ (perpPart μ Y X)).toReal ≤ C * D.ell j * T.coup M j := by
  obtain ⟨_, _, hE⟩ := hE
  obtain ⟨ϱ, hϱ⟩ := hE.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [hϱ, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let instRatioPredictionBase : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let instRatioPredictionRatio : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hEv⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with g hEv
  intro T M hM j hj hgj Ch μ X Y
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨rem, hcoords⟩ := T.isFlowCoords M hM
  have hh := hEv M s (T.lam M) (T.isTunedMass M hM) _ rem _ hcoords j hj
  let p : TorusSite (levelSide Q b M 0) := 0
  have hNorm : momNorm p = 0 := by simp [momNorm, p]
  obtain ⟨hLp, _, hPred, _⟩ := hh.2.2.2.2.2 p
  have hPred' := hPred (by rw [hNorm, mul_zero]; norm_num)
  have he : predict b Q M (T.lam M) g (wave p) j = X :=
    cubic_predict_eq_spinsTo b Q M (T.lam M) g _ j hj
  refine ⟨he ▸ hLp, ?_⟩
  unfold predictionPerp at hPred'
  rw [cubic_foldMomentum_zero (N := levelSide Q b M 0) (n := levelSide Q b M j), he] at hPred'
  exact cubic_sqrt_toReal_le (by unfold TunedSetup.ell; positivity) hPred'

end Phi44.Proofs.Ratio
