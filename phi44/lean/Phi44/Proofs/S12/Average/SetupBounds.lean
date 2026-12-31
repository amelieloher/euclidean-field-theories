module

public import Phi44.Defs.S9.TunedFlow
import Mathlib.Tactic.Linarith

/-!
# Setup bounds for the response argument

The powers used in Steps 5–8 are positive, and the band of the tuned
mass supplies the spin Hessian bound used in Step 3 (paper line 4256).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Average

/-- Constraints on the setup and the bare mass, in their order of choice. -/
public theorem averaged_setup_bounds :
    TunedSetup.Eventually fun D => 0 < D.kap ∧ 3 ≤ D.b ∧ Odd D.b ∧
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g ∧ ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → -1 ≤ T.lam M := by
  unfold TunedSetup.Eventually
  have hk : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ := eventually_mem_nhdsWithin
  filter_upwards [hk] with κ hκ
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
  intro hb₀ hbOdd
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
  intro Q hQ hratio
  refine Eventually.of_forall fun Cbar => Eventually.of_forall fun K' => ⟨hκ, hb, hbOdd, ?_⟩
  let g₀ := 1 / (1 + |Cbar|)
  have hg₀ : 0 < g₀ := by dsimp [g₀]; positivity
  filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
  refine ⟨hg.1, fun T M hM => ?_⟩
  have ha := (abs_le.mp (T.isTunedMass M hM).1.1).1
  have hbound : |Cbar| * g ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1 + |Cbar|)).mp hg.2
    nlinarith only [hh, hg.1]
  have hC := mul_le_mul_of_nonneg_right (le_abs_self Cbar) hg.1.le
  have hθ₀ := hθ.1
  have ht : 0 ≤ schedAt b M θ 0 := by unfold schedAt; positivity
  have htl : schedAt b M θ 0 ≤ 1 := by
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hb₀)
    have he : (2 * ((0 : ℤ) - M)) ≤ 0 := by omega
    exact (mul_le_of_le_one_right hθ.1.le (zpow_le_one_of_nonpos₀ hb he)).trans hθ.2
  have hc : 0 ≤ bandCentre (schedAt b M θ 0) := by
    unfold bandCentre
    exact div_nonneg ht (by linarith only [htl])
  change -(Cbar * g) ≤ T.lam M - bandCentre (schedAt b M θ 0) at ha
  linarith only [ha, hbound, hC, hc]

end Phi44.Proofs.Average
