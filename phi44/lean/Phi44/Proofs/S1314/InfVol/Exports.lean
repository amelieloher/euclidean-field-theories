module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S1314.Analytic.Momentum

/-!
# The zero mode on the tuned tori

We read the spin-wave part of (S4) at the terminal stop of each torus,
as in the last step of Lemma 13.7.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.InfVol

/-- The reciprocal of the squared norm of the spin wave on a tuned torus. -/
def wavePrecision {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M : ℕ) (k : TorusSite (D.side M)) : ℝ :=
  ((sqNorm (T.gibbs M) (wave k)).toReal)⁻¹

/-- Specialization of the last inequality of (S4) to the tuned torus. -/
theorem tuned_wavePrecision_bound (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), 0 < D.θ ∧ Even D.Q ∧
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ k : TorusSite (D.side M),
        wavePrecision T M k ≤ C * (omegaSymbol (torusMomentum k) + D.θ / (D.ell M) ^ 2) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, h⟩ := h.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [h, eventually_ge_atTop (3 : ℕ)] with b hb hb₃
  intro bpos hodd
  let instInfVolBaseNeZero : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let instInfVolQuotientNeZero : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨C, hC, hratio.1, hratio.2.2.1, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM k
  let s := Stop.last b θ M hM hb₃ hodd hratio.1
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  exact ((hg M s (T.lam M) (T.isTunedMass M hM) _ r _ hr 0 (Nat.zero_le _)).2.2.2.2.1 k).2.2.2

/-- The inverse variance of the constant wave tends to zero as the torus grows. -/
theorem tendsto_wavePrecision_zero {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hb : 1 < D.b) {C : ℝ}
    (h : ∀ M, 1 ≤ M →
      wavePrecision T M 0 ≤ C * (omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) + D.θ / (D.ell M) ^ 2)) :
    Tendsto (fun M => wavePrecision T M 0) atTop (𝓝 0) := by
  have he : Tendsto (fun M => (D.ell M) ^ 2) atTop atTop := by
    have hb' : (1 : ℝ) < D.b := by exact_mod_cast hb
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hb')
  have hd := (he.const_div_atTop D.θ).const_mul C
  rw [mul_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun M => inv_nonneg.mpr ENNReal.toReal_nonneg) ?_ hd
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  simpa only [omegaSymbol, torusMomentum, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
    zero_div, Real.cos_zero, sub_self, Finset.sum_const_zero, zero_add] using h M hM

end Phi44.Proofs.InfVol
