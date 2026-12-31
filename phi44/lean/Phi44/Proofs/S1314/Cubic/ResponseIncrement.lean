module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S1314.Mobility.TunedExtract
import Phi44.Proofs.S1314.Mobility.Eventually
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Response bounds between the scale and the resolvent length

At zero momentum, the response bounds on the consecutive scale intervals
combine with (e.identities) to give the logarithm in paper line 4826.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem cubic_length_band {b : ℝ} (hb : 1 ≤ b) {j M : ℕ} (hj : j ≤ M)
    {R : ℝ} (hl : b ^ j ≤ R) (hu : R ≤ b ^ M) :
    ∃ m ∈ Icc j M, R ∈ Icc (b ^ m) (b ^ (m + 1)) := by
  induction M, hj using Nat.le_induction with
  | base =>
    exact ⟨j, ⟨le_rfl, le_rfl⟩, hl, hu.trans (pow_le_pow_right₀ hb (Nat.le_succ j))⟩
  | succ M h ih =>
    by_cases hR : R ≤ b ^ M
    · obtain ⟨m, hm, hr⟩ := ih hR
      exact ⟨m, ⟨hm.1, hm.2.trans (Nat.le_succ M)⟩, hr⟩
    · exact ⟨M, ⟨h, Nat.le_succ M⟩, (not_le.mp hR).le, hu⟩

private theorem cubic_log_increment {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (α d : ℝ → ℝ)
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt α (d r) r)
    (hb : ∀ r ∈ Icc a b, d r ≤ k / r) :
    α b - α a ≤ k * Real.log (b / a) := by
  let f (r : ℝ) := k * Real.log r - α r
  have hd r (hr : r ∈ Icc a b) : HasDerivAt f (k / r - d r) r := by
    have := ((Real.hasDerivAt_log (ha.trans_le hr.1).ne').const_mul k).sub (hderiv r hr)
    simpa only [f, Pi.sub_def, div_eq_mul_inv, one_div] using this
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hd r (interior_subset hr)).deriv]; exact sub_nonneg.mpr (hb r (interior_subset hr)))
  have hh := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change k * Real.log a - α a ≤ k * Real.log b - α b at hh
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne', mul_sub]
  linarith only [hh]

private theorem cubic_derivative_bound {r k n : ℝ} (hr : 0 < r)
    (hn : n ≤ (k * r) ^ 2) : 2 * n / r ^ 3 ≤ 2 * k ^ 2 / r := by
  calc
    _ ≤ 2 * (k * r) ^ 2 / r ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
    _ = _ := by field_simp [hr.ne']

/-- The responses at zero momentum on `[ℓ_j, ℓ_M]` satisfy the
scale-local norm bound and the logarithmic increment from `ℓ_j`. -/
public theorem cubic_response_increment (hT : TunedMass.Stmt) (hR : ResponseUpToWavelength.Stmt)
    (hI : ResponseIdentities.Stmt) (hComp : ResponseComparison.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
      let μ := spinLaw D.b D.Q M (T.lam M) g
      let k : TorusSite (D.side M) := 0
      IsResponseFamily μ (wave k) (waveCoeff k) A Z G →
      ∀ j ≤ M, ∀ R ∈ Icc (D.ell j) (D.ell M),
      let W := fun R => nonlinearResponse μ (wave k) (Z R)
      let α := fun R => responseCoeff μ (wave k) (Z R)
      sqNorm μ (W R) ≤ ENNReal.ofReal ((C * T.coup M j * R) ^ 2) ∧
      0 ≤ α R - α (D.ell j) ∧
      α R - α (D.ell j) ≤ 2 * (C * T.coup M j) ^ 2 * Real.log (R / D.ell j) ∧
      sqNormField μ (fun φ x => G R φ x - G (D.ell j) φ x) ≤ ENNReal.ofReal (α R - α (D.ell j)) := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (MobilityAux.tunedMass_extract hT) (MobilityAux.tunedEventually_and hR hComp))
  intro D ⟨⟨⟨c, hc, C, hC, hTune⟩, _⟩, ⟨K, hK, hResp⟩, ⟨_, _, hCompare⟩⟩
  refine ⟨K * (C / c), by positivity, ?_⟩
  filter_upwards [hTune, hResp, hCompare, self_mem_nhdsWithin] with g hTune hResp hCompare hg
  intro T M hM A Z G μ k hFamily j hj R hR
  let ℓ := D.ell j
  let W := fun R => nonlinearResponse μ (wave k) (Z R)
  let α := fun R => responseCoeff μ (wave k) (Z R)
  let D₀ := K * (C / c) * T.coup M j
  have hℓ : 0 < ℓ := pow_pos (Nat.cast_pos.mpr D.b_pos) _
  have homega : omegaSymbol (torusMomentum k) = 0 := by simp [k, torusMomentum, omegaSymbol]
  have hgj : 0 < T.coup M j := by
    have hg' : 0 < g := hg
    exact (show 0 < c / (g⁻¹ + j) by positivity).trans_le (hTune T M hM j hj).1
  have hnorm (r : ℝ) (hr : r ∈ Icc ℓ (D.ell M)) : sqNorm μ (W r) ≤ ENNReal.ofReal ((D₀ * r) ^ 2) := by
    have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    obtain ⟨m, hm, hrm⟩ := cubic_length_band hb' hj hr.1 hr.2
    have hrp : 0 < r := hℓ.trans_le hr.1
    have hgm : 0 < T.coup M m := by
      have hg' : 0 < g := hg
      exact (show 0 < c / (g⁻¹ + m) by positivity).trans_le (hTune T M hM m hm.2).1
    have hgm' : T.coup M m ≤ (C / c) * T.coup M j := by
      have hg' : 0 < g := hg
      have hden : 0 < g⁻¹ + (j : ℝ) := by positivity
      have hden' : g⁻¹ + (j : ℝ) ≤ g⁻¹ + m :=
        add_le_add le_rfl (Nat.cast_le.mpr hm.1)
      calc
        _ ≤ C / (g⁻¹ + m) := (hTune T M hM m hm.2).2.1
        _ ≤ C / (g⁻¹ + j) := div_le_div_of_nonneg_left hC.le hden hden'
        _ = (C / c) * (c / (g⁻¹ + j)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hTune T M hM j hj).1 (by positivity)
    have hcb := ((hResp T M hM m hm.2 k (by
      change omegaSymbol (torusMomentum (N := D.side M) k) ≤ _
      rw [homega]
      positivity) A Z G hFamily).2.1 r hrm).1
    refine hcb.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    unfold D₀
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgm' hK.le) hrp.le
  have hcomp := hCompare T M hM k A Z G hFamily R ℓ hℓ hR.1
  refine ⟨hnorm R hR, sub_nonneg.mpr hcomp.2.2.2.1, ?_, hcomp.2.2.1⟩
  refine cubic_log_increment hℓ hR.1 α
    (fun r => 2 * (sqNorm μ (W r)).toReal / r ^ 3) ?_ ?_
  · intro r hr
    exact (hI (D.side M) (T.lam M) g hg k A Z G hFamily r (hℓ.trans_le hr.1)).2.2.2.2.1
  · intro r hr
    have hn := hnorm r ⟨hr.1, hr.2.trans hR.2⟩
    exact cubic_derivative_bound (hℓ.trans_le hr.1)
      (by simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn)

end Phi44.Proofs
