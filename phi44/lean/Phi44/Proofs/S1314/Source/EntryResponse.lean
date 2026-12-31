module

public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S1314.Source.Wavelength
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.Mobility.Eventually

/-! The response at the first wavelength level, including the entry
case i = 0 in lines 4574–4583 of Lemma 13.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Source

open MobilityAux

private theorem entry_hypothesis (C : ObservationChain) (p : TorusSite (C.side 0))
    (Z : ℝ → TorusField (C.side 0) → ℂ) (κ : ℝ) (hg : 0 < C.g) (hg₁ : C.g ≤ 1) :
    ResponseHypothesis C p Z κ 0 (fun _ => C.g) := by
  refine ⟨Nat.zero_le _, fun _ _ => ⟨hg, hg₁⟩, le_rfl, ?_⟩
  intro _ h
  omega

/-- Uniformly in the depth, at the wavelength level the nonlinear
response has size C g_i ℓ_i, and its averaged gradient on any
later level has size C g_i b^(-4κ(n-i)). -/
public theorem wavelength_response (hExports : FlowExports.Stmt) (hTune : TunedMass.Stmt)
    (hIR : InfraredBound.Stmt) (hUp : ResponseUpToWavelength.Stmt)
    (hComp : ResponseComparison.Stmt) (hAvg : AveragedGradients.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ p : TorusSite (D.side M), p ≠ 0 →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let i := momentumLevel D.b (momNorm p)
      i ≤ M →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave p) (waveCoeff p) A Z G →
        sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave p) (Z (D.ell i))) ≤
          ENNReal.ofReal ((C * T.coup M i * D.ell i) ^ 2) ∧
        ∀ n ≥ i, ∀ hn : n ≤ M,
          sqNormField (T.law M n) (Ch.spinsToField n hn fun φ x => G (D.ell i) φ x - waveCoeff p x) ≤
          ENNReal.ofReal ((C * T.coup M i * (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - i)))) ^ 2) := by
  have hAll := tunedEventually_and hUp (tunedEventually_and hComp (tunedEventually_and hAvg
    (tunedEventually_and (TwoGrad.tuned_inputs hTune hExports) tunedEventually_three_le_b)))
  unfold TunedSetup.Eventually at hAll ⊢
  filter_upwards [hAll] with κ hAll
  filter_upwards [hAll] with b hB
  intro hb0 ho
  filter_upwards [hB hb0 ho] with θ hθ
  intro Q hQ hratio
  filter_upwards [hθ Q hQ hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK
  obtain ⟨⟨U, hU, hUp⟩, ⟨V, hV, hComp⟩, ⟨W, hW, hAvg⟩,
    ⟨c, hc, _, _, _, _, hTune⟩, hb⟩ := hK
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb0, hQ⟩
  let C := (1 + W) * (U + (V + 1) / c)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCu : U ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hW.le (show 0 ≤ U + (V + 1) / c by positivity),
      show 0 ≤ (V + 1) / c by positivity]
  have hCwu : W * U ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hW.le (show 0 ≤ (V + 1) / c by positivity),
      show 0 ≤ U + (V + 1) / c by positivity]
  have hCvc : V / c ≤ C := by
    exact (div_le_div_of_nonneg_right (by linarith : V ≤ V + 1) hc.le).trans (by
      dsimp [C]
      nlinarith only [mul_nonneg hW.le (show 0 ≤ U + (V + 1) / c by positivity), hU])
  have hCwc : W / c ≤ C := by
    rw [div_eq_mul_inv]
    have h : c⁻¹ ≤ (V + 1) / c := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith only [hV]) hc.le
    refine (mul_le_mul_of_nonneg_left h hW.le).trans ?_
    dsimp [C]
    nlinarith only [mul_nonneg hW.le hU.le, show 0 ≤ U + (V + 1) / c by positivity]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hUp, hComp, hAvg, hTune, Ioo_mem_nhdsGT zero_lt_one] with g hUp hComp hAvg hTune hg
  intro T M hM p hp Ch i hi A Z G hResp
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hpos : 0 < T.coup M i :=
    (div_pos hc (by positivity [hg.1])).trans_le ((hTune T M hM).1 i hi).1
  let R := D.ell i
  have hR : 0 < R := by unfold R TunedSetup.ell; positivity
  have hInterval : R ∈ Set.Icc ((b : ℝ) ^ i) ((b : ℝ) ^ (i + 1)) := by
    exact ⟨le_rfl, by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) hb₁⟩
  have hEven : Even (D.side M) := hratio.2.2.1.mul_right _
  have hWav := (wavelength_bounds hIR hEven (show 2 ≤ b by omega)
    (mass := T.lam M) hg.1 hp).1
  have hPow (n : ℕ) : 0 < (b : ℝ) ^ (-(4 * κ * ((n : ℝ) - i))) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hOfReal {a z : ℝ} (ha : 0 ≤ a) (hh : a ≤ z) :
      ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (z ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hh 2)
  by_cases hz : i = 0
  · have hgC : g ≤ T.coup M i / c := by
      have h := (hTune T M hM).1 i hi |>.1
      rw [hz, Nat.cast_zero, add_zero, div_inv_eq_mul] at h
      exact (le_div_iff₀ hc).2 (by simpa only [hz, mul_comm] using h)
    have hUnit : R = 1 := by simp [R, TunedSetup.ell, hz]
    have hEntry := (hComp T M hM p A Z G hResp R R hR le_rfl).1
    have hGrad := hAvg T M hM p A Z G hResp 0 (fun _ => g)
      (entry_hypothesis Ch p Z κ hg.1 hg.2.le) i (hz ▸ le_rfl)
    constructor
    · refine hEntry.trans (hOfReal (by positivity [hg.1]) ?_)
      change V * g * R ^ 2 ≤ C * T.coup M i * R
      rw [hUnit, one_pow, mul_one, mul_one]
      calc
        V * g ≤ V * (T.coup M i / c) := mul_le_mul_of_nonneg_left hgC hV.le
        _ = (V / c) * T.coup M i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCvc hpos.le
    · intro n hn hnm
      refine (hGrad n hn hnm).1.trans (hOfReal (by positivity [hg.1, hPow n]) ?_)
      apply mul_le_mul_of_nonneg_right _ (hPow n).le
      calc
        W * g ≤ W * (T.coup M i / c) := mul_le_mul_of_nonneg_left hgC hW.le
        _ = (W / c) * T.coup M i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCwc hpos.le
  · obtain ⟨hHyp, hRespW, _⟩ := hUp T M hM i hi p (hWav hz) A Z G hResp
    constructor
    · refine (hRespW R hInterval).1.trans (hOfReal (by positivity) ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCu hpos.le) hR.le
    · intro n hn hnm
      refine (hAvg T M hM p A Z G hResp i _ hHyp i le_rfl n hn hnm).1.trans
        (hOfReal (by positivity [hPow n]) ?_)
      rw [← mul_assoc W U]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwu hpos.le) (hPow n).le

end Phi44.Proofs.Source
