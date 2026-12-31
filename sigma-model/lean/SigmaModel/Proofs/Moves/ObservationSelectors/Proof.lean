module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ObservationStage
public import SigmaModel.Proofs.Moves.FlowTests.Proof
public import SigmaModel.Proofs.Moves.NoiseCandidate.Proof
public import SigmaModel.Proofs.Moves.FineMatch.Proof
public import SigmaModel.Proofs.Moves.MeanTransport.Margin

/-!
# CompactObservationSelectors
P2:L1586–1754, L1769.

The regular-flow tests give the strict direction caps and the weak
certificates. The observation-stage assembly uses these tests with matched
retractions, mean transport and the noise candidates.
-/

public section

open Set MeasureTheory SigmaModel.Compact

namespace SigmaModel

open CompactObservationSelectors CompactObservationSelectors.SpinParameters

theorem CompactObservationSelectors.proof : CompactObservationSelectors.Stmt := by
  intro n hn φ hφ L hL C c cstar Cstar csp agr hC hc hcs hCs hsp hagr π
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨ζ₀, τF, hζ₀, hζ₀1, hτF, hτF1, hFlow⟩ :=
    CompactRegularFlowTests.proof n hn C c cstar Cstar csp hC hc hcs hCs hsp π
  obtain ⟨τN, hτN, _, hNoise⟩ := CompactNoiseCandidate.proof n hn₃ φ hφ L hL
  obtain ⟨τM, hτM, _, hMean⟩ := CompactChartMeanMargin.proof φ hφ L hL
  let τ₀ := min τF (min τN τM)
  have hτ₀F : τ₀ ≤ τF := min_le_left _ _
  refine ⟨ζ₀, τ₀, hζ₀, hζ₀1, lt_min hτF (lt_min hτN hτM), hτ₀F.trans_lt hτF1, ?_⟩
  intro ζ τ hζ hζle hτ hτle ν hν hντ
  obtain ⟨TF, hTF, hFlow⟩ := hFlow ζ τ hζ hζle hτ (hτle.trans hτ₀F)
  obtain ⟨TN, hTN, hTlim⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min TF TN, lt_min hTF hTN, ?_⟩
  intro T hT hTle
  obtain ⟨ω₀, hω₀, hω₀1, hFlow⟩ := hFlow T hT (hTle.trans (min_le_left _ _))
  refine ⟨ω₀, hω₀, hω₀1, ?_⟩
  intro ω hω hωle
  obtain ⟨δ₀, hδ₀, hFlow⟩ := hFlow ω hω hωle
  refine ⟨δ₀, hδ₀, ?_⟩
  intro d hd hπ hζd hτd hTd hωd hνd hδ cτ cm s₀ k₀
  obtain ⟨k, kO, l, tO, tH, hO, κ, amin, Λ, S, cpath, Cpath, m₀, b₀, hkO, hl, hOk,
    hlk, htO, htH, hhO, hκ, hamin, hΛ, hS, hcpath, hCpath, hm₀, hb₀, hFlow⟩ :=
    hFlow d hd hπ hζd hτd hTd hωd hδ
  let P : SpinParameters := ⟨k, kO, l, tO, tH, hO, κ, amin, Λ, S, cpath, Cpath, m₀, b₀⟩
  have hP : P.Valid :=
    ⟨hkO, hl, hOk, hlk, htO, htH, hhO, hκ, hamin, hΛ, hS, hcpath, hCpath, hm₀, hb₀⟩
  have hTsmall : (8 * d.T) ^ (1 / Compact.p) < d.τ / 32 := by
    rw [hTd, hτd]
    simpa only [one_mul] using hTlim T hT (hTle.trans (min_le_right _ _))
  obtain ⟨Bn, mn, cn, hBn, hmn, hcn, N, hN, hNm, hNs⟩ :=
    hNoise d hd (by rw [hτd]; exact hτle.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by simpa only [hτd, hνd] using hντ) hTsmall
  let NK : NoiseKit n L φ d Bn mn cn := ⟨N, hN, hNm, hNs⟩
  have hMean' (g : Grid) (hg : g.Legal) (hgL : g.L = L)
      (q : Config g.X n) (hq : q ∈ chart d.τ) :
      ∀ Y, 3 / 4 < ‖g.mean φ q Y‖ := by
    refine hMean g hg hgL n hn₃ q fun e => (hq e).trans_le ?_
    rw [hτd]
    exact hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [← hτd, ← hTd, ← hωd] at hFlow
  have hTests : ∀ (R : ℕ) [NeZero R], 100 * (P.k + 1) ≤ R →
      ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      ∀ b, P.minStrength ≤ b → P.TestsOn d U b := by
    intro R _ hR U K hU hK hquad b hb
    obtain ⟨hOrd, hHigh, hWeak⟩ := hFlow R hR U K hU hK hquad b hb
    have hη (y : Site R R) : P.cutoff false y = logMoveCutoff y kO := by
      funext x
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro q hq e he
      simpa only [hη, P, strictDirections, SpinParameters.scale, level,
        Bool.false_eq_true, ite_false, one_mul] using hOrd q hq e he e.1 (Or.inl rfl)
    · intro q hq x hx
      obtain ⟨y, hy, h₁, h₂, h₃, hZ⟩ := hHigh q hq x hx
      exact ⟨y, hy, ⟨h₁, h₂, h₃⟩, hZ⟩
    · intro q hq y high
      cases high
      · simpa only [hη, P, SpinParameters.radius, SpinParameters.scale,
          SpinParameters.time, level, Bool.false_eq_true, ite_false, one_mul, WeakMass] using
          hWeak q hq y false
      · exact hWeak q hq y true
  simpa only [hτd] using assemble_stage hn₃ hφ d hd hTsmall hC hc hagr P hP hTests hMean'
    CompactFineMatch.proof hBn hmn hcn NK cτ cm s₀ k₀

end SigmaModel
