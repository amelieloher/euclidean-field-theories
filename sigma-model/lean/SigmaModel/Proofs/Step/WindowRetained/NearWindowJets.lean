module

public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.WindowRetained.WindowBuffer
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets
public import SigmaModel.Proofs.Step.LowKernels.Evaluation
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! At a common-pole calm configuration the missing legs of an inner origin
have an exponentially small coefficient error, L2040–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux WindowTail StepEvaluation FormalBoundsEstimates

/-- A weighted absolute coefficient tail implies a tested noisy jet error
with the same exponential window factor. -/
theorem near_window_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J : ℝ), 1 ≤ K → X₀.IsLarge 9 J → 4*(3:ℝ)^8 ≤ J →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      ∀ (F : Gram Lattice Lattice) (d : ℕ) (N q R : ℝ)
        (L : Finset (Leg Lattice Lattice)),
        0 ≤ q → LetterDegree d F →
        F.NormLe (anchorWeight X₀.g Periods.plane Periods.plane q o) N →
        (∀ a ∉ L, R ≤ legDistance (X₀.shortIn n) o a) →
        Periods.plane.SmoothLe 8 X₀.u' Y
          (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
          (fun V => F.eval (X₀.legs Y V
              ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z)) -
            (F.inWindow L).eval (X₀.legs Y V
              ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z)))
          (9*(Real.exp (-(q/2)*R)*N)*(C*X₀.big^9)^(4*d)) := by
  obtain ⟨C,hC,h⟩ := coefficient_smoothLe n
  refine ⟨C,hC,?_⟩
  intro X₀ K J hK hX hJ Y o B Z hZ F d N q R L hq hF hN hL
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
  let I := X₀.shortIn n
  have hnorm := window_error_norm I o hq hN L hL
  have hn : (F-F.inWindow L).NormLe (fun _ => 1) (Real.exp (-(q/2)*R)*N) :=
    Tools.normLe_weight_mono hnorm (fun _ => zero_le_one)
      (anchorWeight_one_le I.grid I.fine I.coarse (by positivity) o)
  have hd := hF.sub (degree_inWindow hF L)
  have H := h X₀ J hX hJ Y B Z K hK hZ (F-F.inWindow L) d _ hd hn
  apply Tools.smoothLe_congr_test (hX.ratioU.1.trans_le hX.ratioU.2.1) H
  intro V _
  exact LowKernelEstimates.eval_sub hF (degree_inWindow hF L)
    (noisyAlphabet X₀ Y (X.free B ∅)) _
    (fun s hs => noisy_alphabet_zero X₀ Y (X.noiseField B Z) (X.free B ∅)
      (noiseField_zero_outside X B Z) s hs V)

end SigmaModel.WindowRetained
