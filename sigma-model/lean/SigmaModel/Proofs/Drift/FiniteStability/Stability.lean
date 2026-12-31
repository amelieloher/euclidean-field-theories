module

public import SigmaModel.Proofs.Drift.FiniteStability.Error
public import SigmaModel.Proofs.Drift.FiniteStability.Action

/-! # DriftFiniteStability, L2476–L2484 and L2486–L2490. -/

public section

open MeasureTheory Matrix MvPolynomial
open scoped Kronecker

namespace SigmaModel

noncomputable section

open DriftFiniteStabilityAux in
theorem DriftFiniteStability.proof : DriftFiniteStability.Stmt := by
  intro d q C₀ K A₀ E c hC₀ hK _hA₀ hE hc
  obtain ⟨C, c', hC, hc', hb⟩ := polynomial_log_stability d q C₀ K E c hC₀ hK hE hc
  refine ⟨C, c', hC, hc', ?_⟩
  intro s _ hs T α ζ _hα hKreg hFreg hGreg hmF hmG H hH hdiag r D
    A R S hA hAn hAD hR hS hRS μ B W B' l
  let P := H ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  let Q := quadraticPoly P
  have hP : P.PosDef := hH.kronecker PosDef.one
  have hPdiag (x : DriftFinitePin s d) : P⁻¹ x x ≤ C₀ * (s : ℝ) ^ 4 := by
    rcases x with ⟨x, i⟩
    dsimp [P]
    rw [Matrix.inv_kronecker, inv_one, Matrix.kroneckerMap_apply]
    simpa using hdiag x
  have hμ : μ = Bg.gaussianCoords 0 P⁻¹ := by
    change driftFinitePinnedGaussian d (Matrix.of (T 0).K) = _
    simp [P, H, driftFinitePinnedGaussian, driftFiniteGaussian, Matrix.inv_kronecker]
  obtain ⟨U, V, Y, hU, hV, eW1, eW2, eD1, eD2⟩ :=
    pin_action_jets T α ζ hKreg hFreg hGreg hmF hmG
  change W 1 = _ at eW1
  change W 2 = _ at eW2
  change D 1 = fun z => (U + V + α • Q).eval z at eD1
  change D 2 = fun z => (Y + ζ • Q + α • V).eval z at eD2
  let Y' := Y + ζ • Q + α • V
  have hB : B = driftFiniteLogCoeffs (Bg.gaussianCoords 0 P⁻¹)
      (fun z => (A + R).eval z) (fun z => (Y' + S).eval z) := by
    dsimp only [B]
    rw [hμ, eD2]
    simp only [eval_add, Y', ← hAD]
  have hbase : driftFiniteLogCoeffs (Bg.gaussianCoords 0 P⁻¹)
      (fun z => A.eval z) (fun z => Y'.eval z) =
        (B'.1 - l * α, B'.2 - B'.1 * α - l * (ζ - α ^ 2 / 2)) := by
    have h := logCoeffs_dilation P hP U V Y hU hV α ζ
    have hd : (fun z => A.eval z) = fun z => (U + V + α • Q).eval z :=
      (funext hAD).trans eD1
    rw [hd]
    dsimp only [B', Y']
    rw [hμ, eW1, eW2]
    have hl : l = (Fintype.card (DriftFinitePin s d) : ℝ) / 2 := (pin_dimension s d hs).symm
    rw [hl]
    exact h
  have he := hb s hs P⁻¹ hP.inv.posSemidef hPdiag A Y' R S hA hAn hR hS hRS
  rw [hB]
  change |(driftFiniteLogCoeffs _ _ _).1 - (B'.1 - l * α)| +
    |(driftFiniteLogCoeffs _ _ _).2 - (B'.2 - B'.1 * α - l * (ζ - α ^ 2 / 2))| ≤ _
  simpa only [hbase, Prod.fst, Prod.snd] using he

end

end SigmaModel
