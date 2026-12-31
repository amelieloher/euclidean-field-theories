module

public import SigmaModel.Proofs.Step.LowExpansion.MarginBudget
public import SigmaModel.Proofs.Step.Evaluation.StepEvaluation

/-! Absolute evaluation on calm plane configurations (L2040–L2060). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

def PlaneEvaluation (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop :=
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
  ∀ Y B, Periods.plane.ball X₀.M' Y ⊆ B → ∀ Z ∈ X.calm B K, ∀ V : Config Lattice n,
    (∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y),
      ‖Periods.plane.diff V e‖ < 4*X₀.u') → ∀ j < 8,
    (PowerSeries.coeff j ((X₀.shortIn n).exponentAt Y)).HasEvalJets
      (fun V' => X₀.legs Y V' (X.noiseField B Z)) 8 V

theorem PlaneEvaluation.mono {n : ℕ} {X₀ : StepData} {K K' : ℝ}
    (h : PlaneEvaluation n X₀ K) (hK : 1 ≤ K) (hKK : K ≤ K') :
    PlaneEvaluation n X₀ K' := by
  intro Y B hB Z hZ V hV
  exact h Y B hB Z
    (calm_mono (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
      (zero_lt_one.trans_le hK) hKK hZ) V hV

theorem uniform_plane_evaluation (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) : Uniformly n Cl fun _ K X₀ => PlaneEvaluation n X₀ K :=
  Uniformly.mono (by omega) (StepEvaluation.proof n Cl hn hCl)
    (fun _ _ _ _ _ h Y B hB Z hZ V hV => (h Y V hV).1 B hB Z hZ)

end SigmaModel.LowExpansionAux
