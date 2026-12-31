module

public import SigmaModel.Statements.Step.Low
public import SigmaModel.Statements.Step.Formal

/-! Value and jet majorants (u.s67.trees, L1943, L1962, L2036–L2060). -/

@[expose] public section


namespace SigmaModel


/-- Bounded legs in a weighted coefficient norm give absolute evaluation. -/
def GramEvaluation.Stmt : Prop :=
  ∀ (X X' : Type) (n d : ℕ) (F : Gram X X') (ω : Leg X X' → ℝ) (N R : ℝ)
    (φ : Leg X X' → Amb n), F.NormLe ω N → 1 ≤ R →
    (∀ a, ‖φ a‖ ≤ R * ω a) →
    (∀ m, MvPowerSeries.coeff m F ≠ 0 → m.sum (fun _ k => k) ≤ d) →
      F.HasEval φ ∧ (∑' m, |F.evalSummand φ m|) ≤ N * R ^ (2 * d)

/-- Tested jet majorants at the short sample and the two noiseless inputs.
Uses FormalBounds, FormalDegree and GramEvaluation. -/
def StepEvaluation.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun _ K X₀ =>
    let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
    ∀ Y : Lattice, let P := Periods.plane.ball X₀.M' Y
      ∀ (V : Config Lattice n),
        (∀ e ∈ Periods.plane.bondsIn P, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
        (∀ B : Finset Lattice, P ⊆ B → ∀ Z ∈ X.calm B K, ∀ j < 8,
          (PowerSeries.coeff j ((X₀.shortIn n).exponentAt Y)).HasEvalJets
            (fun V' => X₀.legs Y V' (X.noiseField B Z)) 8 V) ∧
        (∀ j < 6, ((X₀.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
        ((X₀.formalIn n).second Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V ∧
        ((X₀.formalIn n).fourth Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V

end SigmaModel
