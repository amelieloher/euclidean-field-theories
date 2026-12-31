module

public import SigmaModel.Proofs.Step.WindowRetained.OriginCalm
public import SigmaModel.Proofs.Step.WindowRetained.WindowValueLocal
public import SigmaModel.Proofs.Step.WindowRetained.CalmOrderBudget
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! Transfer common-pole deterministic comparisons to the physical origin sums
with their finite read set, LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical CommonRead

variable {n : ℕ} (X₀ : StepData) (Y o : Lattice) (B : Finset Lattice)
  (L : Finset (StepLabel Lattice Lattice))
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (J : Finset (Leg Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "E" => Periods.plane.bondsIn P

theorem origin_calm_jet_transfer (hg : X₀.g.IsLawful) (hM : 100*(X₀.g.side:ℝ) ≤ X₀.M)
    (hKu : 0 < X₀.Kc*X₀.u) (hu : 0 < X₀.u')
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ P)
    (hm : ∀ V, (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u') →
      CalmReadMargins X ((X).calmState B (constantExtension P Y V) Z) P)
    (A₆ A₄ A₂ : ℝ)
    (h₆ : Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => commonFactor Y B Z o 0 V+commonFactor Y B Z o 1 V-
        windowFormalValue Y B Z o J 6 V) A₆)
    (h₄ : Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => commonFactor Y B Z o 0 V-windowFormalValue Y B Z o J 4 V) A₄)
    (h₂ : Periods.plane.SmoothLe 8 X₀.u' Y E (commonFactor Y B Z o 0) A₂) :
    Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => originFirst X B P Y L o 0 V Z+originFirst X B P Y L o 1 V Z-
        windowFormalValue Y B Z o J 6 V) A₆ ∧
    Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => originFirst X B P Y L o 0 V Z-windowFormalValue Y B Z o J 4 V) A₄ ∧
    Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o 0 · Z) A₂ := by
  have he (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u')
      (j : Fin 2) := calm_origin_identity X₀ Y B L Z hg hM hKu hL o j V (hm V hV)
  refine ⟨Tools.smoothLe_congr_test hu (smoothLe_constant_extension _ P Y _ hu.le h₆) ?_,
    Tools.smoothLe_congr_test hu (smoothLe_constant_extension _ P Y _ hu.le h₄) ?_,
    Tools.smoothLe_congr_test hu (smoothLe_constant_extension _ P Y _ hu.le h₂) ?_⟩
  · intro V hV
    rw [he V hV 0,he V hV 1,window_value_extension X₀ Y o B Z J 6 V]
  · intro V hV
    rw [he V hV 0,window_value_extension X₀ Y o B Z J 4 V]
  · intro V hV
    exact (he V hV 0).symm

end SigmaModel.WindowRetained
