module

public import SigmaModel.Proofs.Step.WindowRetained.OriginFactors
public import SigmaModel.Proofs.Step.WindowRetained.UniformCalmMargins
public import SigmaModel.Proofs.Step.WindowRetained.ExtensionJets
public import SigmaModel.Proofs.Step.WindowRetained.CommonValues

/-! The ordinary factor sums agree with their unmasked exponents on the
tested calm-event configurations, LowWindowRetainedBound, L2026–L2038. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice) (B : Finset Lattice)
  (L : Finset (StepLabel Lattice Lattice))
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "E" => Periods.plane.bondsIn P

/-- The tested field extension preserves the chord conditions. -/
theorem extension_good (V : Config Lattice n)
    (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u') :
    ∀ e ∈ E, ‖Periods.plane.diff (constantExtension P Y V) e‖ < 4*X₀.u' := by
  intro e he
  have hv := hV e he
  simp only [Periods.bondsIn,mem_filter,mem_product] at he
  simpa only [Periods.diff,constantExtension,ite_eq_left he.1.1,ite_eq_left he.2] using hv

theorem calm_origin_identity (hg : X₀.g.IsLawful) (hM : 100*(X₀.g.side:ℝ) ≤ X₀.M)
    (hKu : 0 < X₀.Kc*X₀.u)
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ P)
    (o : Lattice) (j : Fin 2) (V : Config Lattice n)
    (hm : CalmReadMargins X ((X).calmState B (constantExtension P Y V) Z) P) :
    originFirst X B P Y L o j V Z =
      commonFactor Y B Z o j (constantExtension P Y V) := by
  unfold originFirst originLabels commonFactor
  exact retained_origin_sum X P o j _ L hL (fun k hk R hR =>
    calm_att_one X _ hg (FormalContraction.plane_coarse X₀.g) hM hKu
      (by
        have hh := (term_support_iff X P o R k).mpr hR
        simpa [StepOn.supp,StepLabel.IsMark,StepOn.place] using hh) hm)

theorem calm_repeat_identity (hg : X₀.g.IsLawful) (hM : 100*(X₀.g.side:ℝ) ≤ X₀.M)
    (hKu : 0 < X₀.Kc*X₀.u)
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ P)
    (o : Lattice) (V : Config Lattice n)
    (hm : CalmReadMargins X ((X).calmState B (constantExtension P Y V) Z) P) :
    originRepeat X B P Y L o V Z = 0 := by
  rw [origin_repeat_eq]
  exact calm_repetition_zero X P L (fun a ha => ((hL a).mp ha).2) _
    o hg (FormalContraction.plane_coarse X₀.g) hM hKu hm

end SigmaModel.WindowRetained
