module

public import SigmaModel.Proofs.Step.WindowRetained.CalmNoise
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Exp.LargeStep.Closed.Margins
public import SigmaModel.Proofs.Step.LowExpansion.MarginBudget

/-! Both local calm margins hold at the common thresholds on the plane,
LowWindowRetainedBound, L2026–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical

@[expose] def PlaneCalmMargins (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop :=
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  0 < X₀.M → 0 ≤ X₀.p → ∀ B Q V Z, Q ⊆ B →
    (∀ e ∈ Periods.plane.bondsIn Q, ‖Periods.plane.diff V e‖ < 4*X₀.u') →
    Z ∈ X.calm B K → CalmReadMargins X (X.calmState B V Z) Q

theorem PlaneCalmMargins.mono {n : ℕ} {X₀ : StepData} {K K' : ℝ}
    (h : PlaneCalmMargins n X₀ K) (hK : 1 ≤ K) (hle : K ≤ K') :
    PlaneCalmMargins n X₀ K' := by
  intro hM hp B Q V Z hQ hV hZ
  exact h hM hp B Q V Z hQ hV
    (LowExpansionAux.calm_mono (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
      (zero_lt_one.trans_le hK) hle hZ)

theorem uniform_calm_margins (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => PlaneCalmMargins n X K := by
  obtain ⟨m,L₀,P₀,h⟩ := Margins.proof n Cl hn hCl
  refine ⟨m,L₀,P₀,fun L hL σ a => ?_⟩
  obtain ⟨W₀,hW₀,h⟩ := h L hL σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  refine ⟨K^2,one_le_pow₀ hK,fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  refine ⟨H₀,fun H hH k hk X₀ hX => ?_⟩
  intro hM hp B Q V Z hQ hV hZ
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  have hReg := Orbit.onPlane_zero_regular (𝕜 := ℝ) (n := n) X₀ (r := 8)
    le_rfl hM K true
  have hlocal := h H hH k hk X₀ hX ℝ Lattice Lattice X 8 0 0 rfl hReg
  apply calm_margins_of_prediction X B Q V Z (zero_lt_one.trans_le hK) le_rfl hp hZ hQ hV
  intro o hB hgood hnoise
  have hh := hlocal B ∅ V (fun x => X.parent V x) Z o 1 hB hgood
    (by simp [StepOn.Near,IsNear]) zero_le_one le_rfl hnoise
  simpa [StepOn.calmState] using And.intro hh.1 hh.2.2

end SigmaModel.WindowRetained
