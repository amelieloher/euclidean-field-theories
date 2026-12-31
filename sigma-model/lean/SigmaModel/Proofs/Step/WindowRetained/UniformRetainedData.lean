module

public import SigmaModel.Proofs.Step.WindowRetained.UniformBasic
public import SigmaModel.Proofs.Step.WindowRetained.PlaneGaussianInputs
public import SigmaModel.Proofs.Step.WindowRetained.UniformCalmMargins
public import SigmaModel.Proofs.Step.WindowRetained.PlaneLaws

/-! Joint thresholds for all retained-window inputs, LowWindowRetainedBound,
L2012–L2060. -/

public section

namespace SigmaModel.WindowRetained

structure RetainedData (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop where
  basic : RetainedBasic n X₀ K
  gaussian : 0 < X₀.M → PlaneGaussianInputs n X₀ K
  margins : PlaneCalmMargins n X₀ K
  laws : ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) r δ κ,
    X₀.Admits r δ κ D true → PlaneLaws (X₀.onPlane D)

theorem uniform_retained_data (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => RetainedData n X K := by
  have hn' : 2 ≤ n := by omega
  have h₁ := Uniformly.and hn' (uniform_basic n Cl hn hCl)
    (uniform_plane_gaussian n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h => h.mono hK hle)
    (fun _ _ _ _ _ _ _ _ hle h hM => (h hM).mono hle)
  have h₂ := Uniformly.and hn' h₁ (uniform_calm_margins n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h => ⟨h.1.mono hK hle,fun hM => (h.2 hM).mono hle⟩)
    (fun _ _ _ _ _ _ _ hK hle h => h.mono hK hle)
  have h₃ := Uniformly.and hn' h₂ (uniform_plane_laws n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h =>
      ⟨⟨h.1.1.mono hK hle,fun hM => (h.1.2 hM).mono hle⟩,h.2.mono hK hle⟩)
    (by unfold IsMonotoneBound; intros; assumption)
  exact Uniformly.mono hn' h₃ fun _ _ _ _ _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end SigmaModel.WindowRetained
