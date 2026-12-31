module

public import SigmaModel.Proofs.Step.WindowRetained.CommonFactors
public import SigmaModel.Proofs.Step.WindowRetained.OutputRead
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Exp.Region.Closed.RegionFree
public import SigmaModel.Proofs.Exp.Components.Closed.WeightLocal
public import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded

/-! Uniform locality and measurability of retained weights on the plane,
LowWindowRetainedBound, L2012–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Bg.Polymer

theorem plane_admits_regular {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X₀ : StepData)
    (D : BulkPart 𝕜 n) {r : ℕ} {δ κ : ℝ} (h : X₀.Admits r δ κ D true)
    (K : ℝ) : (X₀.onPlane D).IsRegular r K δ κ true := by
  obtain ⟨N,_,hδ⟩ := h.regular.smooth.bound
  obtain ⟨M,_,hκ⟩ := h.regular.cover.bound
  have hδ₀ : 0 ≤ δ := by simpa using hδ 0 ∅
  have hκ₀ : 0 ≤ κ := by simpa using hκ 0 ∅ (by simp)
  refine ⟨FormalContraction.plane_coarse X₀.g,fun z hz a => (hz a).elim,
    by rcases h.order with rfl | rfl <;> decide,
    h.regular.smooth,h.regular.cover,⟨hδ₀,h.small⟩,⟨hκ₀,h.small'⟩⟩

/-- The common-region equality and output locality are independent of the
threshold once the input is admitted. -/
structure PlaneLaws {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) : Prop where
  region : ∀ C B V, X.ValidSel C → supportUnion X.supp C ⊆ B →
    X.weightIn B C V = X.selections.weight C V
  locality : ∀ C, X.ValidSel C → DependsOn (X.selections.weight C)
    (supportUnion X.supp C : Set Lattice)
  integrand : ∀ B V, RegionIntegrandBound X B V

theorem uniform_plane_laws (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X₀ => ∀ (𝕜 : Type) [RCLike 𝕜]
      (D : BulkPart 𝕜 n) r δ κ, X₀.Admits r δ κ D true → PlaneLaws (X₀.onPlane D) := by
  have hn' : 2 ≤ n := by omega
  have H := ForDiskSteps.and hn' (RegionFree.proof n Cl hn hCl)
    (WeightLocal.proof n Cl hn hCl)
    (by unfold IsMonotoneForDiskSteps; intros; assumption)
    (by unfold IsMonotoneForDiskSteps; intros; assumption)
  have H' := ForDiskSteps.and hn' H (IntegrandBounded.proof n Cl hn hCl)
    (by unfold IsMonotoneForDiskSteps; intros; assumption)
    (by unfold IsMonotoneForDiskSteps; intros; assumption)
  refine Uniformly.mono hn' H' ?_
  intro m K X₀ hK hnormal H 𝕜 _ D r δ κ hA
  let X := X₀.onPlane D
  have h := H 𝕜 Lattice Lattice X r δ κ rfl (plane_admits_regular X₀ D hA K)
  refine ⟨?_,h.1.2,?_⟩
  · intro C B V hC hS
    rw [h.1.1 C B V hC hS]
    rfl
  · intro B V
    exact ⟨fun C hC hS hgood => h.2 C B V (fun _ => none) hC hS hgood⟩

end SigmaModel.WindowRetained
