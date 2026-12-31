module

public import SigmaModel.Proofs.Step.LowExpansion.PolynomialWindow
public import SigmaModel.Proofs.Step.WindowRetained.CommonMatrixRead

/-! Short polynomial graph at any inner origin, LowWindowRetainedBound (L2050–L2060).
Adapts this repository's LowExpansion.PolynomialWindow. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical ExpCentreMean LocSiteSums LocNear LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

include D in
theorem poly_retained_short {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice)
    (hx : (I).parent x = o₀)
    (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
    (hM : 400 ≤ X₀.M) (hr : polyLength r ≤ X₀.M/1000) :
    blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R := by
  intro o ho
  simp only [blocksOf,Finset.mem_image] at ho
  obtain ⟨y,hy,rfl⟩ := ho
  apply retained_parent Z D x y hx hY
  rw [plane_poly_edges] at hy
  have hh := poly_site_dist r X₀.sym (toPlane x) hy
  rw [toLattice_toPlane] at hh
  have hm : (400:ℝ) ≤ X₀.M := by exact_mod_cast hM
  exact hh.trans (by
    change 4+4*polyLength r ≤ (X₀.M:ℝ)/20
    linarith)

end SigmaModel.WindowRetained.CommonRead
