module

public import SigmaModel.Proofs.Step.Taylor.ClippedFields
public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Finitely many nonzero bond differences of the clipped, turned fields (L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical LocSiteSums

/-- The bijection corresponding to a square symmetry. -/
@[expose] noncomputable def squareEquiv (γ : Bool × Bool × Bool) : Lattice ≃ Lattice :=
  let γ' := Classical.choose (sqMap_leftInverse γ)
  let h := Classical.choose_spec (sqMap_leftInverse γ)
  ⟨symMap γ, symMap γ',
    fun x => by
      change symMap γ' (toLattice (sqMap γ (toPlane x))) = x
      rw [symMap_toLattice, h.1, toLattice_toPlane],
    fun x => by
      change symMap γ (toLattice (sqMap γ' (toPlane x))) = x
      rw [symMap_toLattice, h.2, toLattice_toPlane]⟩

/-- The square symmetry about a specified anchor. -/
@[expose] noncomputable def centeredEquiv (γ : Bool × Bool × Bool) (Y : Lattice) :
    Lattice ≃ Lattice :=
  (Equiv.addRight (-Y)).trans ((squareEquiv γ).trans (Equiv.addLeft Y))

theorem centeredEquiv_apply (γ : Bool × Bool × Bool) (Y x : Lattice) :
    centeredEquiv γ Y x = Y + symMap γ (x - Y) := by
  simp [centeredEquiv, squareEquiv, sub_eq_add_neg]

/-- All sites whose turned clipped values need be read. -/
@[expose] noncomputable def readSites (X : StepData) (Y : Lattice) : Finset Lattice :=
  X.sym.biUnion fun γ => (Periods.plane.ball X.M' Y).image (centeredEquiv γ Y).symm

/-- All bonds on which the clipped, turned field can have a nonzero difference. -/
@[expose] noncomputable def readEdges (X : StepData) (Y : Lattice) : Finset (EdgeOf Lattice) :=
  (readSites X Y).biUnion fun x =>
    Finset.univ.biUnion fun i : Fin 2 => {(x, i), (x - unitStep i, i)}

private theorem readSites_mem (X : StepData) (Y x : Lattice) {γ : Bool × Bool × Bool}
    (hγ : γ ∈ X.sym) (hx : centeredEquiv γ Y x ∈ Periods.plane.ball X.M' Y) :
    x ∈ readSites X Y := by
  exact Finset.mem_biUnion.mpr ⟨γ, hγ,
    Finset.mem_image.mpr ⟨_, hx, Equiv.symm_apply_apply _ _⟩⟩

/-- Outside the read edges both endpoints of the turned clipped field equal the pole. -/
theorem outside_readEdges {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    {γ : Bool × Bool × Bool} (hγ : γ ∈ X.sym) {f : EdgeOf Lattice}
    (hf : f ∉ readEdges X Y) :
    clipped X Y V (Y + symMap γ (f.1 - Y)) = V Y ∧
      clipped X Y V (Y + symMap γ (f.1 + unitStep f.2 - Y)) = V Y := by
  have hb : f.1 ∉ readSites X Y := fun h => hf (Finset.mem_biUnion.mpr
    ⟨_, h, Finset.mem_biUnion.mpr ⟨f.2, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩)
  have ht : f.1 + unitStep f.2 ∉ readSites X Y := fun h => hf (Finset.mem_biUnion.mpr
    ⟨_, h, Finset.mem_biUnion.mpr ⟨f.2, Finset.mem_univ _, by simp⟩⟩)
  have hb' : Y + symMap γ (f.1 - Y) ∉ Periods.plane.ball X.M' Y := by
    intro hx
    apply hb
    apply readSites_mem X Y f.1 hγ
    rwa [centeredEquiv_apply]
  have ht' : Y + symMap γ (f.1 + unitStep f.2 - Y) ∉ Periods.plane.ball X.M' Y := by
    intro hx
    apply ht
    apply readSites_mem X Y (f.1 + unitStep f.2) hγ
    rwa [centeredEquiv_apply]
  exact ⟨by simp [clipped, hb'], by simp [clipped, ht']⟩

end SigmaModel.ModelTaylorAux


