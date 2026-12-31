module

public import SigmaModel.Proofs.Exp.TorusWeights.RegionKernels
public import SigmaModel.Proofs.Exp.TorusWeights.SpinTransport
public import SigmaModel.Proofs.Exp.TorusWeights.Plaquette
public import SigmaModel.Proofs.Exp.Translation.EnergyReindex

/-! Transport of the finite energy data on the common lift (paper L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))

include h

theorem RegionLift.isoN_plaquette_eq (hk : KernelData X) {r : Lattice} {t : RowOf Lattice}
    (hr : r ∈ Y.T'.plaquettesIn P) (ht : t.2 ∈ Y.T'.bondsIn P) :
    X.ker.isoN (.inr (X.T'.proj r)) (t.1, X.T'.projEdge t.2) = Y.ker.isoN (.inr r) t := by
  have hr' := hr
  simp only [Periods.plaquettesIn, Finset.mem_filter] at hr'
  rw [h.plane_ker]
  exact isoN_plaquette_project X.T X.T' h.patch.grid hk.covariant h.patch.long r t
    (h.cut_size hr'.1 (coarse_place_mem ht) (plaquette_near_base h.patch.grid r)
      (mark_near_parent h.patch.grid (.inr (.inr t.2))))

/-- The normal-map row equivalence includes the coarse bond rows and the plaquettes. -/
@[expose] noncomputable def RegionLift.normalEquiv :
    (Fin 2 × Y.T'.bondsIn P) ⊕ Y.T'.plaquettesIn P ≃
      (Fin 2 × X.T'.bondsIn P') ⊕ X.T'.plaquettesIn P' :=
  ((Equiv.refl (Fin 2)).prodCongr h.coarseEdgesEquiv).sumCongr h.plaquetteEquiv

/-- The two finite energy data are identical after reindexing their four index sets, provided
the local mask values and the observation directions have been matched. -/
theorem RegionLift.energy_eq (hk : KernelData X) (clip : Bool) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n) (hq : SpinAgreement (Y := Y) (X := X) (C := C) q q')
    (a : Lattice → Amb n) (a' : G' → Amb n) (ha : ∀ o ∈ P, a' (X.T'.proj o) = a o)
    (hm : ∀ e ∈ Y.edges P,
      X.T.mask X.S.rStar X.u q' (X.T.projEdge e) = Y.T.mask Y.S.rStar Y.u q e)
    (hm' : ∀ e ∈ Y.T'.bondsIn P,
      X.T'.mask X.S.rStar X.u' V (X.T'.projEdge e) =
        Y.T'.mask Y.S.rStar Y.u' (fun o => V (X.T'.proj o)) e) :
    reindexEnergy (X.energyIn P' clip q' V a') h.edgesEquiv h.coarseEdgesEquiv
        h.blocksEquiv h.normalEquiv =
      Y.energyIn P clip q (fun o => V (X.T'.proj o)) a := by
  unfold reindexEnergy StepOn.energyIn
  have hS : Y.S = X.S := congrArg StepData.S h.folded.data
  have hu : Y.u = X.u := congrArg StepData.u h.folded.data
  have hu' : Y.u' = X.u' := congrArg StepData.u' h.folded.data
  congr 1
  · rw [hS]
  · rw [hS]
  · exact hu.symm
  · exact hu'.symm
  · funext e f
    exact h.root_eq hk e.property f.property
  · funext e f
    exact h.root'_eq hk e.property f.property
  · funext r t
    rcases r with ⟨i,e⟩ | o
    · exact h.isoM_fine_eq hk (r := (i, e.val)) (t := (t.1, t.2.val))
        e.property t.2.property
    · exact h.isoM_block_eq hk (t := (t.1, t.2.val)) o.property t.2.property
  · funext r t
    rcases r with ⟨i,e⟩ | o
    · exact h.isoN_edge_eq hk (r := (i, e.val)) (t := (t.1, t.2.val))
        e.property t.2.property
    · exact h.isoN_plaquette_eq hk (t := (t.1, t.2.val)) o.property t.2.property
  · funext e
    exact hm e e.property
  · funext e
    cases clip
    · rfl
    · exact hm' e e.property
  · funext e
    exact h.diff_eq hq e.property
  · funext e
    have hd (t : EdgeOf Lattice) : X.T'.diff V (X.T'.projEdge t) =
        Y.T'.diff (fun o => V (X.T'.proj o)) t := by
      rw [h.folded.plane.2, Periods.diff_periodic]
    exact hd e
  · funext o
    change (V (X.T'.proj o) : Amb n) - a' (X.T'.proj o) =
      (V (X.T'.proj o) : Amb n) - a o
    rw [ha o o.property]

end SigmaModel.TorusWeightsProof

