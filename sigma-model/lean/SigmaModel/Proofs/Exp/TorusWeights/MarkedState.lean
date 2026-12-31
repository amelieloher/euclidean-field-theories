module

public import SigmaModel.Proofs.Exp.TorusWeights.StateTests

/-! Correspondence of the marked energy and the selected affine squares (L1501–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))

/-- The data of the two corresponding samples and their auxiliary choices. -/
structure MatchedState (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    (A₀ : Lattice → Option Lattice) (A : G' → Option Lattice) : Prop where
  region : RegionLift X Y C w₀ w
  integration : IntegrationData X
  spin : SampleAgreement (X := X) (Y := Y) (C := C) V q q'
  choice : ∀ o ∈ P, A (X.T'.proj o) = A₀ o
  offset : ∀ o k, A₀ o = some k → k ∈ X.g.block

variable {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'
local notation "R" => ((Fin 2 × Subtype (fun x => x ∈ Y.edges P)) ⊕
  Subtype (fun o => o ∈ P))

include h

omit h in
theorem clip_eq : decide (hasOutput m') = decide (hasOutput m) := by
  by_cases hp : hasOutput m
  · simp [hp, (hasOutput_eq (X := X) (C := C)).mpr hp]
  · simp [hp, mt (hasOutput_eq (X := X) (C := C)).mp hp]

/-- The energy including the actual choice of auxiliary direction is the reindexed energy. -/
theorem MatchedState.energy_eq :
    reindexEnergy (X.energyIn P' (decide (hasOutput m')) q' V (X.chosen A q'))
      h.region.edgesEquiv h.region.coarseEdgesEquiv h.region.blocksEquiv h.region.normalEquiv =
    Y.energyIn P (decide (hasOutput m)) q (V₀ V) (Y.chosen A₀ q) := by
  rw [clip_eq (X := X) (C := C)]
  exact h.region.energy_eq h.integration.toKernelData _ V q q' h.spin.toSpinAgreement _ _
    (fun _ ho => h.region.chosen_eq h.spin.toSpinAgreement ho (h.choice _ ho) (h.offset _))
    (fun _ he => h.region.mask_eq h.spin h.integration.M_pos h.integration.radius
      h.integration.threshold h.integration.mask_radius he)
    (fun e _ => h.region.output_mask_eq V e)

theorem MatchedState.selected_iff (r : R) :
    projRow X.T X.T' (rawRowVal r) ∈ X.rows P' m' ↔ rawRowVal r ∈ Y.rows P m := by
  rcases r with ⟨i,e⟩ | o
  · have he := e.property
    have he' : X.T.projEdge e ∈ X.edges P' :=
      h.region.edges_image ▸ Finset.mem_image_of_mem _ he
    have hbase := he
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hbase
    change Sum.inl (i, X.T.projEdge e.val) ∈ X.rows P' m' ↔
      Sum.inl (i, e.val) ∈ Y.rows P m
    rw [mem_rows_fine, mem_rows_fine]
    exact and_congr (iff_of_true he' he) (not_congr (h.region.near_bond hbase.1 (by norm_num)))
  · have ho' : X.T'.proj o ∈ P' :=
      h.region.region_image.symm ▸ Finset.mem_image_of_mem _ o.property
    change Sum.inr (X.T'.proj o) ∈ X.rows P' m' ↔ Sum.inr o.val ∈ Y.rows P m
    rw [mem_rows_block, mem_rows_block]
    exact and_congr (iff_of_true ho' o.property)
      (not_congr (h.region.near_block o.property (by norm_num)))

theorem MatchedState.affine_coord_eq (r : R) :
    X.affineAt s' (X.coord V q') (projRow X.T X.T' (rawRowVal r)) =
      Y.affineAt s (Y.coord (V₀ V) q) (rawRowVal r) := by
  apply h.region.affineAt_eq h.integration V q q' h.spin.toSpinAgreement r
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  exact h.region.coord_eq h.spin.toSpinAgreement V hx.1

end SigmaModel.TorusWeightsProof

