module

public import SigmaModel.Proofs.Exp.TorusWeights.PathLift
public import SigmaModel.Proofs.Exp.TorusWeights.LocalExponent
public import SigmaModel.Proofs.Exp.Translation.NonlocalTerms

/-! Kinetic tail terms and their retained path keys (paper L1463–L1467, L1752, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

theorem path_pair_connected (e f₁ f₂ : EdgeOf Lattice) :
    Periods.plane.Connected (bondPathSites e f₁ ∪ bondPathSites e f₂) := by
  simpa [Periods.plane, AddMonoidHom.coe_id] using
    ExpTail.coarse_path_connected Periods.plane e f₁ f₂

theorem path_pair_anchor (e f₁ f₂ : EdgeOf Lattice) :
    e.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ := by
  simp [bondPathSites, pathSites, Finset.mem_Icc]

theorem path_pair_ends (e f₁ f₂ : EdgeOf Lattice) :
    f₁.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₁.1 + unitStep f₁.2 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₂.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₂.1 + unitStep f₂.2 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ := by
  simp [bondPathSites, pathSites, Finset.mem_Icc]

/-- Moving all retained paths by a period preserves the projected sites. -/
theorem path_pair_image_shift {H : Type} [AddCommGroup H] (T : Periods H) {a : Lattice}
    (ha : T.proj a = 0) (e f₁ f₂ : EdgeOf Lattice) :
    (bondPathSites (edgeShift a e) (edgeShift a f₁) ∪
      bondPathSites (edgeShift a e) (edgeShift a f₂)).image T.proj =
    (bondPathSites e f₁ ∪ bondPathSites e f₂).image T.proj := by
  rw [bondPathSites_shift, bondPathSites_shift]
  ext z
  simp only [Finset.mem_image, Finset.mem_union, siteShift]
  constructor
  · rintro ⟨x, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), hz⟩
    · exact ⟨y, Or.inl hy, by simpa [ha] using hz⟩
    · exact ⟨y, Or.inr hy, by simpa [ha] using hz⟩
  · rintro ⟨y, hy | hy, rfl⟩
    · exact ⟨y + a, Or.inl ⟨y, hy, rfl⟩, by simp [ha]⟩
    · exact ⟨y + a, Or.inr ⟨y, hy, rfl⟩, by simp [ha]⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

/-- The change from a plane origin to the chosen lift of its projection is a period. -/
theorem lift_edge_shift {H : Type} [AddCommGroup H] (T : Periods H) (e : EdgeOf Lattice) :
    let a := T.lift (T.proj e.1) - e.1
    T.proj a = 0 ∧
      ((T.lift (T.projEdge e).1, (T.projEdge e).2) : EdgeOf Lattice) = edgeShift a e := by
  dsimp only
  constructor
  · simp [T.proj_lift]
  · apply Prod.ext
    · change T.lift (T.proj e.1) = e.1 + (T.lift (T.proj e.1) - e.1)
      abel
    · rfl

theorem edge_proj_shift {H : Type} [AddCommGroup H] (T : Periods H) {a : Lattice}
    (ha : T.proj a = 0) (e : EdgeOf Lattice) :
    T.projEdge (edgeShift a e) = T.projEdge e := by
  simp [Periods.projEdge, ha]

theorem shifted_edgeKer (β : EdgeCoef) (a : Lattice) (e u : EdgeOf Lattice) :
    edgeKer β (edgeShift a e) (edgeShift a u) = edgeKer β e u := by
  simp [edgeKer]

theorem shifted_edgeDist (a : Lattice) (e u : EdgeOf Lattice) :
    placeDist (edgePlace (edgeShift a e)) (edgePlace (edgeShift a u)) =
      placeDist (edgePlace e) (edgePlace u) := by
  exact (by
    change placeDist (edgePlace (e.1 + a, e.2)) (edgePlace (u.1 + a, u.2)) = _
    rw [edgePlace_shift, edgePlace_shift, planePlaceDist_shift])

theorem shifted_coarseDist (g : StepGrid) (a : Lattice) (e u : EdgeOf Lattice) :
    placeDist (g.coarsePlace (edgeShift a e)) (g.coarsePlace (edgeShift a u)) =
      placeDist (g.coarsePlace e) (g.coarsePlace u) := by
  change placeDist (g.coarsePlace (e.1 + a, e.2)) (g.coarsePlace (u.1 + a, u.2)) = _
  rw [coarsePlace_shift, coarsePlace_shift, planePlaceDist_shift]

include h

theorem MatchedState.path_edges_mem {B : Finset Lattice} (hB : B ⊆ P)
    (e : EdgeOf Lattice) (r : EdgeOf Lattice × EdgeOf Lattice)
    (hk : blocksOf Y.g Y.T Y.T' (bondPathSites e r.1 ∪ bondPathSites e r.2) = B) :
    r.1 ∈ Y.edges P ∧ r.2 ∈ Y.edges P := by
  let Q := bondPathSites e r.1 ∪ bondPathSites e r.2
  have hsites : Q ⊆ Y.sites P := by
    intro x hx
    apply (h.region.mem_sites_iff x).mpr
    apply hB
    rw [← hk]
    let _ : DecidableEq Lattice := Classical.decEq Lattice
    exact Finset.mem_image_of_mem _ hx
  have hend := path_pair_ends e r.1 r.2
  have hE (u : EdgeOf Lattice) (h₁ : u.1 ∈ Q) (h₂ : u.1 + unitStep u.2 ∈ Q) :
      u ∈ Y.edges P := by
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true]
    refine ⟨hsites h₁, ?_⟩
    have hl : Y.T.tip u = u.1 + unitStep u.2 := by rw [h.region.folded.plane.1]; rfl
    rw [hl]
    exact hsites h₂
  exact ⟨hE r.1 hend.1 hend.2.1, hE r.2 hend.2.2.1 hend.2.2.2⟩

/-- One input kinetic tail summand transports after changing the origin to its torus lift. -/
theorem MatchedState.tailInSummand_eq {B : Finset Lattice} (hB : B ⊆ P)
    {e : EdgeOf Lattice} (he : e ∈ Y.edges P) (r : EdgeOf Lattice × EdgeOf Lattice) :
    let a := X.T.lift (X.T.proj e.1) - e.1
    X.tailInSummand s' (B.image X.T'.proj) (X.T.projEdge e)
      (edgeShift a r.1, edgeShift a r.2) = Y.tailInSummand s B e r := by
  dsimp only
  let a := X.T.lift (X.T.proj e.1) - e.1
  change X.tailInSummand s' (B.image X.T'.proj) (X.T.projEdge e)
    (edgeShift a r.1, edgeShift a r.2) = Y.tailInSummand s B e r
  have ⟨ha, heq⟩ := lift_edge_shift X.T e
  change X.T.proj a = 0 at ha
  change _ = edgeShift a e at heq
  have hYlift (x : Lattice) : Y.T.lift x = x := by rw [h.region.folded.plane.1]; rfl
  have hYproj : (Y.T.proj : Lattice → Lattice) = id := by
    rw [h.region.folded.plane.1]
    rfl
  have hYedge (u : EdgeOf Lattice) : Y.T.projEdge u = u := by
    rw [h.region.folded.plane.1]
    rfl
  have hbase := he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at hbase
  have hkey := h.region.fine_key_iff hB (path_pair_connected e r.1 r.2)
    hbase.1 (path_pair_anchor e r.1 r.2)
  have hM := congrArg StepData.M h.region.folded.data
  have hO := congrArg StepData.O h.region.folded.data
  obtain ⟨ε, hε⟩ := h.integration.root
  have hId (S : Finset Lattice) :
      @Finset.image Lattice Lattice (Classical.decEq Lattice) id S = S := by
    ext z
    simp
  unfold StepOn.tailInSummand
  dsimp only
  rw [heq, hYlift, hYproj, hId, hM, hO, hε]
  simp only [path_pair_image_shift X.T ha, shifted_edgeDist, shifted_edgeKer,
    edge_proj_shift X.T ha, hYedge, hkey, Prod.eta]
  split_ifs with hk
  · have hE := h.path_edges_mem hB e r hk.1
    rw [h.region.diff_eq h.spin.toSpinAgreement hE.1,
      h.region.diff_eq h.spin.toSpinAgreement hE.2]
  · rfl

end SigmaModel.TorusWeightsProof
