module

public import SigmaModel.Proofs.Exp.TorusWeights.Covariance
public import SigmaModel.Proofs.Exp.TorusWeights.KernelEntries
public import SigmaModel.Proofs.Exp.TorusWeights.RowEntries

/-! Equality of all truncated row coefficients on the common finite region (L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation ExpReferenceWindows

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))

/-- The identities of the plane kernels that are used in the matched region. -/
structure KernelData (X : StepOn 𝕜 n G G') : Prop extends PrecisionData X where
  root' : ∃ ε : EdgeCoef, X.O.root' = edgeKer ε
  covariant : X.O.IsCovariant X.g
  exact : X.O.IsExact unitStep unitStep X.S.c₀

include h

theorem RegionLift.plane_ker : Y.ker = X.cutO := by
  unfold StepOn.ker
  rw [h.folded.plane.1, h.folded.plane.2, fold_plane]
  exact congrArg StepData.cutO h.folded.data

theorem RegionLift.cut_size {a b o z : Lattice} (ho : o ∈ P) (hz : z ∈ P)
    (ha : placeDist a (X.g.blockPlace o) ≤ 2 * X.g.side)
    (hb : placeDist b (X.g.blockPlace z) ≤ 2 * X.g.side) :
    placeDist a b + cutRange X.M < X.g.side * w := by
  have hcut : (cutRange X.M : ℝ) ≤ X.M := by
    exact_mod_cast (Nat.div_le_self (X.M / 10 ^ 5) 10).trans (Nat.div_le_self X.M (10 ^ 5))
  linarith [h.patch.place_diameter ho hz ha hb, h.margin, Nat.cast_nonneg (α := ℝ) X.M]

theorem RegionLift.fine_place {e : EdgeOf Lattice} (he : e ∈ Y.edges P) :
    X.g.index e.1 ∈ P := by
  apply h.parent_mem
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at he
  exact he.1

omit [AddCommGroup G] [AddCommGroup G'] h in
theorem coarse_place_mem {e : EdgeOf Lattice} (he : e ∈ Y.T'.bondsIn P) :
    e.1 ∈ P := by
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at he
  exact he.1

theorem RegionLift.root_eq (hk : KernelData X) {e f : EdgeOf Lattice}
    (he : e ∈ Y.edges P) (hf : f ∈ Y.edges P) :
    X.ker.root (X.T.projEdge e) (X.T.projEdge f) = Y.ker.root e f := by
  obtain ⟨ε, hε⟩ := hk.root
  rw [h.plane_ker]
  exact root_project X.T X.T' hε (long_fine h.patch.grid h.patch.coarse h.patch.long)
    e f (h.cut_size (h.fine_place he) (h.fine_place hf)
      (mark_near_parent h.patch.grid (.inl e)) (mark_near_parent h.patch.grid (.inl f)))

theorem RegionLift.root'_eq (hk : KernelData X) {e f : EdgeOf Lattice}
    (he : e ∈ Y.T'.bondsIn P) (hf : f ∈ Y.T'.bondsIn P) :
    X.ker.root' (X.T'.projEdge e) (X.T'.projEdge f) = Y.ker.root' e f := by
  obtain ⟨ε, hε⟩ := hk.root'
  rw [h.plane_ker]
  exact root'_project X.T X.T' hε h.patch.grid h.patch.long e f
    (h.cut_size (coarse_place_mem he) (coarse_place_mem hf)
      (mark_near_parent h.patch.grid (.inr (.inr e)))
      (mark_near_parent h.patch.grid (.inr (.inr f))))

theorem RegionLift.isoM_fine_eq (hk : KernelData X) {r t : RowOf Lattice}
    (hr : r.2 ∈ Y.edges P) (ht : t.2 ∈ Y.T'.bondsIn P) :
    X.ker.isoM (.inl (r.1, X.T.projEdge r.2)) (t.1, X.T'.projEdge t.2) =
      Y.ker.isoM (.inl r) t := by
  rw [h.plane_ker]
  exact isoM_fine_project X.T X.T' h.patch.grid h.patch.coarse hk.covariant h.patch.long r t
    (h.cut_size (h.fine_place hr) (coarse_place_mem ht)
      (mark_near_parent h.patch.grid (.inl r.2))
      (mark_near_parent h.patch.grid (.inr (.inr t.2))))

theorem RegionLift.isoM_block_eq (hk : KernelData X) {r : Lattice} {t : RowOf Lattice}
    (hr : r ∈ P) (ht : t.2 ∈ Y.T'.bondsIn P) :
    X.ker.isoM (.inr (X.T'.proj r)) (t.1, X.T'.projEdge t.2) = Y.ker.isoM (.inr r) t := by
  obtain ⟨ε, hε⟩ := hk.root'
  rw [h.plane_ker]
  exact isoM_block_project X.T X.T' h.patch.grid hk.exact hε h.patch.long r t
    (h.cut_size hr (coarse_place_mem ht)
      (mark_near_parent h.patch.grid (.inr (.inl r)))
      (mark_near_parent h.patch.grid (.inr (.inr t.2))))

theorem RegionLift.isoN_edge_eq (hk : KernelData X) {r t : RowOf Lattice}
    (hr : r.2 ∈ Y.T'.bondsIn P) (ht : t.2 ∈ Y.T'.bondsIn P) :
    X.ker.isoN (.inl (r.1, X.T'.projEdge r.2)) (t.1, X.T'.projEdge t.2) =
      Y.ker.isoN (.inl r) t := by
  rw [h.plane_ker]
  exact isoN_edge_project X.T X.T' h.patch.grid hk.covariant h.patch.long r t
    (h.cut_size (coarse_place_mem hr) (coarse_place_mem ht)
      (mark_near_parent h.patch.grid (.inr (.inr r.2)))
      (mark_near_parent h.patch.grid (.inr (.inr t.2))))

/-- A site lies close to its own block centre. -/
theorem RegionLift.site_place_bound (x : Lattice) :
    placeDist (2 • x) (X.g.blockPlace (X.g.index x)) ≤ 2 * X.g.side := by
  rw [← plane_place_eq]
  have hh := Tools.place_near_parent h.patch.grid Periods.plane Periods.plane
    (plane_coarse X.g) x
  change Periods.plane.placeDist (2 • x) (X.g.blockPlace (X.g.index x)) ≤ X.g.side at hh
  exact hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])

theorem RegionLift.row_fine_eq (hk : KernelData X) {r : RowOf Lattice} {x : Lattice}
    (hr : r.2 ∈ Y.edges P) (hx : x ∈ Y.sites P) :
    X.rowK (.inl (r.1, X.T.projEdge r.2)) (X.T.proj x) = Y.rowK (.inl r) x := by
  obtain ⟨ε, hε⟩ := hk.root
  have hs : placeDist (edgePlace r.2) (2 • x) + (cutRange X.M + X.g.side + 1 : ℝ) <
      X.g.side * w := by
    have hcut : (cutRange X.M : ℝ) ≤ X.M := by
      exact_mod_cast (Nat.div_le_self (X.M / 10 ^ 5) 10).trans (Nat.div_le_self X.M (10 ^ 5))
    have hd := h.patch.place_diameter (h.fine_place hr) (h.parent_mem hx)
      (mark_near_parent h.patch.grid (.inl r.2)) (h.site_place_bound x)
    change placeDist (edgePlace r.2) (2 • x) ≤ _ at hd
    linarith [h.margin, hk.scale, Nat.cast_nonneg (α := ℝ) X.M]
  unfold StepOn.rowK
  simp only [Sum.elim_inl]
  rw [h.plane_ker, h.folded.plane.1, show Y.S = X.S from congrArg StepData.S h.folded.data]
  have hstep : Periods.plane.step = unitStep := by
    funext i
    simp [Periods.step, Periods.plane]
  rw [hstep]
  exact row_project X.T X.T' h.patch.grid (Nat.cast_nonneg _) hε hk.avg hk.absolute
    (long_fine h.patch.grid h.patch.coarse h.patch.long) r x hs

theorem RegionLift.row_block_eq (hk : KernelData X) {r x : Lattice}
    (hr : r ∈ P) (hx : x ∈ Y.sites P) :
    X.rowK (.inr (X.T'.proj r)) (X.T.proj x) = Y.rowK (.inr r) x := by
  have hs : placeDist (X.g.blockPlace r) (2 • x) + X.g.side < X.g.side * w := by
    have hd := h.patch.place_diameter hr (h.parent_mem hx)
      (mark_near_parent h.patch.grid (.inr (.inl r))) (h.site_place_bound x)
    change placeDist (X.g.blockPlace r) (2 • x) ≤ _ at hd
    linarith [h.margin, hk.scale, Nat.cast_nonneg (α := ℝ) X.M]
  unfold StepOn.rowK
  simp only [Sum.elim_inr]
  rw [h.plane_ker]
  congr 1
  exact avg_project X.T X.T' h.patch.grid h.patch.coarse hk.avg h.patch.long r x hs

end SigmaModel.TorusWeightsProof

