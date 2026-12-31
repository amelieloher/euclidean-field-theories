module

public import SigmaModel.Proofs.Exp.TorusWeights.SpinTransport
public import SigmaModel.Proofs.Exp.TorusWeights.Covariance
public import SigmaModel.Proofs.Exp.Translation.StateKernels
public import SigmaModel.Proofs.Exp.Components.MaskLocal
public import SigmaModel.Proofs.Exp.SquareSymmetry.Spin

/-! Kinetic masks on a common lift of the selection (paper L1501, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ExpTranslation

/-- A torus mask is the plane mask of the periodic extension at any chosen lift. -/
theorem mask_project {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (q : Config G n) (e : EdgeOf Lattice) (R u : ℝ) :
    T.mask R u q (T.projEdge e) =
      Periods.plane.mask R u (fun x => q (T.proj x)) e := by
  let a := T.lift (T.proj e.1) - e.1
  let Q : Config Lattice n := fun x => q (T.proj x)
  have ha : T.proj a = 0 := by simp [a, T.proj_lift]
  have he : edgeShift a e = (T.lift (T.proj e.1), e.2) := by
    apply Prod.ext
    · change e.1 + a = _
      dsimp [a]
      abel
    · rfl
  have hQ : (fun x => Q (x - a)) = Q := by
    funext x
    simp [Q, ha]
  have hm := mask_shift a Q e R u
  rw [hQ, he] at hm
  rw [← hm]
  rfl

open RestoreExponentProof in
/-- Euclidean distance of bond bases is bounded by their midpoint distance plus one. -/
theorem bond_base_dist (e f : EdgeOf Lattice) :
    euclNorm (f.1 - e.1) ≤ bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) + 1 := by
  have hu (i : Fin 2) : euclNorm (unitStep i) ≤ 1 :=
    (ObsLoads.euclNorm_le_stepNorm _).trans (by rw [ObsLoads.stepNorm_unit, Nat.cast_one])
  have he : 2 • (f.1 - e.1) =
      -(edgePlace e - edgePlace f) + (unitStep e.2 - unitStep f.2) := by
    rw [Tools.edge_place_eq, Tools.edge_place_eq]
    abel
  have h1 := ObsLoads.euclNorm_add_le (-(edgePlace e - edgePlace f))
    (unitStep e.2 - unitStep f.2)
  rw [← he, Tools.eucl_two, ObsLoads.euclNorm_neg] at h1
  have h2 := ObsLoads.euclNorm_add_le (unitStep e.2) (-unitStep f.2)
  rw [← sub_eq_add_neg, ObsLoads.euclNorm_neg] at h2
  rw [ExpSquareSymmetry.bondDist_places]
  linarith [ObsLoads.euclNorm_le_stepNorm (edgePlace e - edgePlace f), hu e.2, hu f.2]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ} (h : RegionLift X Y C w₀ w)

open Bg.Polymer RestoreExponentProof

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))

/-- Sampled fields agree on the lifted region and use parent values outside it. -/
structure SampleAgreement (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    : Prop extends SpinAgreement (X := X) (Y := Y) (C := C) q q' where
  outside_plane : ∀ x ∉ Y.sites P, q x = Y.parent (fun o => V (X.T'.proj o)) x
  outside_torus : ∀ x ∉ X.sites P', q' x = X.parent V x

variable {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    (hq : SampleAgreement (X := X) (Y := Y) (C := C) V q q')

include h hq

/-- A short neighbourhood of the region has identical spin readouts: outside the region the
readout is the parent, and no periodic translate of the region can enter this neighbourhood. -/
theorem RegionLift.near_spin (hs : 1 ≤ X.M) {x y : Lattice} (hy : y ∈ Y.sites P)
    (hd : euclNorm (x - y) ≤ X.M + 2) : q' (X.T.proj x) = q x := by
  by_cases hx : x ∈ Y.sites P
  · exact hq.sites x hx
  · have hx' : X.T.proj x ∉ X.sites P' := by
      intro hh
      rw [← h.sites_image] at hh
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hh
      have he := ObsLoads.euclNorm_add_le (x - y) (y - z)
      rw [sub_add_sub_cancel] at he
      have ht := h.fine_diameter hy hz
      have hl := ExpReferenceWindows.long_fine h.patch.grid h.patch.coarse h.patch.long
      have hsize : euclNorm (x - z) < X.g.side * w := by
        linarith [h.margin, show (1 : ℝ) ≤ (X.M : ℝ) by exact_mod_cast hs]
      have hEq := ExpReferenceWindows.eq_of_proj_eq X.T hl hzx.symm hsize
      exact hx (hEq.symm ▸ hz)
    rw [hq.outside_plane x hx, hq.outside_torus _ hx', h.parent_eq]

/-- The fine mask of each internal edge is identical for the matched sample. -/
theorem RegionLift.mask_eq (hs : 1 ≤ X.M) (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hm : X.S.rStar * Real.log (2 / X.u) ≤ X.M) {e : EdgeOf Lattice}
    (he : e ∈ Y.edges P) :
    X.T.mask X.S.rStar X.u q' (X.T.projEdge e) = Y.T.mask Y.S.rStar Y.u q e := by
  rw [mask_project, h.folded.plane.1,
    show Y.S = X.S from congrArg StepData.S h.folded.data,
    show Y.u = X.u from congrArg StepData.u h.folded.data]
  apply ExpComponents.mask_congr Periods.plane _ _ hR hu e
  intro b hb
  obtain ⟨f, rfl⟩ := planeEdgeEquiv.surjective b
  change bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) <
    X.S.rStar * Real.log (2 / X.u) at hb
  have he' := he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at he'
  have hd := bond_base_dist e f
  have hd0 : euclNorm (f.1 - e.1) ≤ (X.M : ℝ) + 2 := by linarith
  have hd1 : euclNorm (f.1 + unitStep f.2 - e.1) ≤ (X.M : ℝ) + 2 := by
    have ht := ObsLoads.euclNorm_add_le (f.1 - e.1) (unitStep f.2)
    rw [show f.1 - e.1 + unitStep f.2 = f.1 + unitStep f.2 - e.1 by abel] at ht
    have hu' := (ObsLoads.euclNorm_le_stepNorm (unitStep f.2)).trans
      (by rw [ObsLoads.stepNorm_unit, Nat.cast_one])
    linarith
  rw [plane_diff_extend, plane_diff_extend]
  unfold Periods.diff
  change (q' (X.T.proj (f.1 + unitStep f.2)) : Amb n) - q' (X.T.proj f.1) =
    (q (f.1 + unitStep f.2) : Amb n) - q f.1
  rw [h.near_spin hq hs he'.1 hd0, h.near_spin hq hs he'.1 hd1]

end SigmaModel.TorusWeightsProof
