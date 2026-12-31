module

public import SigmaModel.Proofs.Compact.LocalCentres.Orientation
public import SigmaModel.Proofs.Compact.LocalCentres.PatchApprox
public import SigmaModel.Proofs.Compact.LocalCentres.Radial

/-!
# Reading an oriented patch (P2:L1080–1082)

The read maps are injective, preserve distance to the centre, and carry
short-bond charts to short-bond charts.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable {R j : ℕ} [NeZero R]

omit [NeZero R] in
theorem patchEmbed_mem_ball (o : Site R R) (p : Patch j) :
    patchEmbed o p ∈ ball o j := by
  let a : ℕ := ((centeredSite p 0) + j).toNat
  let b : ℕ := ((centeredSite p 1) + j).toNat
  have ha := patch_coord_bound p 0
  have hb := patch_coord_bound p 1
  have ha' : (a : ℤ) = centeredSite p 0 + j := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = centeredSite p 1 + j := Int.toNat_of_nonneg (by omega)
  unfold ball square
  refine Finset.mem_image.mpr ⟨(a,b), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · apply Prod.ext
    · change o.1 - (j : ZMod R) + (a : ZMod R) =
        o.1 + (centeredSite p 0 : ZMod R)
      have hh := congrArg (fun z : ℤ => (z : ZMod R)) ha'
      push_cast at hh
      rw [hh]
      abel
    · change o.2 - (j : ZMod R) + (b : ZMod R) =
        o.2 + (centeredSite p 1 : ZMod R)
      have hh := congrArg (fun z : ℤ => (z : ZMod R)) hb'
      push_cast at hh
      rw [hh]
      abel

/-- One read map from a fixed patch into the coarse grid. -/
structure PatchRead (g : Grid) (x : g.X) (j : ℕ) where
  f : Patch j → g.Y
  injective : Function.Injective f
  radial : ∀ p, siteDist (g.index x) (f p) = siteDist 0 p
  in_ball : ∀ p, f p ∈ ball (g.index x) j
  zero : f 0 = g.index x
  chart : ∀ {n : ℕ} {τ : ℝ} (V : Config g.Y n), V ∈ chart τ →
    V ∘ f ∈ patchChart τ

variable {g : Grid} {x : g.X}

/-- An orientation and its inverse both give read maps. -/
@[expose] def orientRead (hR : 2 * j < g.coarse) (a : Orientation) : PatchRead g x j where
  f := patchEmbed (g.index x) ∘ orientSite (2 * j + 1) a
  injective := Function.Injective.comp
    (Function.LeftInverse.injective (g := fun y => patchProject (g.index x) y j)
      (fun p => patchProject_embed (g.index x) p hR))
    (orientSite (2 * j + 1) a).injective
  radial p := by
    rw [Function.comp_apply, patchEmbed_dist _ _ hR, ← orientSite_zero (2 * j + 1) a,
      orientSite_dist, orientSite_zero]
  in_ball p := patchEmbed_mem_ball _ _
  zero := by simp [patchEmbed, orientSite_zero, reduceSite, centeredSite, ZMod.valMinAbs_zero]
  chart V hV := by
    change (V ∘ patchEmbed (g.index x)) ∘ orientSite (2 * j + 1) a ∈ patchChart _
    exact orientPatch_chart a _ (patchRead_chart (g.index x) V hV)

@[expose] def orientReadInv (hR : 2 * j < g.coarse) (a : Orientation) :
    PatchRead g x j where
  f := patchEmbed (g.index x) ∘ (orientSite (2 * j + 1) a).symm
  injective := Function.Injective.comp
    (Function.LeftInverse.injective (g := fun y => patchProject (g.index x) y j)
      (fun p => patchProject_embed (g.index x) p hR))
    (orientSite (2 * j + 1) a).symm.injective
  radial p := by
    rw [Function.comp_apply, patchEmbed_dist _ _ hR,
      ← orientSite_dist (2 * j + 1) a, orientSite_zero, Equiv.apply_symm_apply]
  in_ball p := patchEmbed_mem_ball _ _
  zero := by
    have he : (orientSite (2 * j + 1) a).symm 0 = 0 :=
      (orientSite (2 * j + 1) a).injective (by rw [Equiv.apply_symm_apply, orientSite_zero])
    simp [patchEmbed, he, reduceSite, centeredSite, ZMod.valMinAbs_zero]
  chart V hV := by
    have h := patchRead_chart (j := j) (g.index x) V hV
    intro p p' hp
    apply h
    rw [← orientPatch_stepNorm j a, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hp

end SigmaModel.CompactLocalCentres

