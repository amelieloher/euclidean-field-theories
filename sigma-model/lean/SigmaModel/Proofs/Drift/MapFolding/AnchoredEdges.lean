module

public import SigmaModel.Proofs.Drift.MapFolding.BlockDisplacements
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Edge folds for anchored action slots at L2435

The fine offsets of a Wick term are resolved into their coarse displacement
and their coordinate inside the block. Covariance and prediction lifts then
use the same coarse lattice as the direct coarse slots.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {g : StepGrid} {P : Periods X} {Q : Periods Y}

@[expose] def slotBlockOffset (hg : g.IsLawful) (x : Lattice) : g.block :=
  ⟨x - g.mat *ᵥ g.index x, ObsEnergy.offset_mem hg x⟩

theorem anchored_site_eq_blockSite (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (a : Y) (x : Lattice) :
    P.proj (g.mat *ᵥ Q.lift a + x) =
      ObsEnergy.blockSiteEquiv hg hPQ (a + Q.proj (g.index x), slotBlockOffset hg x) := by
  have h := project_block_site hg hPQ (Q.lift a + g.index x) (slotBlockOffset hg x)
  have hb : Q.proj (Q.lift a + g.index x) = a + Q.proj (g.index x) := by
    rw [map_add, Q.proj_lift]
  rw [hb] at h
  rw [← h, Matrix.mulVec_add]
  congr 1
  change g.mat *ᵥ Q.lift a + x =
    g.mat *ᵥ Q.lift a + g.mat *ᵥ g.index x + (x - g.mat *ᵥ g.index x)
  abel

theorem anchored_covariance_fold (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (C : Lattice → Lattice → ℝ)
    (hC : ∀ a x z, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) = C x z)
    (a b : Y) (x y : Lattice) :
    foldKernel P.lift P.proj C (P.proj (g.mat *ᵥ Q.lift a + x))
        (P.proj (g.mat *ᵥ Q.lift b + y)) =
      ∑' z : {z : Lattice // Q.proj z = (b + Q.proj (g.index y)) - (a + Q.proj (g.index x))},
        C (slotBlockOffset hg x) (g.mat *ᵥ z.val + slotBlockOffset hg y) := by
  rw [anchored_site_eq_blockSite hg hPQ a x, anchored_site_eq_blockSite hg hPQ b y]
  exact fold_kernel_at_blocks hg hPQ C hC _ _ _ _

theorem anchored_prediction_fold (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ a x z, K (g.mat *ᵥ a + x) (a + z) = K x z)
    (a b : Y) (x : Lattice) :
    foldKernel P.lift Q.proj K (P.proj (g.mat *ᵥ Q.lift a + x)) b =
      ∑' z : {z : Lattice // Q.proj z = b - (a + Q.proj (g.index x))},
        K (slotBlockOffset hg x) z := by
  rw [anchored_site_eq_blockSite hg hPQ a x]
  exact fold_prediction_at_block hg hPQ K hK _ _ _

end SigmaModel.DriftMapFold
