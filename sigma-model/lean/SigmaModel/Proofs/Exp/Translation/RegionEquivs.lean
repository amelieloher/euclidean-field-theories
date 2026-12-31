module

public import SigmaModel.Proofs.Exp.Translation.RegionGeometry

/-! Equivalences of the finite index sets of WeightTranslation (L1235–L1241, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

variable (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s

@[expose] noncomputable def blockRegionEquiv :
    s.B ≃ (s').B :=
  regionEquiv (Equiv.addRight a) _ _ (fun x => (mem_image_equiv _ _ x).symm)

@[expose] noncomputable def fineRegionEquiv :
    (X).edges s.B ≃ (X).edges (s').B :=
  regionEquiv (edgeEquiv (D.g.mat *ᵥ a)) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl, edges_shift]
    exact (mem_edgeShift_image (D.g.mat *ᵥ a) ((X).edges s.B) x).symm)

@[expose] noncomputable def coarseRegionEquiv :
    Periods.plane.bondsIn s.B ≃ Periods.plane.bondsIn (s').B :=
  regionEquiv (edgeEquiv a) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl, bondsIn_shift]
    exact (mem_edgeShift_image a (Periods.plane.bondsIn s.B) x).symm)

@[expose] noncomputable def plaquetteRegionEquiv :
    Periods.plane.plaquettesIn s.B ≃ Periods.plane.plaquettesIn (s').B :=
  regionEquiv (Equiv.addRight a) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl, plaquettes_shift]
    exact (mem_siteShift_image a (Periods.plane.plaquettesIn s.B) x).symm)

@[expose] noncomputable def freeRegionEquiv :
    (X).free s.B s.m ≃ (X).free (s').B (s').m :=
  regionEquiv (Equiv.addRight (D.g.mat *ᵥ a)) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl,
      show (s').m = s.m.image (markEquiv D.g a) from rfl, free_shift]
    exact (mem_siteShift_image (D.g.mat *ᵥ a) ((X).free s.B s.m) x).symm)

@[expose] noncomputable def fixedRegionEquiv :
    (X).fixed s.B s.m ≃ (X).fixed (s').B (s').m :=
  regionEquiv (Equiv.addRight (D.g.mat *ᵥ a)) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl,
      show (s').m = s.m.image (markEquiv D.g a) from rfl, fixed_shift]
    exact (mem_siteShift_image (D.g.mat *ᵥ a) ((X).fixed s.B s.m) x).symm)

@[expose] noncomputable def rowsRegionEquiv :
    (X).rows s.B s.m ≃ (X).rows (s').B (s').m :=
  regionEquiv (affineEquiv D.g a) _ _ (fun x => by
    simpa only [shiftState, rows_shift] using
      (mem_image_equiv (affineEquiv D.g a) _ x).symm)

@[expose] noncomputable def drawnRegionEquiv :
    (X).drawn s.B s.m ≃ (X).drawn (s').B (s').m :=
  regionEquiv (Equiv.addRight a) _ _ (fun x => by
    rw [show (s').B = s.B.image (siteShift a) from rfl,
      show (s').m = s.m.image (markEquiv D.g a) from rfl, drawn_shift]
    exact (mem_siteShift_image a ((X).drawn s.B s.m) x).symm)

@[simp] theorem blockRegionEquiv_val (y : s.B) :
    ((blockRegionEquiv (D := D) a s y : (s').B) : Lattice) = y.val + a := rfl

@[simp] theorem fineRegionEquiv_val (e : (X).edges s.B) :
    (fineRegionEquiv a s e).val = edgeShift (D.g.mat *ᵥ a) e.val := rfl

@[simp] theorem coarseRegionEquiv_val (e : Periods.plane.bondsIn s.B) :
    (coarseRegionEquiv (D := D) a s e).val = edgeShift a e.val := rfl

@[simp] theorem plaquetteRegionEquiv_val (y : Periods.plane.plaquettesIn s.B) :
    (plaquetteRegionEquiv (D := D) a s y).val = y.val + a := rfl

@[simp] theorem freeRegionEquiv_val (x : (X).free s.B s.m) :
    (freeRegionEquiv a s x).val = x.val + D.g.mat *ᵥ a := rfl

@[simp] theorem fixedRegionEquiv_val (x : (X).fixed s.B s.m) :
    (fixedRegionEquiv a s x).val = x.val + D.g.mat *ᵥ a := rfl

@[simp] theorem rowsRegionEquiv_val (r : (X).rows s.B s.m) :
    (rowsRegionEquiv a s r).val = affineEquiv D.g a r.val := rfl

@[simp] theorem drawnRegionEquiv_val (y : (X).drawn s.B s.m) :
    (drawnRegionEquiv a s y).val = y.val + a := rfl

end SigmaModel.ExpTranslation


