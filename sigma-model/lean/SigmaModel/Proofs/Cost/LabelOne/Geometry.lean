module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Ordinary-grid descendants for the one-label resampling sum (L4876–L4913). -/

public section

namespace SigmaModel.CostLabelOne

open CostTuples
open scoped Matrix

variable {φ : ℝ → ℝ} {L : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)] {J : ℕ}

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)

/-- A resampling cell is the ordinary square with the projected block corner. -/
theorem resampling_square (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    (l : ℕ) (hl : l ≤ J) (y : Site (t (0 + l)) (t (0 + l))) :
    (rectChain t t).liftResamplingSites g l {y} =
      square (((rectChain t t).per 0).proj ((ordinaryGrid φ (L ^ l)).mat *ᵥ
        ((rectChain t t).per (0 + l)).lift y)) (L ^ l) := by
  classical
  let G := ordinaryGrid φ (L ^ l)
  let a := ((rectChain t t).per (0 + l)).lift y
  have hG := ordinaryGrid_isLawful φ (pow_pos hL l)
  have h0 : 0 + l ≤ J := by simpa using hl
  ext x
  simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, mem_square_coords]
  constructor
  · intro hx
    have hx' : (rectChain t t).liftAncestor g 0 l x = ((rectChain t t).per (0 + l)).proj a :=
      hx.trans (((rectChain t t).per (0 + l)).proj_lift y).symm
    obtain ⟨z, hz, hi⟩ := LiftBandFine.cell_lift hL hX 0 l h0 hx'
    rw [LiftBandFine.ancestor_pow φ hL] at hi
    have hd := ObsEnergy.offset_mem hG z
    rw [show G.index z = a from hi] at hd
    let d := z - G.mat *ᵥ a
    have hds := (ObsGrid.ordinary_mem_block φ (pow_pos hL l) d).mp hd
    have hda := hds 0
    have hdb := hds 1
    refine ⟨(d 0).toNat, by omega, (d 1).toNat, by omega, ?_⟩
    rw [← hz, show z = G.mat *ᵥ a + d by simp [d]]
    rw [map_add]
    apply Prod.ext
    · change _ + (d 0 : ZMod (t 0)) = _ + ((d 0).toNat : ZMod (t 0))
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hds 0).1]
    · change _ + (d 1 : ZMod (t 0)) = _ + ((d 1).toNat : ZMod (t 0))
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hds 1).1]
  · rintro ⟨i, hi, j, hj, rfl⟩
    let d : Lattice := ![(i : ℤ), (j : ℤ)]
    have hd : d ∈ G.block := (ObsGrid.ordinary_mem_block φ (pow_pos hL l) d).mpr
      (fun p => by
        fin_cases p
        · simp [d]; exact_mod_cast hi
        · simp [d]; exact_mod_cast hj)
    have he : ((rectChain t t).per 0).proj (G.mat *ᵥ a + d) =
        squareCorner (((rectChain t t).per 0).proj (G.mat *ᵥ a)) i j := by
      rw [map_add]
      congr 1
      ext <;> simp [d, Periods.square]
    rw [← he, LiftBandFine.ancestor_project hL hX 0 l h0,
      LiftBandFine.ancestor_pow φ hL]
    change ((rectChain t t).per (0 + l)).proj (G.index (G.mat *ᵥ a + d)) = y
    rw [add_comm (G.mat *ᵥ a) d, hG.index_add, (ObsFold.mem_block hG _).mp hd, zero_add a]
    exact ((rectChain t t).per (0 + l)).proj_lift y

/-- The ancestor at a later level is the ancestor of the intermediate cell. -/
theorem ancestor_nested (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ J) (x : Site (t 0) (t 0)) :
    (rectChain t t).liftAncestor g 0 k x =
      cast (congrArg (rectChain t t).Grp (by omega : 0 + l + (k - l) = 0 + k))
        ((rectChain t t).liftAncestor g (0 + l) (k - l)
          ((rectChain t t).liftAncestor g 0 l x)) := by
  have h0 : 0 + l + (k - l) ≤ J := by omega
  let z := ((rectChain t t).per 0).lift x
  have hx : ((rectChain t t).per 0).proj z = x := ((rectChain t t).per 0).proj_lift x
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  rw [LiftBandFine.ancestor_project hL hX 0 k (by omega),
    LiftBandFine.ancestor_project hL hX 0 l (by omega),
    LiftBandFine.ancestor_project hL hX (0 + l) (k - l) h0]
  have hk' : l + (k - l) = k := Nat.add_sub_of_le hlk
  simp only [← LiftBandFine.ancestor_add g 0 l (k - l), hk']
  have hcast (a b : ℕ) (h : a = b) (z : Lattice) :
      cast (congrArg (rectChain t t).Grp h) (((rectChain t t).per a).proj z) =
        ((rectChain t t).per b).proj z := by subst b; rfl
  rw [hcast _ _ (by omega)]

end SigmaModel.CostLabelOne
