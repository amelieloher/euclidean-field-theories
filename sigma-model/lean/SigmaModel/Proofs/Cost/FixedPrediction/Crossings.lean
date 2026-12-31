module

public import SigmaModel.Proofs.Cost.Budget.FixedCrossings
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-! Descendant-square boundary counts for both endpoints in L4972–L4976. -/

public section

open scoped Matrix
open Classical

namespace SigmaModel.CostFixedPrediction

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- At any starting level the fibres of the ancestor are aligned descendant squares. -/
theorem ancestor_fibre_square (hL : 0 < L) (hX : (X).IsCompatible g J)
    (i h : ℕ) (hi : i + h ≤ J) (a : (X).Grp (i + h)) :
    (Finset.univ.filter fun x => (X).liftAncestor g i h x = a) =
      square (((X).per i).proj
        ((ordinaryGrid φ (L ^ h)).mat *ᵥ ((X).per (i + h)).lift a)) (L ^ h) := by
  let M := ordinaryGrid φ (L ^ h)
  let z := ((X).per (i + h)).lift a
  let o := ((X).per i).proj (M.mat *ᵥ z)
  have hu : 0 < L ^ h := pow_pos hL h
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (X).liftAncestor g i h x = a ↔ x ∈ square o (L ^ h)
  constructor
  · intro hx
    obtain ⟨v, hv, ha⟩ := LiftBandFine.cell_lift hL hX i h hi
      (hx.trans (((X).per (i + h)).proj_lift a).symm)
    rw [LiftBandFine.ancestor_pow φ hL] at ha
    let d : Lattice := v - M.mat *ᵥ z
    have hd : d ∈ M.block := by
      change v - M.mat *ᵥ z ∈ M.block
      rw [show z = M.index v from ha.symm]
      exact ObsEnergy.offset_mem (ordinaryGrid_isLawful φ hu) v
    have hcoord := (ObsGrid.ordinary_mem_block φ hu d).mp hd
    refine CostTuples.mem_square_coords.mpr ⟨(d 0).toNat, by have := hcoord 0; omega,
      (d 1).toNat, by have := hcoord 1; omega, ?_⟩
    rw [← hv, show v = M.mat *ᵥ z + d by simp [d], map_add]
    change o + ((X).per i).proj d = CostTuples.squareCorner o (d 0).toNat (d 1).toNat
    have h0 := Int.toNat_of_nonneg (hcoord 0).1
    have h1 := Int.toNat_of_nonneg (hcoord 1).1
    simp only [CostTuples.squareCorner]
    congr 1
    apply Prod.ext
    · change ((d 0 : ℤ) : ZMod (t i)) = ((d 0).toNat : ZMod (t i))
      exact (congrArg (fun v : ℤ => (v : ZMod (t i))) h0.symm).trans (Int.cast_natCast _)
    · change ((d 1 : ℤ) : ZMod (t i)) = ((d 1).toNat : ZMod (t i))
      exact (congrArg (fun v : ℤ => (v : ZMod (t i))) h1.symm).trans (Int.cast_natCast _)
  · intro hx
    obtain ⟨r, hr, s, hs, rfl⟩ := CostTuples.mem_square_coords.mp hx
    let d : Lattice := ![(r : ℤ), (s : ℤ)]
    have hd : d ∈ M.block := (ObsGrid.ordinary_mem_block φ hu d).2 (by
      intro j
      fin_cases j
      · change (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) < (L ^ h : ℕ)
        exact ⟨by positivity, by exact_mod_cast hr⟩
      · change (0 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) < (L ^ h : ℕ)
        exact ⟨by positivity, by exact_mod_cast hs⟩)
    have he : CostTuples.squareCorner o r s =
        ((X).per i).proj (M.mat *ᵥ z + d) := by
      rw [map_add]
      change o + ((r : ZMod (t i)), (s : ZMod (t i))) = o + ((X).per i).proj d
      congr 1
      ext <;> simp [d, Periods.square]
    rw [he, LiftBandFine.ancestor_project hL hX i h hi,
      LiftBandFine.ancestor_pow φ hL]
    change ((X).per (i+h)).proj (M.index (M.mat *ᵥ z + d)) = a
    rw [show M.mat *ᵥ z + d = d + M.mat *ᵥ z by abel,
      (ordinaryGrid_isLawful φ hu).index_add,
      (ObsFold.mem_block (ordinaryGrid_isLawful φ hu) _).mp hd, zero_add]
    exact ((X).per (i + h)).proj_lift a

/-- A translation crossing a descendant square has at most a strip of sources
or destinations in any one ancestor fibre. -/
theorem ancestor_crossings (hL : 0 < L) (hX : (X).IsCompatible g J)
    (i h : ℕ) (hi : i + h ≤ J) (a : (X).Grp (i + h)) (u : (X).Grp i) :
    let E := fun x => (X).liftAncestor g i h x
    let d := ((X).per i).graphDist 0 u
    ((Finset.univ.filter fun y => E y = a ∧ E (y + u) ≠ a).card ≤ 4 * L ^ h * d) ∧
    ((Finset.univ.filter fun y => E y = a ∧ E (y - u) ≠ a).card ≤ 4 * L ^ h * d) := by
  intro E d
  let S := Finset.univ.filter fun y => E y = a
  have he : ∀ y, y ∈ S ↔ E y = a := by intro y; simp [S]
  have hplus : (Finset.univ.filter fun y => E y = a ∧ E (y + u) ≠ a) =
      S.filter (fun y => y + u ∉ S) := by ext y; simp [he]
  have hminus : (Finset.univ.filter fun y => E y = a ∧ E (y - u) ≠ a) =
      S.filter (fun y => y - u ∉ S) := by ext y; simp [he]
  rw [hplus, hminus]
  have hS := ancestor_fibre_square hL hX i h hi a
  change S = _ at hS
  rw [hS]
  obtain ⟨z, hz, hz'⟩ := ObsLoads.graphDist_witness ((X).per i) 0 u
  have hu₀ : (z 0).natAbs ≤ d := by
    change stepNorm z = d at hz'
    unfold stepNorm at hz'
    omega
  have hu₁ : (z 1).natAbs ≤ d := by
    change stepNorm z = d at hz'
    unfold stepNorm at hz'
    omega
  have hu : (((z 0 : ℤ) : ZMod (t i)), ((z 1 : ℤ) : ZMod (t i))) = u := by
    rw [sub_zero] at hz
    change (((z 0 : ℤ) : ZMod (t i)), ((z 1 : ℤ) : ZMod (t i))) = u at hz
    exact hz
  constructor
  · rw [← hu]
    exact CostBudget.square_crossings _ _ _ _ hu₀ hu₁
  · rw [← hu]
    simpa only [Int.natAbs_neg, Int.cast_neg, sub_eq_add_neg, Prod.neg_mk] using
      (CostBudget.square_crossings
        (((X).per i).proj ((ordinaryGrid φ (L^h)).mat *ᵥ ((X).per (i+h)).lift a))
        (-z 0) (-z 1) d (by simpa using hu₀) (by simpa using hu₁))

end SigmaModel.CostFixedPrediction
