module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Lift.OneRange.Geometry
public import SigmaModel.Proofs.Lift.ResampleInitial.Geometry

/-! Descendant distances in microscopic units for the primitive range (L4587, L4699). -/

public section

namespace SigmaModel.PinInputs

open Tools LiftInitial LiftBandFine LiftChordProof
open scoped Matrix

variable {φ : ℝ → ℝ} {L J : ℕ} {X : TorusChain}
local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)

theorem ancestor_block (hL : 0 < L) (i : ℕ) (x : X.Grp 0) :
    ancestor0 X g i x = (X.per 0).blockOf (ordinaryGrid φ (L ^ i)) (X.per i) x := by
  rw [LiftInitial.ancestor0_eq, TorusChain.liftAncestor, ancestor_pow φ hL]
  have he {a b : ℕ} (h : a = b) (z : Lattice) :
      cast (congrArg X.Grp h) ((X.per a).proj z) = (X.per b).proj z := by
    subst b
    rfl
  rw [he (Nat.zero_add i)]
  rfl

theorem ancestor_surjective (hL : 0 < L) (hc : X.IsCompatible g J)
    (i : ℕ) (hi : i ≤ J) : Function.Surjective (ancestor0 X g i) := by
  intro y
  let gi := ordinaryGrid φ (L^i)
  let z := gi.mat *ᵥ (X.per i).lift y
  have hg := ordinaryGrid_isLawful φ (pow_pos hL i)
  have hci : (X.per 0).IsCoarse gi (X.per i) := by
    exact (congrArg (fun j => (X.per 0).IsCoarse gi (X.per j)) (Nat.zero_add i)) ▸
      coarse_pow φ L X hc 0 i (by simpa using hi)
  refine ⟨(X.per 0).proj z, ?_⟩
  rw [ancestor_block (φ := φ) hL]
  rw [DriftHighPrediction.blockOf_project hg hci]
  have hz : gi.index z = (X.per i).lift y := by
    dsimp [z]
    simpa only [zero_add, hg.origin] using hg.index_add 0 ((X.per i).lift y)
  rw [hz, (X.per i).proj_lift]

/-- The distance between microscopic sites is controlled by the distance between their
level-i ancestors, with a cell diameter allowance. -/
theorem descendant_dist (hL : 0 < L) (hc : X.IsCompatible g J) (i : ℕ) (hi : i ≤ J)
    (x y : X.Grp 0) :
    (X.per 0).dist x y ≤ (L : ℝ)^i *
      ((X.per i).dist (ancestor0 X g i x) (ancestor0 X g i y) + 2) := by
  let gi := ordinaryGrid φ (L^i)
  let T := X.per 0
  let T' := X.per i
  have hg := ordinaryGrid_isLawful φ (pow_pos hL i)
  have hci : (X.per 0).IsCoarse gi (X.per i) := by
    exact (congrArg (fun j => (X.per 0).IsCoarse gi (X.per j)) (Nat.zero_add i)) ▸
      coarse_pow φ L X hc 0 i (by simpa using hi)
  let a := T'.lift (ancestor0 X g i x)
  let b := T'.lift (ancestor0 X g i y)
  have hx : T.placeDist (T.sitePlace x) (gi.blockPlace a) ≤ gi.side := by
    dsimp only [a]
    rw [ancestor_block (φ := φ) hL]
    exact place_near_parent hg T T' hci x
  have hy : T.placeDist (gi.blockPlace b) (T.sitePlace y) ≤ gi.side := by
    rw [placeDist_symm]
    dsimp only [b]
    rw [ancestor_block (φ := φ) hL]
    exact place_near_parent hg T T' hci y
  have hab : T.placeDist (gi.blockPlace a) (gi.blockPlace b) =
      gi.side * T'.dist (ancestor0 X g i x) (ancestor0 X g i y) :=
    block_place_dist hg T T' hci _ _
  have h1 := placeDist_triangle T (T.sitePlace x) (gi.blockPlace a) (T.sitePlace y)
  have h2 := placeDist_triangle T (gi.blockPlace a) (gi.blockPlace b) (T.sitePlace y)
  rw [site_place_dist] at h1
  have hside : (gi.side : ℝ) = (L : ℝ)^i := by
    simp [gi, ordinaryGrid]
  rw [hside] at hx hy hab
  dsimp only [T,T'] at *
  rw [mul_add]
  linarith

theorem descendant_parent_dist (hL : 0 < L) (hc : X.IsCompatible g J) {i : ℕ}
    (hi : i < J) (x : X.Grp 0) (Y : X.Grp (i+1)) :
    ∃ y : X.Grp 0, ancestor0 X g (i+1) y = Y ∧
      (X.per 0).dist x y ≤ (L : ℝ)^i *
        (X.liftParentDist (g i) i (ancestor0 X g i x) Y + L + 2) := by
  obtain ⟨y,hy⟩ := ancestor_surjective hL hc (i+1) (by omega) Y
  have hg := ordinaryGrid_isLawful φ hL
  have hp := LiftOneRange.block_site_dist_le X (g i) i hg (hc i hi)
    (ancestor0 X g i x) (ancestor0 X g i y)
  rw [← ancestor0_succ X g i hg (hc i hi), hy] at hp
  have hd := descendant_dist hL hc i hi.le x y
  refine ⟨y,hy, hd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by
    have hside : (ordinaryGrid φ L).side = L := rfl
    dsimp only at hp
    rw [hside] at hp
    linarith) (by positivity)

theorem mem_descendants_iff (i : ℕ) (S : Set (X.Grp i)) (x : X.Grp 0) :
    x ∈ X.pinDescendants g i S ↔ ancestor0 X g i x ∈ S := by
  change cast (congrArg X.Grp (Nat.zero_add i)) (X.liftAncestor g 0 i x) ∈ S ↔ _
  rw [ancestor0_eq]

/-- Distances of ancestors in microscopic units, with one cell allowance at each end. -/
theorem ancestor_dist (hL : 0 < L) (hc : X.IsCompatible g J) (i : ℕ) (hi : i ≤ J)
    (x y : X.Grp 0) :
    (L : ℝ)^i * (X.per i).dist (ancestor0 X g i x) (ancestor0 X g i y) ≤
      (X.per 0).dist x y + 2 * (L : ℝ)^i := by
  let gi := ordinaryGrid φ (L^i)
  let T := X.per 0
  let T' := X.per i
  have hg := ordinaryGrid_isLawful φ (pow_pos hL i)
  have hci : (X.per 0).IsCoarse gi (X.per i) := by
    exact (congrArg (fun j => (X.per 0).IsCoarse gi (X.per j)) (Nat.zero_add i)) ▸
      coarse_pow φ L X hc 0 i (by simpa using hi)
  let a := T'.lift (ancestor0 X g i x)
  let b := T'.lift (ancestor0 X g i y)
  have hx : T.placeDist (gi.blockPlace a) (T.sitePlace x) ≤ gi.side := by
    rw [placeDist_symm]
    dsimp only [a]
    rw [ancestor_block (φ := φ) hL]
    exact place_near_parent hg T T' hci x
  have hy : T.placeDist (T.sitePlace y) (gi.blockPlace b) ≤ gi.side := by
    dsimp only [b]
    rw [ancestor_block (φ := φ) hL]
    exact place_near_parent hg T T' hci y
  have hab : T.placeDist (gi.blockPlace a) (gi.blockPlace b) =
      gi.side * T'.dist (ancestor0 X g i x) (ancestor0 X g i y) :=
    block_place_dist hg T T' hci _ _
  have h1 := placeDist_triangle T (gi.blockPlace a) (T.sitePlace x) (gi.blockPlace b)
  have h2 := placeDist_triangle T (T.sitePlace x) (T.sitePlace y) (gi.blockPlace b)
  rw [site_place_dist] at h2
  rw [hab] at h1
  have hside : (gi.side : ℝ) = (L : ℝ)^i := by simp [gi, ordinaryGrid]
  rw [hside] at hx hy h1
  dsimp only [T,T'] at *
  linarith

end SigmaModel.PinInputs


