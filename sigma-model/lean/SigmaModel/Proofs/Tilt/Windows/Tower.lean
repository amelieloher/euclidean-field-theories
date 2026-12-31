module

public import SigmaModel.Statements.Tilt.Windows
public import SigmaModel.Proofs.Tilt.Windows.Balls
public import SigmaModel.Proofs.Tilt.Windows.Offsets
public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry

/-!
# `TiltWindowTower.proof` (P2:L5759–5764, L2360)

Every site of the window of `x` at the level `i` has its terminal ancestor within the tower
radius of `x`, by induction along the tower. This bounds the diameters and multiplicities of the
projections, and floor division on the torus gives the offsets from `L^k x`.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt
open SigmaModel.Bg.PathGeometry

namespace SigmaModel

namespace TiltWindowTower

variable {s : Schedule} (hs : s.Valid) (u radT : ℕ) (rad : ℕ → ℕ)

private theorem windowTower_last (x : s.LevelSite true (Fin.last s.J)) :
    letI := s.levelNeZero hs true (Fin.last s.J)
    windowTower hs u radT rad x (Fin.last s.J) =
      (Transition.terminal (s := s) false).inputWindow hs true
        (neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u) (2 * radT) :=
  Fin.reverseInduction_last (motive := fun i => Finset (s.LevelSite true i)) ..

private theorem windowTower_castSucc (x : s.LevelSite true (Fin.last s.J)) (i : Fin s.J) :
    windowTower hs u radT rad x i.castSucc =
      (Transition.forward i).inputWindow hs true (windowTower hs u radT rad x i.succ)
        (2 * rad (s.J - (i.val + 1))) :=
  Fin.reverseInduction_castSucc (motive := fun i => Finset (s.LevelSite true i)) ..

/-- Each window of the tower is nonempty and projects into the ball of the tower radius. -/
theorem windowTower_near (x : s.LevelSite true (Fin.last s.J)) (i : Fin (s.J+1)) :
    (windowTower hs u radT rad x i).Nonempty ∧
      ∀ z ∈ windowTower hs u radT rad x i,
        siteDist (Cal.ancestor s true i (Fin.last s.J) z) x ≤
          towerRadius u radT rad (s.J - i.val) := by
  let := s.levelNeZero hs true (Fin.last s.J)
  induction i using Fin.reverseInduction with
  | last =>
    rw [windowTower_last]
    have hx : x ∈ neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u :=
      mem_nbhd.mpr ⟨x, Finset.mem_singleton_self x, by
        rw [(dist_zero_iff x x).mpr rfl]; exact Nat.zero_le u⟩
    refine ⟨CalEntropyJoint.inputWindow_nonempty hs (Transition.terminal false) _ _ ⟨x, hx⟩,
      fun z hz => ?_⟩
    obtain ⟨v, hv, hd⟩ : ∃ v : s.LevelSite true (Fin.last s.J),
        v ∈ neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u ∧
        siteDist (Cal.ancestor s true (Fin.last s.J) (Fin.last s.J) z)
          (Cal.ancestor s true (Fin.last s.J) (Fin.last s.J) v) ≤ 2 * radT :=
      CalEntropyJoint.top_inputWindow hs (Transition.terminal false) _ _ z hz
    rw [CalEntropyJoint.ancestor_self hs, CalEntropyJoint.ancestor_self hs] at hd
    obtain ⟨y, hy, hvy⟩ := mem_nbhd.mp hv
    obtain rfl := Finset.mem_singleton.mp hy
    rw [CalEntropyJoint.ancestor_self hs]
    have h0 : towerRadius u radT rad (s.J - (Fin.last s.J).val) = u + 2 * radT := by
      simp [towerRadius]
    have h1 := dist_triangle z v y
    omega
  | cast i ih =>
    rw [windowTower_castSucc]
    refine ⟨CalEntropyJoint.inputWindow_nonempty hs (Transition.forward i) _ _ ih.1,
      fun z hz => ?_⟩
    obtain ⟨v, hv, hd⟩ :=
      CalEntropyJoint.top_inputWindow hs (Transition.forward i) _ _ z hz
    change siteDist (Cal.ancestor s true i.castSucc (Fin.last s.J) z)
      (Cal.ancestor s true i.succ (Fin.last s.J) v) ≤ 2 * rad (s.J - (i.val + 1)) at hd
    have hv' := ih.2 v hv
    rw [Fin.val_succ] at hv'
    have hk : s.J - i.castSucc.val = s.J - (i.val + 1) + 1 := by
      have := i.isLt
      rw [Fin.val_castSucc]
      omega
    have hrad : towerRadius u radT rad (s.J - i.castSucc.val) =
        towerRadius u radT rad (s.J - (i.val + 1)) + 2 * rad (s.J - (i.val + 1)) := by
      rw [hk]
      unfold towerRadius
      rw [Finset.sum_range_succ]
      omega
    have h1 := dist_triangle (Cal.ancestor s true i.castSucc (Fin.last s.J) z)
      (Cal.ancestor s true i.succ (Fin.last s.J) v) x
    omega

include hs in
/-- A site whose terminal ancestor is within `r` of `x` is an offset from `L^k x`. -/
theorem exists_placed (i : Fin (s.J+1)) (x : s.LevelSite true (Fin.last s.J))
    (z : s.LevelSite true i) (r : ℕ)
    (h : siteDist (Cal.ancestor s true i (Fin.last s.J) z) x ≤ r) :
    ∃ a : Site 0 0,
      a.1.valMinAbs.natAbs ≤ s.L^(s.J - i.val) * (r + 1) ∧
      a.2.valMinAbs.natAbs ≤ s.L^(s.J - i.val) * (r + 1) ∧
      z = placed s.L (s.J - i.val) x a := by
  let := s.levelNeZero hs true i
  let := s.levelNeZero hs true (Fin.last s.J)
  have hd : 0 < s.L^(s.J - i.val) := pow_pos ((Nat.zero_lt_succ 1).trans_le hs.2.1) _
  have hside : s.sideAt true i =
      s.L^(s.J - i.val) * s.sideAt true (Fin.last s.J : Fin (s.J+1)) :=
    CalEntropyJoint.sideAt_reference (Fin.le_last i)
  rw [TiltPathGain.ancestor_reference s i _ (Fin.le_last i)] at h
  unfold siteDist at h
  obtain ⟨a, ha, hza⟩ := exists_offset (r := r) hside hd z.1 x.1
    ((Nat.le_add_right _ _).trans h)
  obtain ⟨b, hb, hzb⟩ := exists_offset (r := r) hside hd z.2 x.2
    ((Nat.le_add_left _ _).trans h)
  exact ⟨(a, b), ha, hb, Prod.ext hza hzb⟩

end TiltWindowTower

theorem TiltWindowTower.proof : TiltWindowTower.Stmt := by
  intro s hs u radT rad
  let := s.levelNeZero hs true (Fin.last s.J)
  intro R proj W0
  have h0 : ∀ x, ∀ y ∈ proj _ (W0 x), siteDist y x ≤ u := by
    intro x y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rw [CalEntropyJoint.ancestor_self hs]
    obtain ⟨v, hv, hd⟩ := mem_nbhd.mp hz
    obtain rfl := Finset.mem_singleton.mp hv
    exact hd
  have b0 := TiltAnchorWindows.bounds_of_near (R := R) (r := u) (fun x => proj _ (W0 x)) h0
  refine ⟨fun x => ⟨⟨x, ?_⟩, b0.1 x⟩, b0.2, fun i => ?_⟩
  · exact mem_nbhd.mpr ⟨x, Finset.mem_singleton_self x, by
      rw [(dist_zero_iff x x).mpr rfl]; exact Nat.zero_le u⟩
  intro k ρ W
  have hnear := TiltWindowTower.windowTower_near hs u radT rad
  have hp : ∀ x, ∀ y ∈ proj i (W x), siteDist y x ≤ ρ := by
    intro x y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (hnear x i).2 z hz
  have b := TiltAnchorWindows.bounds_of_near (R := R) (r := ρ) (fun x => proj i (W x)) hp
  refine ⟨fun x => ⟨(hnear x i).1, b.1 x, fun z hz => ?_⟩, b.2⟩
  exact TiltWindowTower.exists_placed hs i x z ρ ((hnear x i).2 z hz)

end SigmaModel
