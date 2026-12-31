module

public import SigmaModel.Defs.Tilt.Tower

/-!
# x.tilt.windows, u.tilt.depth (P2:L5759–5764, L2360)
Geometry of the windows of t.tilt.local, Step 7, on the reference grid, where the fine side is
`L` times the coarse side: diameters, multiplicities and offsets from `L^k x` are bounded
independently of the period.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt

namespace SigmaModel

/-- P2:L5759–5764. First the target window of the last cutoff, then the windows of the tower.
Here `k = J-i` is the depth and the projection is to the terminal grid. -/
def TiltWindowTower.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (u radT : ℕ) (rad : ℕ → ℕ),
    letI := s.levelNeZero hs true (Fin.last s.J)
    let R := s.sideAt true (Fin.last s.J : Fin (s.J+1))
    let proj := fun (i : Fin (s.J+1)) (A : Finset (s.LevelSite true i)) =>
      A.image (Cal.ancestor s true i (Fin.last s.J))
    let W0 := fun x : s.LevelSite true (Fin.last s.J) =>
      Compact.neighbourhood (R := R) {x} u
    (∀ x, (W0 x).Nonempty ∧ Hist.setDiameter (R := R) (proj _ (W0 x)) ≤ 2*u) ∧
    (∀ y, (Finset.univ.filter fun x : s.LevelSite true (Fin.last s.J) =>
      y ∈ proj _ (W0 x)).card ≤ (2*u+1)^2) ∧
    ∀ i : Fin (s.J+1),
      let k := s.J-i.val
      let ρ := towerRadius u radT rad k
      let W := fun x => windowTower hs u radT rad x i
      (∀ x, (W x).Nonempty ∧ Hist.setDiameter (R := R) (proj i (W x)) ≤ 2*ρ ∧
        ∀ z ∈ W x, ∃ a : Site 0 0,
          a.1.valMinAbs.natAbs ≤ s.L^k*(ρ+1) ∧ a.2.valMinAbs.natAbs ≤ s.L^k*(ρ+1) ∧
          z = placed s.L k x a) ∧
      ∀ y, (Finset.univ.filter fun x : s.LevelSite true (Fin.last s.J) =>
        y ∈ proj i (W x)).card ≤ (2*ρ+1)^2

end SigmaModel
