module

public import SigmaModel.Defs.Replace.Mesh

/-!
# b.cpt.dyadic-triangulation, u.cpt.fill (P2:L1381–1398)
An integer dyadic square mesh avoids arbitrary strip triangulations.
The last resampling handles every integer radius and wrapped centre.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

/-- Geometry alone. Recursively bisect boundary-touching cells down to side
one, retaining all other children; using all mesh corners subdivides each
side at most once. P2:L1385–1387. -/
def CompactReplaceMeshGeometry.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ G : Mesh (2^k), G.ValidGeometry C

/-- Nearest-boundary projection and simple boundary paths have bounded
size and bounded overlap at each scale. P2:L1387–1393. -/
def CompactReplaceMeshProjection.Stmt : Prop :=
  ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ G : Mesh (2^k), G.ValidGeometry C →
      ∃ (proj : Site 0 0 → Site 0 0) (arcs : MeshCell → Finset (Bond 0)),
        ({G with projection := proj, arcs := arcs} : Mesh (2^k)).Valid C'

/-- Sample a single shortest spherical arc on a segment, including antipodal
ends. The same samples serve both incident cells. P2:L1387. -/
def CompactReplaceArc.Stmt : Prop :=
  ∀ s : MeshSegment, 0 < s.len → ∀ a b : Sph 3,
    ∃ q : Config (Site 0 0) 3, q s.start = a ∧ q s.tip = b ∧
      ∀ e ∈ s.bonds, chord q e ≤
        min Real.pi (Real.pi/2 * ‖(a : Amb 3) - b‖) / s.len

/-- Quantitative square cone filling. For A small the entire boundary is
in a cap, otherwise use the sphere-packing proof of L2844–2852 of Paper 1.
Only the sphere dimension and the fixed upper bound on A enter C. -/
def CompactReplaceCellFill.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c : MeshCell, 1 ≤ c.side →
    ∀ q : Config (Site 0 0) 3, ∀ A : ℝ, 0 ≤ A → A ≤ 100 →
    (∀ e ∈ insideBonds c.boundary, chord q e ≤ A/c.side) →
    ∃ v : Config (Site 0 0) 3, (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
      ∀ e ∈ c.bonds, chord v e ≤ C*A/c.side

/-- P2:L1393–1398 on a square of dyadic integer side. The sum over cells may
charge the common bonds twice. The single filling has both power bounds. -/
def CompactReplaceDyadicFill.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ a : Site 0 0,
    let c : MeshCell := ⟨a,2^k⟩
    ∀ q : Config (Site 0 0) 3, ∃ v : Config (Site 0 0) 3,
      (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ e ∈ insideBonds c.boundary, chord q e ≤ B) →
        ∀ e ∈ c.bonds, chord v e ≤ C*B) ∧
      ∀ j : ℝ, j = 2 ∨ j = p →
        let S := ∑ e ∈ insideBonds c.boundary, chord q e ^ j
        ∑ e ∈ c.bonds, chord v e ^ j ≤
          C * min ((c.side : ℝ)*S) ((c.side : ℝ)^(1/j)*S^(1-1/j))

/-- P2:L1381–1384, used again at L1653–1655 and L1669.
All bonds meeting the changed interior lie in the filled square.
The maximum bound and the two energy estimates hold for one endpoint. -/
def CompactReplaceFillAt (C : ℝ) : Prop :=
  ∀ R : ℕ, ∀ [NeZero R], ∀ m : ℕ, 2 ≤ m → 4*m+3 ≤ R →
    ∀ x : Site R R, ∀ q : Config (Site R R) 3, ∃ v : Config (Site R R) 3,
      (∀ y ∉ ball x (m-1), v y = q y) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ e ∈ boundaryBonds x m, chord q e ≤ B) →
        ∀ e ∈ insideBonds (ball x m), chord v e ≤ C*B) ∧
      ∀ j : ℝ, j = 2 ∨ j = p →
        let S := boundaryPower q x m j
        ∑ e ∈ insideBonds (ball x m), chord v e ^ j ≤
          C * min (m*S) ((m : ℝ)^(1/j)*S^(1-1/j))

def CompactReplaceFill.Stmt : Prop := ∃ C : ℝ, 0 < C ∧ CompactReplaceFillAt C

end
end SigmaModel
