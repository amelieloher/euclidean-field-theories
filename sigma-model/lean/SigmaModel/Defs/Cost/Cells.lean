module

public import SigmaModel.Defs.Cluster.Grid

/-! u.s1213.count (L4867–L4876, L4911, L6034). Cells in a square chart. -/

@[expose] public section

namespace SigmaModel

/-- The side-`s` cell in a square torus grid. Kept for the aligned-grid callers in
Cost and Mob. It agrees with `costCell` for `s > 0` and `s ∣ R`. -/
def costCellOf {R : ℕ} (o : Site R R) (s : ℕ) (x : Site R R) : Finset (Site R R) :=
  square (screenVertex o s (screenOwner (R / s) (R / s) o s x)) s

/-- The side-`s` cell of `x` in the chart of a square with corner `a`. For `x` in `square a S`,
`s ∣ S`, and periods zero or at least `S`, the cells partition the square. -/
def costCell {t w : ℕ} (a : Site t w) (s : ℕ) (x : Site t w) : Finset (Site t w) :=
  let i := (x.1 - a.1).val / s * s
  let j := (x.2 - a.2).val / s * s
  square (a + ((i : ZMod t), (j : ZMod w))) s

/-- Two cells of side `s` are ten widths apart in periodic maximum distance. -/
def costApart {t w : ℕ} (a : Site t w) (s : ℕ) (x y : Site t w) : Prop :=
  ∀ u ∈ costCell a s x, ∀ v ∈ costCell a s y, 10 * s ≤ siteMaxDist u v

/-- The coarsest separating level, `none` if the sites are closer than ten. -/
noncomputable def costLevel {t w : ℕ} (a : Site t w) (L k : ℕ) (x y : Site t w) : Option ℕ :=
  open Classical in
  ((List.range (k + 1)).reverse.find? fun i => decide (costApart a (L ^ i) x y))

end SigmaModel
