module

public import SigmaModel.Proofs.Compact.MinimumMatch.FinePatch
public import SigmaModel.Proofs.Compact.MinimumMatch.ZeroMatch
public import SigmaModel.Proofs.Compact.GridFacts.LiftMatch

/-!
# The lifted correspondence and its signed coordinate formula, P2:L975–978.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- The entire fine correspondence has one signed translation in each axis. -/
theorem finePatchEquiv_coordinate {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (x : FinePatch g o r) (j : Fin 2) :
    let y := (finePatchEquiv hg hg' hr m hl hf hsame x).val
    let a := (axisVal x.val j : ℤ)
    let a' := (axisVal y j : ℤ)
    (m.sameGrid = true →
      (m.sign j = 1 → a' = a + g.L * m.shift j) ∧
      (m.sign j = -1 → a' = g.L * (m.shift j + 1) + 2 * g.remainder - 1 - a)) ∧
    (m.sameGrid = false →
      (a' : ZMod g'.fine) = ((a + g.L * m.shift j - g.remainder : ℤ) : ZMod g'.fine)) := by
  let y := (finePatchEquiv hg hg' hr m hl hf hsame x).val
  let Y := inclNeighbourhood (by omega : r ≤ s) ⟨g.index x.val, x.property⟩
  have hY : siteDist o Y ≤ r := by
    change siteDist o (g.index x.val) ≤ r
    rw [Bg.PathGeometry.dist_comm]
    exact (mem_single_neighbourhood _ _ _).1 x.property
  have hy : g'.index y = (m.equiv Y).val := finePatchEquiv_index hg hg' hr m hl hf hsame x
  let mz₀ := restrictZeroMatch hg hg' hr hl m Y hY
  have hcoord (j : Fin 2) :
      if m.sameGrid then (axisVal (g'.index y) j : ℤ) =
        m.sign j * axisVal (g.index x.val) j + m.shift j
      else ((axisVal (g'.index y) j : ℤ) : ZMod g'.coarse) =
        ((m.sign j * axisVal (g.index x.val) j + m.shift j : ℤ) : ZMod g'.coarse) := by
    rw [hy]
    have h := m.coordinate Y j
    fin_cases j <;> simpa [axisVal, Y, inclNeighbourhood] using h
  have hmargin (j : Fin 2) (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
      1 ≤ axisVal (g.index x.val) j ∧ axisVal (g.index x.val) j + 2 ≤ g.coarse := by
    have he := mz₀.margin (g.index x.val) (Finset.mem_singleton_self _) j h
    fin_cases j <;> simpa [axisVal] using he
  have hmargin' (j : Fin 2) (hsg : m.sameGrid = true) (h : m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
      1 ≤ axisVal (g'.index y) j ∧ axisVal (g'.index y) j + 2 ≤ g'.coarse := by
    rw [hy]
    have he := mz₀.target_margin (m.equiv Y).val (Finset.mem_singleton_self _) j hsg h
    fin_cases j <;> simpa [axisVal] using he
  let mz := zeroMatch (g.index x.val) (g'.index y) m.sign m.shift m.sameGrid
    m.sign_ok m.same_side m.cross hcoord hmargin hmargin'
  have hw (j : Fin 2) : g.width (axisVal (g.index x.val) j) =
      g'.width (axisVal (g'.index y) j) := by
    rw [hy]
    exact matched_width hg hg' hr m hl hf hsame Y hY j
  have hfar (j : Fin 2) (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
      g.remainder ≤ axisVal (g.index x.val) j ∧
        g'.remainder ≤ axisVal (g'.index y) j := by
    rw [hy]
    exact matched_regular_axis hg hg' hr m hl hsame Y hY j h
  obtain ⟨hoff₀, hoff₁⟩ := finePatchEquiv_offset hg hg' hr m hl hf hsame x
  have hxoff := offset_bound g hg x.val
  have hms : g.MatchedSites g' x.val y 0 mz := by
    refine ⟨hl, fun i => ?_⟩
    fin_cases i
    · change g.width (axisVal (g.index x.val) 0) = g'.width (axisVal (g'.index y) 0) ∧
        (if m.sign 0 = 1 then (offset g x.val).1 = (offset g' y).1 else
          (offset g x.val).1 + (offset g' y).1 + 1 = g.width (g.index x.val).1.val) ∧
        (m.sameGrid = false ∨ m.shift 0 ≠ 0 ∨ m.sign 0 ≠ 1 →
          g.remainder ≤ axisVal (g.index x.val) 0 ∧ g'.remainder ≤ axisVal (g'.index y) 0)
      refine ⟨hw 0, ?_, fun h => hfar 0 (by tauto)⟩
      split_ifs with h
      · simpa [h] using hoff₀.symm
      · have he : (offset g' y).1 = g.width (g.index x.val).1.val - ((offset g x.val).1 + 1) :=
          by simpa [h] using hoff₀
        omega
    · change g.width (axisVal (g.index x.val) 1) = g'.width (axisVal (g'.index y) 1) ∧
        (if m.sign 1 = 1 then (offset g x.val).2 = (offset g' y).2 else
          (offset g x.val).2 + (offset g' y).2 + 1 = g.width (g.index x.val).2.val) ∧
        (m.sameGrid = false ∨ m.shift 1 ≠ 0 ∨ m.sign 1 ≠ 1 →
          g.remainder ≤ axisVal (g.index x.val) 1 ∧ g'.remainder ≤ axisVal (g'.index y) 1)
      refine ⟨hw 1, ?_, fun h => hfar 1 (by tauto)⟩
      split_ifs with h
      · simpa [h] using hoff₁.symm
      · have he : (offset g' y).2 = g.width (g.index x.val).2.val - ((offset g x.val).2 + 1) :=
          by simpa [h] using hoff₁
        omega
  have h := CompactGridLiftMatch.proof g g' hg hg' x.val y 0 mz hms j
  constructor
  · intro hs
    have he := h.1 hs (hf hs)
    fin_cases j <;> simpa [axisVal, mz, zeroMatch, y] using he
  · intro hs
    have he := h.2 hs (hsame hs)
    fin_cases j <;> simpa [axisVal, mz, zeroMatch, y] using he

end SigmaModel.CompactMinimumComparison
