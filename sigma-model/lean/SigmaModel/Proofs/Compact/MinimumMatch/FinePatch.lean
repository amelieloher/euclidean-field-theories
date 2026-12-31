module

public import SigmaModel.Proofs.Compact.MinimumMatch.BlockMatch
public import SigmaModel.Proofs.Compact.MinimumMatch.Neighbourhood
public import SigmaModel.Proofs.Compact.GridFacts.LiftMatch

/-!
# The correspondence of fine sites on two matched coarse patches, P2:L973–978.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

abbrev FinePatch (g : Grid) (o : g.Y) (r : ℕ) :=
  {x : g.X // g.index x ∈ neighbourhood ({o} : Finset g.Y) r}

@[expose] noncomputable def finePatchSigma (g : Grid) (o : g.Y) (r : ℕ) :
    FinePatch g o r ≃ Σ Y : neighbourhood ({o} : Finset g.Y) r, g.block Y.val where
  toFun x := ⟨⟨g.index x.val, x.property⟩, ⟨x.val, by simp [Grid.block]⟩⟩
  invFun p := ⟨p.2.val, by
    have he : g.index p.2.val = p.1.val := (Finset.mem_filter.mp p.2.property).2
    rw [he]
    exact p.1.property⟩
  left_inv x := rfl
  right_inv p := by
    rcases p with ⟨Y, x⟩
    have he : g.index x.val = Y.val := (Finset.mem_filter.mp x.property).2
    have hY : (⟨g.index x.val, by simp [he]⟩ :
        neighbourhood ({o} : Finset g.Y) r) = Y := Subtype.ext he
    apply Sigma.ext hY
    apply (Subtype.heq_iff_coe_eq (fun a => by
      change a ∈ g.block (g.index x.val) ↔ a ∈ g.block Y.val
      rw [he])).mpr
    rfl

/-- Embed a smaller coarse neighbourhood in the one on which the match is given. -/
@[expose] def inclNeighbourhood {R : ℕ} [NeZero R] {o : Site R R} {r s : ℕ} (h : r ≤ s)
    (Y : neighbourhood ({o} : Finset (Site R R)) r) :
    neighbourhood ({o} : Finset (Site R R)) s :=
  ⟨Y.val, (mem_single_neighbourhood _ _ _).2
    (((mem_single_neighbourhood _ _ _).1 Y.property).trans h)⟩

/-- All fine blocks in the smaller patch have a matched block of equal dimensions. -/
@[expose] noncomputable def finePatchEquiv {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0) :
    FinePatch g o r ≃ FinePatch g' o' r := by
  let h : r ≤ s := by omega
  let m₀ := restrictMatch h m
  let f (Y : neighbourhood ({o} : Finset g.Y) r) :
      g.block Y.val ≃ g'.block (m₀ Y).val := by
    have hY : siteDist o (Y : g.Y) ≤ r := by
      rw [Bg.PathGeometry.dist_comm]
      exact (mem_single_neighbourhood _ _ _).1 Y.property
    apply blockMatchEquiv hg hg' Y.val (m₀ Y).val m.sign
    · exact matched_width hg hg' hr m hl hf hsame (inclNeighbourhood h Y) hY 0
    · exact matched_width hg hg' hr m hl hf hsame (inclNeighbourhood h Y) hY 1
  exact (finePatchSigma g o r).trans
    ((Equiv.sigmaCongr m₀ f).trans (finePatchSigma g' o' r).symm)

/-- The block of a mapped fine site is the corresponding coarse block. -/
theorem finePatchEquiv_index {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (x : FinePatch g o r) :
    g'.index (finePatchEquiv hg hg' hr m hl hf hsame x).val =
      (m.equiv (inclNeighbourhood (by omega : r ≤ s) ⟨g.index x.val, x.property⟩)).val := by
  let f := finePatchEquiv hg hg' hr m hl hf hsame
  let Y : neighbourhood ({o} : Finset g.Y) r := ⟨g.index x.val, x.property⟩
  let Y' := restrictMatch (by omega : r ≤ s) m Y
  change g'.index (f x).val = Y'.val
  have he : (f x).val ∈ g'.block Y'.val := by
    change (blockMatchEquiv hg hg' Y.val Y'.val m.sign _ _
      ⟨x.val, by simp [Grid.block, Y]⟩).val ∈ _
    exact Subtype.property _
  exact (Finset.mem_filter.mp he).2

theorem finePatchEquiv_offset {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (x : FinePatch g o r) :
    let y := (finePatchEquiv hg hg' hr m hl hf hsame x).val
    (offset g' y).1 = (if m.sign 0 = 1 then (offset g x.val).1
      else g.width (g.index x.val).1.val - ((offset g x.val).1 + 1)) ∧
    (offset g' y).2 = (if m.sign 1 = 1 then (offset g x.val).2
      else g.width (g.index x.val).2.val - ((offset g x.val).2 + 1)) := by
  let Y := g.index x.val
  let Y' := (m.equiv (inclNeighbourhood (by omega : r ≤ s) ⟨Y, x.property⟩)).val
  let b : g.block Y := ⟨x.val, by simp [Grid.block, Y]⟩
  have hw (j : Fin 2) : g.width (axisVal Y j) = g'.width (axisVal Y' j) :=
    matched_width hg hg' hr m hl hf hsame (inclNeighbourhood (by omega)
      ⟨Y, x.property⟩) (by rw [Bg.PathGeometry.dist_comm]; exact
      (mem_single_neighbourhood _ _ _).1 x.property) j
  exact blockMatch_offset hg hg' Y Y' m.sign (hw 0) (hw 1) b

/-- The normalized weight of a fine site in its parent block is preserved. -/
theorem finePatchEquiv_Q {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (x : FinePatch g o r) :
    let y := (finePatchEquiv hg hg' hr m hl hf hsame x).val
    g.Q φ (g.index x.val) x.val = g'.Q φ (g'.index y) y := by
  dsimp only
  rw [finePatchEquiv_index hg hg' hr m hl hf hsame x]
  let Y := g.index x.val
  let Y' := (m.equiv (inclNeighbourhood (by omega : r ≤ s) ⟨Y, x.property⟩)).val
  let b : g.block Y := ⟨x.val, by simp [Grid.block, Y]⟩
  have hw (j : Fin 2) : g.width (axisVal Y j) = g'.width (axisVal Y' j) :=
    matched_width hg hg' hr m hl hf hsame (inclNeighbourhood (by omega)
      ⟨Y, x.property⟩) (by rw [Bg.PathGeometry.dist_comm]; exact
      (mem_single_neighbourhood _ _ _).1 x.property) j
  exact blockMatch_Q hg hg' hφ Y Y' m.sign (hw 0) (hw 1) b

theorem finePatchEquiv_center {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {x : g.X} {x' : g'.X} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hm : g.MatchedSites g' x x' s m) :
    (finePatchEquiv hg hg' hr m hl hf hsame ⟨x, by simp [neighbourhood, siteDist]⟩).val = x' := by
  let X₀ : FinePatch g (g.index x) r := ⟨x, by simp [neighbourhood, siteDist]⟩
  let y := (finePatchEquiv hg hg' hr m hl hf hsame X₀).val
  have he : g'.index y = g'.index x' := by
    rw [finePatchEquiv_index hg hg' hr m hl hf hsame X₀]
    exact Finset.mem_singleton.mp ((m.changed _).mp (Finset.mem_singleton_self _))
  obtain ⟨hoff₀, hoff₁⟩ := finePatchEquiv_offset hg hg' hr m hl hf hsame X₀
  change (offset g' y).1 = (if m.sign 0 = 1 then (offset g x).1 else
    g.width (g.index x).1.val - ((offset g x).1 + 1)) at hoff₀
  change (offset g' y).2 = (if m.sign 1 = 1 then (offset g x).2 else
    g.width (g.index x).2.val - ((offset g x).2 + 1)) at hoff₁
  have h₀ := hm.2 0
  have h₁ := hm.2 1
  simp only [ite_true, one_ne_zero, ite_false] at h₀ h₁
  have hh : offset g' y = offset g' x' := by
    apply Prod.ext
    · dsimp only [offset] at hoff₀ ⊢
      rw [hoff₀]
      split_ifs with hsg
      · simpa [hsg] using h₀.2.1
      · have h := h₀.2.1
        simp only [ite_eq_right hsg] at h
        omega
    · dsimp only [offset] at hoff₁ ⊢
      rw [hoff₁]
      split_ifs with hsg
      · simpa [hsg] using h₁.2.1
      · have h := h₁.2.1
        simp only [ite_eq_right hsg] at h
        omega
  change y = x'
  rw [← fineAt_offset g' hg' y, he, hh, fineAt_offset g' hg' x']

end SigmaModel.CompactMinimumComparison

