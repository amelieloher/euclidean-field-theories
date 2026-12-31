module

public import SigmaModel.Proofs.Hist.ObservationMatch.CentreFold
public import SigmaModel.Proofs.Hist.ObservationMatch.ReadPatch
public import SigmaModel.Proofs.Hist.PatchMatch.Proof
public import SigmaModel.Proofs.Compact.PassExtension.Guard
public import SigmaModel.Statements.Hist.Matches

/-!
# Agreement of centres read off the chart

P2:L1166 and P2:L1769. The literal pass only reads each centre through a
coarse square. With a nonzero guard, its folded coarse configuration is
in the chart where the centre matching assumption applies.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPass SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m}

/-- The match restricts about a single site in its inner half. -/
theorem singleton_match (Y : neighbourhood A l) (hY : Y.val ∈ neighbourhood A (l / 2))
    (s : ℕ) (hs : l / 2 + s ≤ l) :
    ∃ m₁ : Match ({Y.val} : Finset _) ({(m.equiv Y).val} : Finset _) s,
      m₁.sameGrid = m.sameGrid ∧ m₁.sign = m.sign ∧ m₁.shift = m.shift ∧
      (∀ Z ∈ neighbourhood ({Y.val} : Finset _) s, Z ∈ neighbourhood A l) ∧
      ∀ (Z : neighbourhood ({Y.val} : Finset _) s) (hZ : Z.val ∈ neighbourhood A l),
        (m₁.equiv Z).val = (m.equiv ⟨Z.val, hZ⟩).val := by
  obtain ⟨F', m₁, -, hgrid, hsign, hshift, hin, -, hm⟩ :=
    HistoryPatchMatch.proof g.coarse g'.coarse A A' l m {Y.val} s
      (Finset.singleton_subset_iff.mpr hY) hs
  have he : F' = {(m.equiv Y).val} := by
    have self {R : ℕ} [NeZero R] (F : Finset (Site R R)) (x) (hx : x ∈ F) :
        x ∈ neighbourhood F s :=
      mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
    ext u
    constructor
    · intro hu
      let z := m₁.equiv.symm ⟨u, self F' u hu⟩
      have hzu : (m₁.equiv z).val = u := by simp [z]
      have hz : z.val = Y.val := Finset.mem_singleton.mp ((m₁.changed z).mpr (hzu ▸ hu))
      have h := hm z (hin z.property)
      rw [hzu, show (⟨z.val, hin z.property⟩ : neighbourhood A l) = Y from Subtype.ext hz] at h
      exact Finset.mem_singleton.mpr h
    · intro hu
      rw [Finset.mem_singleton.mp hu]
      let z : neighbourhood ({Y.val} : Finset _) s :=
        ⟨Y.val, self _ _ (Finset.mem_singleton_self _)⟩
      have h := (m₁.changed z).mp (Finset.mem_singleton_self _)
      rwa [hm z Y.property] at h
  subst F'
  exact ⟨m₁, hgrid, hsign, hshift, hin, hm⟩

private theorem source_coord_lower (Y : neighbourhood A l)
    (hY : Y.val ∈ neighbourhood A (l / 2)) (i : Fin 2)
    (h : m.sameGrid = false ∨ m.sign i ≠ 1 ∨ m.shift i ≠ 0) :
    l / 2 ≤ (![Y.val.1.val, Y.val.2.val] : Fin 2 → ℕ) i := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hY
  have hm := m.margin a ha i h
  unfold siteDist at hd
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hm ⊢
    obtain ⟨h₁, h₂⟩ := CompactMinimumComparison.val_close_of_margin a.1 Y.val.1 (l / 2)
      (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm ⊢
    obtain ⟨h₁, h₂⟩ := CompactMinimumComparison.val_close_of_margin a.2 Y.val.2 (l / 2)
      (by omega) (by omega) (by omega)
    omega

private theorem matchedSites_of_offset (hg : g.Legal) (hL : g.L = g'.L)
    (hP : P.GridOffsets) (hl : g.L ≤ l / 2)
    (x : {x : g.X // g.index x ∈ neighbourhood A l})
    (hx : g.index x.val ∈ neighbourhood A (l / 2)) {s : ℕ}
    (m₁ : Match ({g.index x.val} : Finset _) ({g'.index (P.fine x).val} : Finset _) s)
    (hgrid : m₁.sameGrid = m.sameGrid) (hsign : m₁.sign = m.sign) (hshift : m₁.shift = m.shift) :
    g.MatchedSites g' x.val (P.fine x).val s m₁ := by
  refine ⟨hL, fun i => ?_⟩
  have hi := hP x i
  dsimp only at hi ⊢
  rw [hsign]
  refine ⟨hi.1, hi.2, fun h => ?_⟩
  rw [hgrid, hshift] at h
  have hw := source_coord_lower (m := m) ⟨g.index x.val, x.property⟩ hx i
    (h.imp_right Or.symm)
  have finish {u u' : ℕ} (hu : l / 2 ≤ u) (hw : g.width u = g'.width u') :
      g.remainder ≤ u ∧ g'.remainder ≤ u' := by
    have hgR := hg.2.2.2.1
    have hh : g.remainder ≤ u := by omega
    refine ⟨hh, ?_⟩
    simp only [Grid.width, not_lt.mpr hh, ite_false, add_zero] at hw
    split at hw <;> omega
  fin_cases i
  · exact finish hw hi.1
  · exact finish hw hi.1

variable {n : ℕ} {S : Config g.Y n → Config g.X n} {S' : Config g'.Y n → Config g'.X n}

/-- The centres agree when their local readout squares have short coarse chords. -/
theorem centre_eq {τ : ℝ} {r s₀ s : ℕ} (hτ : 0 < τ)
    (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) (hP : P.GridOffsets)
    (hl : g.L ≤ l / 2) (hls : l / 2 + s ≤ l) (h₀ : s₀ ≤ s) (hr : 2 * r ≤ s)
    (hsize : 2 * s + 2 ≤ g.coarse) (hsize' : 2 * s + 2 ≤ g'.coarse)
    (hS : g.LocalCentres τ r S) (hS' : g'.LocalCentres τ r S')
    (hc : ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x x' t, s₀ ≤ t →
      ∀ m₁ : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) t,
        m₁.sameGrid = m.sameGrid → g.MatchedSites g' x x' t m₁ → m₁.agree V V' →
        S V x = S' V' x')
    (x : {x : g.X // g.index x ∈ neighbourhood A l})
    (hx : g.index x.val ∈ neighbourhood A (l / 2))
    (V : Config g.Y n) (V' : Config g'.Y n)
    (hV : ∀ e : Bond g.coarse, e.1 ∈ ball (g.index x.val) r →
      e.tip ∈ ball (g.index x.val) r → chord V e < τ / 2)
    (hV' : ∀ e : Bond g'.coarse, e.1 ∈ ball (g'.index (P.fine x).val) r →
      e.tip ∈ ball (g'.index (P.fine x).val) r → chord V' e < τ / 2)
    (hread : ∀ Y : neighbourhood A l, Y.val ∈ ball (g.index x.val) r →
      V Y.val = V' (m.equiv Y).val) :
    S V x.val = S' V' (P.fine x).val := by
  have hmatch := singleton_match (m := m) ⟨g.index x.val, x.property⟩ hx s hls
  rw [← P.fine_block x] at hmatch
  obtain ⟨m₁, hgrid, hsign, hshift, hin, hm⟩ := hmatch
  let W := V ∘ squareFold r (g.index x.val)
  let W' := V' ∘ squareFold r (g'.index (P.fine x).val)
  have hW : W ∈ chart (4 * τ) :=
    squareFold_chart hτ _ _ hg.1 (by omega) V hV
  have hW' : W' ∈ chart (4 * τ) :=
    squareFold_chart hτ _ _ hg'.1 (by omega) V' hV'
  have hspec := squareFold_spec (g.index x.val) r hg.1 (by omega)
  have hspec' := squareFold_spec (g'.index (P.fine x).val) r hg'.1 (by omega)
  have hw : m₁.agree W W' := by
    intro Z
    obtain ⟨hZ, he⟩ := squareFold_match m₁ hr (by omega) (by omega) Z
    change V (squareFold r (g.index x.val) Z.val) =
      V' (squareFold r (g'.index (P.fine x).val) (m₁.equiv Z).val)
    rw [← he, hm _ (hin _ hZ)]
    exact hread ⟨_, hin _ hZ⟩ (hspec.2.1 _)
  calc
    S V x.val = S W x.val := hS.2.1 _ _ _ fun Y hy => by
      simp only [W, Function.comp_apply, hspec.1 Y hy]
    _ = S' W' (P.fine x).val := hc W hW W' hW' _ _ _ h₀ m₁ hgrid
      (matchedSites_of_offset hg hL hP hl x hx m₁ hgrid hsign hshift) hw
    _ = S' V' (P.fine x).val := (hS'.2.1 _ _ _ fun Y hy => by
      simp only [W', Function.comp_apply, hspec'.1 Y hy]).symm

end SigmaModel.HistoryObservationMatch
