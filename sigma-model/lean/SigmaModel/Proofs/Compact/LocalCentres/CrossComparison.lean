module

public import SigmaModel.Proofs.Compact.LocalCentres.ReferenceComparison
public import SigmaModel.Proofs.Compact.LocalCentres.LocalComparison

/-!
# Comparison on the two grids (P2:L1078–1082)

When both source axes are free, first match the unreflected source offset
to the reference grid and then apply its exact square symmetries.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

variable {g g' : Grid} {n j s₀ l : ℕ}

/-- The cross-grid minimum comparison once the radius and side inequalities
have been discharged. -/
@[expose] def CrossComparison (g g' : Grid) (n : ℕ) (τ E : ℝ) (l : ℕ)
    (S : Config g.Y n → Config g.X n) (S' : Config g'.Y n → Config g'.X n) : Prop :=
  ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x y,
    ∀ m : Match ({g.index x} : Finset g.Y) ({g'.index y} : Finset g'.Y)
      (2 * l + g.L + 4),
    m.sameGrid = false → g.MatchedSites g' x y _ m →
    (∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
      (Y : g.Y) ∈ ball (g.index x) l → V Y = V' (m.equiv Y)) →
    ‖(S V x : Amb n) - S' V' y‖ ≤ E

theorem free_offsets_lt (H : LocalComparisonScales g s₀ j l) (x : g.X)
    (h : ∀ i, FreeAxis g s₀ (g.index x) i) (i : Fin 2) :
    axisFineOffset g x i < g.L := by
  have he := axisFineOffset_lt g H.legal x i
  rw [freeAxis_width g H.legal H.largeL (h i)] at he
  exact he

theorem cross_term_close (hbox : CompactBoxRetraction.Stmt)
    (H : LocalComparisonScales g s₀ j l)
    (hg' : g'.Legal) (hr : g'.remainder = 0) (hL : g.L = g'.L)
    (hR' : g.coarse ≤ g'.coarse)
    {τ E B η D ηloc Bnear ε : ℝ}
    (S : Config g.Y n → Config g.X n) (S' : Config g'.Y n → Config g'.X n)
    (href : g'.ReferenceCentres τ S')
    (hcompare : CrossComparison g g' n τ E l S S')
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (hclose : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F' x).F (V ∘ patchEmbed (j := j) (g'.index x)) : Amb n) - S' V x‖ ≤ ε)
    (x : g.X) (hfree : ∀ i, FreeAxis g s₀ (g.index x) i)
    (a : Orientation) (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
    ‖(referenceTerm g' F' (offsets g x) a (V ∘ patchEmbed (g.index x)) : Amb n) -
      S V x‖ ≤ ε + E := by
  have hR16 : 16 * l < g'.coarse := H.sideRadius.trans_le hR'
  have hk₁ : (offsets g x).1 < g'.L := hL ▸ free_offsets_lt H x hfree 0
  have hk₂ : (offsets g x).2 < g'.L := hL ▸ free_offsets_lt H x hfree 1
  let y := referenceSite g' (offsets g x)
  have hy : g'.index y = centralBlock g' := referenceSite_index g' hg' hr _ hk₁ hk₂
  have hyo : offsets g' y = offsets g x := referenceSite_offsets g' hg' hr _ hk₁ hk₂
  let m : Match ({g.index x} : Finset g.Y) ({g'.index y} : Finset g'.Y) (2 * l + g.L + 4) :=
    crossPatchMatch _ _ _ H.matchingSide hR' (fun i => by
      have h := hfree i
      unfold FreeAxis at h
      have := H.margin
      omega)
  have hm : m.sameGrid = false := rfl
  have hms : g.MatchedSites g' x y _ m := by
    refine ⟨hL, ?_⟩
    intro i
    have hw := freeAxis_width g H.legal H.largeL (hfree i)
    have ho := hfree i
    unfold FreeAxis at ho
    have hrem := H.legal.2.2.2.1
    have hs := H.largeL
    have hwidth : g.width (axis (g.index x) i).val =
        g'.width (axis (g'.index y) i).val := by rw [hw, Grid.width, hr, hL]; simp
    have hoff : axisFineOffset g x i = axisFineOffset g' y i := by
      fin_cases i
      · exact (congrArg Prod.fst hyo).symm
      · exact (congrArg Prod.snd hyo).symm
    have hcut : g.remainder ≤ (axis (g.index x) i).val := by omega
    have hcut' : g'.remainder ≤ (axis (g'.index y) i).val := by simp [hr]
    have hsign : m.sign i = 1 := rfl
    have hsecond : (if m.sign i = 1 then axisFineOffset g x i = axisFineOffset g' y i
        else axisFineOffset g x i + axisFineOffset g' y i + 1 =
          g.width (axis (g.index x) i).val) := by rw [hsign, ite_eq_left rfl]; exact hoff
    have hthird : m.sameGrid = false ∨ m.shift i ≠ 0 ∨ m.sign i ≠ 1 →
        g.remainder ≤ (axis (g.index x) i).val ∧
          g'.remainder ≤ (axis (g'.index y) i).val := fun _ => ⟨hcut, hcut'⟩
    have hh := And.intro hwidth (And.intro hsecond hthird)
    fin_cases i <;> exact hh
  obtain ⟨r⟩ := exists_patchRetraction hbox g' y hg' (2 * l) (by omega)
  let V' := copyField m r V
  have hV' : V' ∈ chart (4 * τ) := copyField_chart m r H.sideRadius hR16 V hV
  have hc := hcompare V hV V' hV' x y m hm hms
    (fun Y hy => copyField_agree m r H.sideRadius hR16 V Y hy)
  have he : V' ∘ patchEmbed (j := j) (g'.index y) = V ∘ patchEmbed (g.index x) := by
    funext p
    have hh := copyField_read H.radius m r hR16 V p
    change copyField m r V (patchEmbed (g'.index y) p) = V (patchEmbed (g.index x) p)
    simpa only [patchEmbed, show m.sign = fun _ => 1 from rfl, one_mul] using hh
  have h := referenceTerm_close g' hg' hr S' href F' hclose V' hV' y a
  rw [hyo, he] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S' V' y : Amb n) _).trans
    (add_le_add h (by simpa [norm_sub_rev] using hc))

end SigmaModel.CompactLocalCentres

