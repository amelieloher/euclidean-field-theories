module

public import SigmaModel.Proofs.Compact.LocalCentres.MatchInvariance
public import SigmaModel.Proofs.Compact.LocalCentres.PatchFamily

/-!
# Comparison at the one-grid representatives (P2:L1080)

First transport a larger square for the minimum comparison, then use the
local patch approximation at the common representative.
-/

public section

open SigmaModel.Compact SigmaModel.Bg

namespace SigmaModel.CompactLocalCentres

variable {g : Grid} {n j s₀ l : ℕ}

/-- The comparison radius and margins, after the scalar thresholds have been
chosen. -/
structure LocalComparisonScales (g : Grid) (s₀ j l : ℕ) : Prop where
  legal : g.Legal
  largeL : 1000 * g.L ≤ s₀
  side : 100 * s₀ ≤ g.coarse
  s₀large : 1000 ≤ s₀
  radius : j ≤ l
  sideRadius : 16 * l < g.coarse
  margin : 2 * l + g.L + 4 ≤ s₀ / 200
  matchingSide : 4 * (2 * l + g.L + 4) < g.coarse

@[expose] def representativeMatch (H : LocalComparisonScales g s₀ j l)
    (x : g.X) (a : Bool × Bool) :
    Match ({g.index x} : Finset g.Y)
      ({g.index (localRepresentative g s₀ x a)} : Finset g.Y) (2 * l + g.L + 4) :=
  samePatchMatch _ _ (localSign g s₀ (g.index x) a)
    (localSign_ok g s₀ (g.index x) a) _ H.matchingSide (by
      intro i hi
      rw [localRepresentative_index g H.legal H.largeL H.side H.s₀large x a] at hi ⊢
      exact localRepresentative_margin g H.side H.s₀large H.margin x a i hi)

theorem representativeMatch_sites (H : LocalComparisonScales g s₀ j l)
    (x : g.X) (a : Bool × Bool) :
    g.MatchedSites g x (localRepresentative g s₀ x a) (2 * l + g.L + 4)
      (representativeMatch H x a) := by
  have hi := localRepresentative_index g H.legal H.largeL H.side H.s₀large x a
  simp only [Grid.MatchedSites]
  refine ⟨True.intro, fun i => ?_⟩
  let y := localRepresentative g s₀ x a
  have hwidth := localBase_width g H.legal H.largeL H.side H.s₀large (g.index x) i
  have hoff := localRepresentative_offset g H.legal H.largeL H.side H.s₀large x a i
  have hx := axisFineOffset_lt g H.legal x i
  have hsign := localSign_ok g s₀ (g.index x) a i
  have hthird : localSign g s₀ (g.index x) a i ≠ 1 ∨
      (axis (localBase g s₀ (g.index x)) i).val - localSign g s₀ (g.index x) a i *
        ((axis (g.index x) i).val : ℤ) ≠ 0 →
        g.remainder ≤ (axis (g.index x) i).val ∧
          g.remainder ≤ (axis (localBase g s₀ (g.index x)) i).val := by
    intro ht
    have hfree : FreeAxis g s₀ (g.index x) i := by
      by_contra hn
      rw [localBase_axis, ite_eq_right hn, localSign_fixed g _ _ _ _ hn] at ht
      norm_num at ht
    have h := centralBlock_free g s₀ H.side H.s₀large i
    have h' := H.largeL
    have hr := H.legal.2.2.2.1
    rw [localBase_axis, ite_eq_left hfree]
    unfold FreeAxis at h hfree
    omega
  have hsecond :
      (if localSign g s₀ (g.index x) a i = 1 then
        axisFineOffset g x i = localOffset g s₀ x a i else
        axisFineOffset g x i + localOffset g s₀ x a i + 1 =
          g.width (axis (g.index x) i).val) := by
    unfold localOffset
    split <;> omega
  have hmSign : (representativeMatch H x a).sign i =
      localSign g s₀ (g.index x) a i := rfl
  have hmShift : (representativeMatch H x a).shift i =
      (axis (g.index y) i).val - localSign g s₀ (g.index x) a i *
        ((axis (g.index x) i).val : ℤ) := rfl
  have hmSame : (representativeMatch H x a).sameGrid = true := rfl
  have hw : g.width (axis (g.index x) i).val = g.width (axis (g.index y) i).val := by
    rw [hi]
    exact hwidth.symm
  have ht : (representativeMatch H x a).sameGrid = false ∨
      (representativeMatch H x a).shift i ≠ 0 ∨
      (representativeMatch H x a).sign i ≠ 1 →
      g.remainder ≤ (axis (g.index x) i).val ∧
        g.remainder ≤ (axis (g.index y) i).val := by
    rw [hmSame, hmShift, hmSign, hi]
    intro hh
    apply hthird
    rcases hh with hh | hh | hh
    · contradiction
    · exact Or.inr hh
    · exact Or.inl hh
  rw [← hoff, ← hmSign] at hsecond
  have hh := And.intro hw (And.intro hsecond ht)
  fin_cases i <;> exact hh

/-- The one-grid minimum comparison, with its radius and scalar conditions
already discharged. -/
@[expose] def SameComparison (g : Grid) (n : ℕ) (τ E : ℝ) (l : ℕ)
    (S : Config g.Y n → Config g.X n) : Prop :=
  ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x y,
    ∀ m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) (2 * l + g.L + 4),
    m.sameGrid = true → g.MatchedSites g x y _ m →
    (∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
      (Y : g.Y) ∈ ball (g.index x) l → V Y = V' (m.equiv Y)) →
    ‖(S V x : Amb n) - S V' y‖ ≤ E

theorem oneGrid_term_close (hbox : CompactBoxRetraction.Stmt)
    (H : LocalComparisonScales g s₀ j l)
    {τ E B η D ηloc Bnear ε : ℝ}
    (S : Config g.Y n → Config g.X n)
    (hcompare : SameComparison g n τ E l S)
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hclose : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F x).F (V ∘ patchEmbed (j := j) (g.index x)) : Amb n) - S V x‖ ≤ ε)
    (x : g.X) (a : Bool × Bool) (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
    ‖((F (localRepresentative g s₀ x a)).F
      (V ∘ patchEmbed (g.index x) ∘
        orientSite (2 * j + 1) (effectiveOrientation g s₀ (g.index x) a)) : Amb n) -
      S V x‖ ≤ ε + E := by
  let y := localRepresentative g s₀ x a
  have hy : g.index y = localBase g s₀ (g.index x) :=
    localRepresentative_index g H.legal H.largeL H.side H.s₀large x a
  let m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) (2 * l + g.L + 4) :=
    representativeMatch H x a
  have hm : m.sameGrid = true := rfl
  have hsite : g.MatchedSites g x y _ m := representativeMatch_sites H x a
  obtain ⟨r⟩ := exists_patchRetraction hbox g y H.legal (2 * l) (by have := H.sideRadius; omega)
  let V' := copyField m r V
  have hV' : V' ∈ chart (4 * τ) := copyField_chart m r H.sideRadius H.sideRadius V hV
  have hc := hcompare V hV V' hV' x y m hm hsite
    (fun Y hY => copyField_agree m r H.sideRadius H.sideRadius V Y hY)
  have hr (p : Patch j) :
      V' (patchEmbed (g.index y) p) =
        V (patchEmbed (g.index x) (orientSite (2 * j + 1)
          (effectiveOrientation g s₀ (g.index x) a) p)) := by
    change copyField m r V (patchEmbed (g.index y) p) = _
    rw [copyField_read H.radius m r H.sideRadius V p]
    unfold patchEmbed
    rw [centered_effective]
    rfl
  have he : V' ∘ patchEmbed (j := j) (g.index y) =
      V ∘ patchEmbed (g.index x) ∘ orientSite (2 * j + 1)
        (effectiveOrientation g s₀ (g.index x) a) := funext hr
  rw [← he]
  exact (norm_sub_le_norm_sub_add_norm_sub ((F y).F _ : Amb n)
    (S V' y : Amb n) (S V x : Amb n)).trans
    (add_le_add (hclose y V' hV') (by simpa [norm_sub_rev] using hc))

end SigmaModel.CompactLocalCentres

