module

public import SigmaModel.Proofs.Compact.MinimumMatch.Neighbourhood
public import SigmaModel.Proofs.Compact.MinimumMatch.MatchGeometry

/-! Restricting a match to a single corresponding block, P2:L973–978. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

theorem singleton_zero_neighbourhood {R : ℕ} [NeZero R] (y o : Site R R) :
    y ∈ neighbourhood ({o} : Finset (Site R R)) 0 ↔ y = o := by
  rw [mem_single_neighbourhood]
  constructor
  · intro h; exact (Bg.PathGeometry.dist_zero_iff _ _).mp (by omega)
  · intro h; rw [h]; simp [siteDist]

@[expose] noncomputable def zeroMatch {R R' : ℕ} [NeZero R] [NeZero R']
    (Y : Site R R) (Y' : Site R' R') (sg sh : Fin 2 → ℤ) (sameGrid : Bool)
    (hsign : ∀ j, sg j = 1 ∨ sg j = -1)
    (hside : sameGrid = true → R = R') (hcross : sameGrid = false → R ≤ R' ∧ ∀ j, sg j = 1)
    (hcoord : ∀ j, if sameGrid then (axisVal Y' j : ℤ) = sg j * axisVal Y j + sh j
      else ((axisVal Y' j : ℤ) : ZMod R') = ((sg j * axisVal Y j + sh j : ℤ) : ZMod R'))
    (hmargin : ∀ j, sameGrid = false ∨ sg j ≠ 1 ∨ sh j ≠ 0 →
      1 ≤ axisVal Y j ∧ axisVal Y j + 2 ≤ R)
    (hmargin' : ∀ j, sameGrid = true → sg j ≠ 1 ∨ sh j ≠ 0 →
      1 ≤ axisVal Y' j ∧ axisVal Y' j + 2 ≤ R') :
    Match ({Y} : Finset (Site R R)) ({Y'} : Finset (Site R' R')) 0 where
  equiv := {
    toFun := fun _ => ⟨Y', (singleton_zero_neighbourhood _ _).2 rfl⟩
    invFun := fun _ => ⟨Y, (singleton_zero_neighbourhood _ _).2 rfl⟩
    left_inv := fun x => Subtype.ext ((singleton_zero_neighbourhood _ _).1 x.property).symm
    right_inv := fun x => Subtype.ext ((singleton_zero_neighbourhood _ _).1 x.property).symm
  }
  changed := fun x => by
    simp [(singleton_zero_neighbourhood _ _).1 x.property]
  adjacency := fun x y => by
    simp [(singleton_zero_neighbourhood _ _).1 x.property,
      (singleton_zero_neighbourhood _ _).1 y.property, siteDist]
  sign := sg
  shift := sh
  sign_ok := hsign
  sameGrid := sameGrid
  same_side := hside
  cross := hcross
  coordinate := fun x j => by
    have hx := (singleton_zero_neighbourhood _ _).1 x.property
    have he := hcoord j
    fin_cases j <;> simpa [axisVal, hx] using he
  margin := fun x hx j h => by
    have he := Finset.mem_singleton.mp hx
    subst x
    have he' := hmargin j h
    fin_cases j <;> simpa [axisVal] using he'
  target_margin := fun x hx j hs h => by
    have he := Finset.mem_singleton.mp hx
    subst x
    have he' := hmargin' j hs h
    fin_cases j <;> simpa [axisVal] using he'

/-- Restriction of a coarse match to two corresponding blocks away from the
cut in the transformed coordinates. -/
@[expose] noncomputable def restrictZeroMatch {g g' : Grid} (_hg : g.Legal) (_hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s) (hl : g.L = g'.L)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (Y : neighbourhood ({o} : Finset g.Y) s) (hY : siteDist o Y ≤ r) :
    Match ({(Y : g.Y)} : Finset g.Y) ({(m.equiv Y : g'.Y)} : Finset g'.Y) 0 := by
  have hcoord (j : Fin 2) :
      if m.sameGrid then (axisVal (m.equiv Y : g'.Y) j : ℤ) =
        m.sign j * axisVal (Y : g.Y) j + m.shift j
      else ((axisVal (m.equiv Y : g'.Y) j : ℤ) : ZMod g'.coarse) =
        ((m.sign j * axisVal (Y : g.Y) j + m.shift j : ℤ) : ZMod g'.coarse) := by
    have he := m.coordinate Y j
    fin_cases j <;> simpa [axisVal] using he
  refine zeroMatch (Y : g.Y) (m.equiv Y : g'.Y) m.sign m.shift m.sameGrid
    m.sign_ok m.same_side m.cross hcoord ?_ ?_
  · intro j h
    have hm := m.margin o (Finset.mem_singleton_self _) j h
    have hm' : s + 1 ≤ axisVal o j ∧ axisVal o j + s + 2 ≤ g.coarse := by
      fin_cases j <;> simpa [axisVal] using hm
    have hcl := coord_close o Y j r hY (by omega) (by omega)
    exact ⟨by have := hcl.1; omega, by have := hcl.2; omega⟩
  · intro j hsg h
    have hm := m.target_margin o' (Finset.mem_singleton_self _) j hsg h
    have hm' : s + 1 ≤ axisVal o' j ∧ axisVal o' j + s + 2 ≤ g'.coarse := by
      fin_cases j <;> simpa [axisVal] using hm
    have hd : siteDist o' (m.equiv Y) ≤ r := (singleton_match_dist m Y).trans_le hY
    have hcl := coord_close o' (m.equiv Y) j r hd (by omega) (by omega)
    exact ⟨by have := hcl.1; omega, by have := hcl.2; omega⟩

end SigmaModel.CompactMinimumComparison
