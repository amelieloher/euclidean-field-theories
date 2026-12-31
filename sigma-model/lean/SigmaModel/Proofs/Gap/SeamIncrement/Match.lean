module

public import SigmaModel.Proofs.Stiff.InitialGrid.Match
public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Obs.Torus

/-! # Translated cross-grid patches for the seam comparison, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Compact CompactInitialGrid

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- A torus translation preserves the graph distance. -/
theorem siteDist_add_right {t w : ℕ} (x y a : Site t w) :
    siteDist (x + a) (y + a) = siteDist x y := by
  simp [siteDist, add_sub_add_right_eq_sub]

/-- A source patch away from the cut matches its translate on a larger torus. -/
theorem exists_translated_match (h : R ≤ R') (A : Finset (Site R R)) (l : ℕ)
    (hA : ∀ x ∈ A, Margin l x) (a : Site R' R') :
    ∃ m : Match A (A.image fun x => moveSite R' x + a) l, m.sameGrid = false ∧
      ∀ x : neighbourhood A l, (m.equiv x).val = moveSite R' x.val + a := by
  classical
  obtain ⟨m, hm, he⟩ := exists_crossMatch h A l hA
  let T : Site R' R' → Site R' R' := fun x => x + a
  let B := A.image (moveSite R')
  have hB : A.image (fun x => moveSite R' x + a) = B.image T := by
    change A.image (T ∘ moveSite R') = (A.image (moveSite R')).image T
    rw [Finset.image_image]
  rw [hB]
  have ht (x : Site R' R') : T x ∈ neighbourhood (B.image T) l ↔ x ∈ neighbourhood B l := by
    simp only [neighbourhood, Finset.mem_filter_univ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hd⟩
      exact ⟨y, hy, by simpa [T, siteDist_add_right] using hd⟩
    · rintro ⟨y, hy, hd⟩
      exact ⟨T y, ⟨y, hy, rfl⟩, by simpa [T, siteDist_add_right] using hd⟩
  let e : neighbourhood B l ≃ neighbourhood (B.image T) l := {
    toFun x := ⟨T x.val, (ht _).mpr x.property⟩
    invFun y := ⟨y.val - a, (ht _).mp (by simpa [T] using y.property)⟩
    left_inv x := Subtype.ext (by simp [T])
    right_inv y := Subtype.ext (by simp [T]) }
  refine ⟨{
    equiv := m.equiv.trans e
    changed := ?_
    adjacency := ?_
    sign := fun _ => 1
    shift := fun j => if j = 0 then a.1.val else a.2.val
    sign_ok := fun _ => Or.inl rfl
    sameGrid := false
    same_side := by simp
    cross := fun _ => ⟨h, fun _ => rfl⟩
    coordinate := ?_
    margin := ?_
    target_margin := by simp }, rfl, fun x => congrArg T (he x)⟩
  · intro x
    rw [m.changed]
    change (m.equiv x).val ∈ B ↔ T (m.equiv x).val ∈ B.image T
    exact (show Function.Injective T from fun _ _ hh => add_right_cancel hh).mem_finset_image.symm
  · intro x y
    rw [show siteDist ((m.equiv.trans e) x).val ((m.equiv.trans e) y).val =
        siteDist (m.equiv x).val (m.equiv y).val from siteDist_add_right _ _ _]
    exact m.adjacency x y
  · intro x
    dsimp only
    intro j
    have hx : (e (m.equiv x)).val = moveSite R' x.val + a := congrArg T (he x)
    fin_cases j <;> simp [hx, moveSite]
  · intro x hx j _
    obtain ⟨a, b, c, d⟩ := hA x hx
    fin_cases j
    · exact ⟨a, b⟩
    · exact ⟨c, d⟩

/-- Integer coordinates of a graph neighbourhood remain within its defining cut margins. -/
theorem neighbour_coord {A : Finset (Site R R)} {l : ℕ} (hA : ∀ x ∈ A, Margin l x)
    {z : Site R R} (hz : z ∈ neighbourhood A l) :
    ∃ x ∈ A, z.1.val ≤ x.1.val + l ∧ x.1.val ≤ z.1.val + l ∧
      z.2.val ≤ x.2.val + l ∧ x.2.val ≤ z.2.val + l := by
  obtain ⟨x, hx, hd⟩ := (Finset.mem_filter.mp hz).2
  let d := (Periods.square R R).lift (z - x)
  have hl : (d 0).natAbs + (d 1).natAbs ≤ l := hd
  have hzx : x + (Periods.square R R).proj d = z := by
    rw [(Periods.square R R).proj_lift]
    abel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hA x hx
  have hleft := (cast_add_of_range x.1 (d 0) h₁ h₂ (by omega) rfl).1
  have hright := (cast_add_of_range x.2 (d 1) h₃ h₄ (by omega) rfl).1
  change (((x + (Periods.square R R).proj d).1.val : ℕ) : ℤ) = x.1.val + d 0 at hleft
  change (((x + (Periods.square R R).proj d).2.val : ℕ) : ℤ) = x.2.val + d 1 at hright
  rw [hzx] at hleft hright
  exact ⟨x, hx, by omega, by omega, by omega, by omega⟩

end SigmaModel.GapSeamIncrement
