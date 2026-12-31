module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Restrict same-grid matches for the matrix coefficient tests of P2:L1186. -/

public section

namespace SigmaModel.CompactRemainder

open Compact

private def axisEquiv (R : ℕ) (sg sh : ℤ) : ZMod R ≃ ZMod R :=
  (if sg = 1 then Equiv.refl _ else Equiv.neg _).trans (Equiv.addRight (sh : ZMod R))

private theorem axisEquiv_apply (R : ℕ) {sg sh : ℤ} (h : sg = 1 ∨ sg = -1)
    (x : ZMod R) : axisEquiv R sg sh x = (sg : ZMod R) * x + (sh : ZMod R) := by
  rcases h with rfl | rfl <;> simp [axisEquiv]

private theorem axisEquiv_dist (R : ℕ) (sg sh : ℤ) (x y : ZMod R) :
    ((axisEquiv R sg sh x) - (axisEquiv R sg sh y)).valMinAbs.natAbs =
      (x - y).valMinAbs.natAbs := by
  by_cases h : sg = 1
  · simp [axisEquiv, h, add_sub_add_right_eq_sub]
  · simp only [axisEquiv, h, ite_false, Equiv.trans_apply, Equiv.neg_apply]
    change ((-x + (sh : ZMod R)) - (-y + (sh : ZMod R))).valMinAbs.natAbs = _
    rw [add_sub_add_right_eq_sub, show -x - -y = -(x - y) by ring,
      ZMod.natAbs_valMinAbs_neg]

/-- A same-side signed-coordinate match is the restriction of a global isometry. -/
def matchEquiv {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) : Site R R ≃ Site R R :=
  Equiv.prodCongr (axisEquiv R (m.sign 0) (m.shift 0))
    (axisEquiv R (m.sign 1) (m.shift 1))

theorem matchEquiv_dist {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (x y : Site R R) :
    siteDist (matchEquiv m x) (matchEquiv m y) = siteDist x y := by
  exact congrArg₂ (· + ·) (axisEquiv_dist R _ _ x.1 y.1) (axisEquiv_dist R _ _ x.2 y.2)

theorem matchEquiv_eq {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true) (x : neighbourhood A s) :
    matchEquiv m x = (m.equiv x : Site R R) := by
  have h0 := m.coordinate x 0
  have h1 := m.coordinate x 1
  simp only [hm, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  apply Prod.ext
  · change axisEquiv R (m.sign 0) (m.shift 0) x.val.1 = (m.equiv x).val.1
    rw [axisEquiv_apply R (m.sign_ok 0)]
    have h := congrArg (fun z : ℤ => (z : ZMod R)) h0
    simpa using h.symm
  · change axisEquiv R (m.sign 1) (m.shift 1) x.val.2 = (m.equiv x).val.2
    rw [axisEquiv_apply R (m.sign_ok 1)]
    have h := congrArg (fun z : ℤ => (z : ZMod R)) h1
    simpa using h.symm

theorem mem_neighbourhood {R : ℕ} [NeZero R] {A : Finset (Site R R)}
    {x : Site R R} {s : ℕ} (hx : x ∈ A) : x ∈ neighbourhood A s := by
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, by simp [siteDist]⟩

theorem matchEquiv_mem {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true) (x : Site R R) :
    x ∈ A ↔ matchEquiv m x ∈ A' := by
  constructor
  · intro hx
    rw [matchEquiv_eq m hm ⟨x, mem_neighbourhood hx⟩]
    exact (m.changed _).mp hx
  · intro hx
    let z : neighbourhood A' s := ⟨matchEquiv m x, mem_neighbourhood hx⟩
    let y := m.equiv.symm z
    have hy : (y : Site R R) ∈ A := (m.changed y).mpr (by
      rw [show m.equiv y = z from m.equiv.apply_symm_apply z]
      exact hx)
    have he := matchEquiv_eq m hm y
    rw [show m.equiv y = z from m.equiv.apply_symm_apply z] at he
    have hxy : (y : Site R R) = x := (matchEquiv m).injective he
    rwa [hxy] at hy

private theorem singleton_neighbourhood {R : ℕ} [NeZero R] (x y : Site R R) (s : ℕ) :
    y ∈ neighbourhood {x} s ↔ siteDist y x ≤ s := by
  simp [neighbourhood, eq_comm]

/-- Restrict the match to a singleton in the changed set, with the original margin. -/
def singletonMatch {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true) {x : Site R R} (hx : x ∈ A) :
    Match ({x} : Finset (Site R R)) {matchEquiv m x} s where
  equiv :=
    { toFun := fun y => ⟨matchEquiv m y, by
        rw [singleton_neighbourhood, matchEquiv_dist]
        exact (singleton_neighbourhood _ _ _).mp y.property⟩
      invFun := fun y => ⟨(matchEquiv m).symm y, by
        rw [singleton_neighbourhood, ← matchEquiv_dist m,
          Equiv.apply_symm_apply]
        exact (singleton_neighbourhood _ _ _).mp y.property⟩
      left_inv := fun y => Subtype.ext ((matchEquiv m).symm_apply_apply y)
      right_inv := fun y => Subtype.ext ((matchEquiv m).apply_symm_apply y) }
  changed := by
    intro y
    simp only [Finset.mem_singleton]
    exact (matchEquiv m).injective.eq_iff.symm
  adjacency := by
    intro y z
    change siteDist (matchEquiv m y) (matchEquiv m z) = 1 ↔
      siteDist (y : Site R R) (z : Site R R) = 1
    rw [matchEquiv_dist]
  sign := m.sign
  shift := m.shift
  sign_ok := m.sign_ok
  sameGrid := true
  same_side := fun _ => rfl
  cross := by simp
  coordinate := by
    intro y
    have hy : (y : Site R R) ∈ neighbourhood A s := by
      simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, (singleton_neighbourhood _ _ _).mp y.property⟩
    dsimp only
    intro j
    have h := m.coordinate ⟨y, hy⟩ j
    rw [← matchEquiv_eq m hm ⟨y, hy⟩] at h
    simpa only [hm, ite_true, Equiv.coe_fn_mk] using h
  margin := by
    intro y hy j hj
    rw [Finset.mem_singleton] at hy
    subst y
    exact m.margin x hx j (by simpa only [hm] using hj)
  target_margin := by
    intro y hy j _ hj
    rw [Finset.mem_singleton] at hy
    subst y
    exact m.target_margin _ ((matchEquiv_mem m hm x).mp hx) j hm hj

theorem singletonMatch_sameGrid {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true) {x : Site R R} (hx : x ∈ A) :
    (singletonMatch m hm hx).sameGrid = true := by simp [singletonMatch]

theorem singletonMatch_apply {R : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true) {x : Site R R} (hx : x ∈ A)
    (y : neighbourhood {x} s) :
    ((singletonMatch m hm hx).equiv y : Site R R) = matchEquiv m y := by
  simp [singletonMatch]

end SigmaModel.CompactRemainder
