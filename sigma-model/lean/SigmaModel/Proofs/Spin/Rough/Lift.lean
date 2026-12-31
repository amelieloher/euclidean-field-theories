module

public import SigmaModel.Proofs.Obs.Loads.Walk
import Mathlib.Tactic.Linarith

/-!
# Lifting light supports for `SpinRoughAction`

L3267–L3271. A lift of a load witness preserves its walk length and its covering radius.
-/

public section

namespace SigmaModel.SpinRough

open ObsLoads

private theorem plane_graphDist (x y : Lattice) :
    Periods.plane.graphDist x y = stepNorm (y - x) := by
  obtain ⟨z, hz, he⟩ := graphDist_witness Periods.plane x y
  change z = y - x at hz
  rwa [hz, eq_comm] at he

private theorem lift_walk {G : Type} [AddCommGroup G] (T : Periods G)
    (c : ℕ → G) (hc : ∀ j, T.graphDist (c j) (c (j + 1)) ≤ 1) :
    ∃ a : ℕ → Lattice, (∀ j, T.proj (a j) = c j) ∧
      ∀ j, Periods.plane.graphDist (a j) (a (j + 1)) ≤ 1 := by
  choose z hz hd using fun j => graphDist_witness T (c j) (c (j + 1))
  let a : ℕ → Lattice := Nat.rec (T.lift (c 0)) (fun j x => x + z j)
  have h₀ : a 0 = T.lift (c 0) := rfl
  have h₁ (j : ℕ) : a (j + 1) = a j + z j := rfl
  refine ⟨a, ?_, fun j => ?_⟩
  · intro j
    induction j with
    | zero => rw [h₀, T.proj_lift]
    | succ j ih =>
        rw [h₁, map_add, ih, hz]
        abel
  · rw [plane_graphDist, h₁, add_sub_cancel_left, hd]
    exact hc j

theorem anchored_load_lift {G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G)
    {M : ℕ} (hM : 1 ≤ M) {P : Finset G} {o : G} (ho : o ∈ P) :
    ∃ Q : Finset Lattice, Q.image T.proj = P ∧ T.lift o ∈ Q ∧
      Periods.plane.load M Q ≤ T.load M P ∧
      ∀ z ∈ Q, stepNorm (z - T.lift o) ≤ 4 * M * T.load M P := by
  classical
  let h := T.load M P
  obtain ⟨hh, c, hc, hcov⟩ := load_eligible (T := T) hM P
  obtain ⟨a, ha, hast⟩ := lift_walk T c hc
  choose j hj hlocal using fun x : P => hcov x.1 x.2
  choose z hz hdist using fun x : P => graphDist_witness T (c (j x)) x.1
  let w : P → Lattice := fun x => a (j x) + z x
  have hw (x : P) : T.proj (w x) = x := by
    simp [w, ha, hz]
  let r := T.lift o - w ⟨o, ho⟩
  have hr : T.proj r = 0 := by rw [map_sub, T.proj_lift, hw, sub_self]
  let Q : Finset Lattice := P.attach.image fun x => w x + r
  have ha₀ (x : P) : Periods.plane.graphDist (a (j x) + r) (w x + r) ≤ M := by
    rw [plane_graphDist, add_sub_add_right_eq_sub, show w x - a (j x) = z x by simp [w], hdist]
    rw [graphDist_symm T (c (j x)) ↑x]
    exact hlocal x
  have ha₁ (j : ℕ) :
      Periods.plane.graphDist (a j + r) (a (j + 1) + r) ≤ 1 := by
    rw [plane_graphDist, add_sub_add_right_eq_sub, ← plane_graphDist]
    exact hast j
  have hnear (x : P) : Periods.plane.graphDist (a 0 + r) (w x + r) ≤ M * h + M := by
    refine (graphDist_triangle _ _ _ _).trans (Nat.add_le_add ?_ (ha₀ x))
    exact (by simpa using graphDist_along Periods.plane ha₁ 0 (j x) :
      Periods.plane.graphDist (a 0 + r) (a (j x) + r) ≤ j x).trans (hj x)
  have hor : w ⟨o, ho⟩ + r = T.lift o := add_sub_cancel _ _
  refine ⟨Q, ?_, ?_, load_min hh ⟨fun j => a j + r, ha₁, ?_⟩, ?_⟩
  · dsimp only [Q]
    rw [Finset.image_image]
    have hproj : T.proj ∘ (fun y : P => w y + r) = Subtype.val := by
      funext y
      simp [hw, hr]
    rw [hproj]
    ext x
    simp
  · exact Finset.mem_image.mpr ⟨⟨o, ho⟩, Finset.mem_attach _ _, hor⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨j x, hj x, (graphDist_symm _ _ _).trans_le (ha₀ x)⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← plane_graphDist, ← hor]
    refine (graphDist_triangle _ _ (a 0 + r) _).trans ?_
    rw [graphDist_symm _ (w ⟨o, ho⟩ + r)]
    have h'M : M ≤ M * h := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left M hh
    linarith [hnear x, hnear ⟨o, ho⟩]

theorem load_proj_le {G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G)
    {M : ℕ} (hM : 1 ≤ M) (Q : Finset Lattice) :
    T.load M (Q.image T.proj) ≤ Periods.plane.load M Q := by
  classical
  obtain ⟨hh, c, hc, hcov⟩ := load_eligible (T := Periods.plane) hM Q
  have hdist (a b : Lattice) :
      T.graphDist (T.proj a) (T.proj b) ≤ Periods.plane.graphDist a b := by
    rw [plane_graphDist]
    exact graphDist_le T (map_sub T.proj b a)
  refine load_min hh ⟨fun j => T.proj (c j), fun j => (hdist _ _).trans (hc j), ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, h⟩ := hcov z hz
  exact ⟨j, hj, (hdist _ _).trans h⟩

end SigmaModel.SpinRough

