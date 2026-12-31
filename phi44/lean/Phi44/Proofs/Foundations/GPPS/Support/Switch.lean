module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The single-source-set law in the support argument

GPPS §4.4, p. 45, applies switching to an atom of the marked partition.
Admissibility makes the second colour's pairing condition automatic.
-/

open Filter
open scoped ENNReal NNReal symmDiff

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

def Realizes {N s t : ℕ} (p : LocalTangling s t) (n : Current (Fin N)) : Prop :=
  ∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
    (p i j = true ↔ IsingConnected Finset.univ n u v)

noncomputable def sourcedAtom (g lam : ℝ) (N s t : ℕ) (p : LocalTangling s t) : ℝ≥0∞ := by
  classical
  exact ∑' (n : Current (Fin N)) (m : Current (Fin N)),
    if Realizes p (n + m) then
      isingWeight Finset.univ (blockMarks N 0 (s + t)) (blockCoupling g lam N) n *
      isingWeight Finset.univ ∅ (blockCoupling g lam N) m
    else 0

private def rightMark {N s t : ℕ} (h : s + t ≤ N) : Fin t ↪ Fin N where
  toFun j := ⟨s + j.val, by have := j.isLt; omega⟩
  inj' a b hab := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))

private theorem rightMark_range {N s t : ℕ} (h : s + t ≤ N) :
    (Finset.univ : Finset (Fin t)).map (rightMark h) = blockMarks N s t := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, blockMarks, Finset.mem_filter]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x.val - s, by omega⟩, Fin.ext (Nat.add_sub_of_le hx)⟩

private theorem pairing_of_realizes {N s t : ℕ} {p : LocalTangling s t}
    (hN : s + t ≤ N) (hp : IsAdmissible p) {n : Current (Fin N)} (hn : Realizes p n) :
    IsingPairing Finset.univ (blockMarks N s t) n := by
  classical
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (rightMark_range hN ▸ hx)
  let A := (Finset.univ : Finset (Fin t)).filter (fun j => p (.inr i) (.inr j) = true)
  have he : A.map (rightMark hN) =
      (blockMarks N s t).filter (IsingConnected Finset.univ n (rightMark hN i)) := by
    ext v
    rw [← rightMark_range hN]
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, (hn (.inr i) (.inr j) _ _ rfl rfl).mp hj⟩
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, (hn (.inr i) (.inr j) _ _ rfl rfl).mpr hj, rfl⟩
  rw [← he, Finset.card_map]
  exact (hp.2 (.inr i)).2

/-- Switching on the whole block identifies the two-colour numerator
with the numerator with all sources in the first current. -/
theorem atom_eq_sourced (hSwitch : GPPSIsingSwitching.Stmt)
    {g lam : ℝ} {N s t : ℕ} {p : LocalTangling s t}
    (hN : s + t ≤ N) (hp : IsAdmissible p) :
    blockTanglingMass g lam N s t p = sourcedAtom g lam N s t p /
      (blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t)) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  let S := blockMarks N 0 s
  let T := blockMarks N s t
  let F : Current (Fin N) → ℝ≥0∞ := fun n => if Realizes p n then 1 else 0
  have hST : S ∆ T = blockMarks N 0 (s + t) := by
    ext x
    simp only [Finset.mem_symmDiff, S, T, blockMarks, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.zero_le, zero_add]
    omega
  have h := hSwitch (Fin N) Finset.univ Finset.univ S T (Finset.Subset.rfl)
    (Finset.subset_univ _) (Finset.subset_univ _) (blockCoupling g lam N) F
    ⟨1, fun n => by dsimp only [F]; split <;> simp⟩
  rw [hST] at h
  unfold blockTanglingMass sourcedAtom
  congr 1
  refine Eq.trans ?_ (h.trans ?_)
  · congr with n
    congr with m
    split
    · rename_i hnm
      have hr : Realizes p (n + m) := hnm
      simp only [F, hr, ite_true, mul_one]
      rfl
    · rename_i hnm
      have hr : ¬ Realizes p (n + m) := hnm
      simp only [F, hr, ite_false, mul_zero]
  · congr with n
    congr with m
    by_cases hnm : Realizes p (n + m)
    · have hpair : IsingPairing Finset.univ T (n + m) := pairing_of_realizes hN hp hnm
      simp only [F, hnm, ite_true, hpair, mul_one]
    · simp only [F, hnm, ite_false, ite_self, mul_zero]

end Phi44.Proofs.GPPSSupport
