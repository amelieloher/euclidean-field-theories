module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The two-mark switching estimate for a complete block

The exact connection numerator used in GPPS Proposition 4.3, p. 41.
-/

open scoped ENNReal NNReal symmDiff

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem isingConnected_symm {V : Type} {U : Finset V} {n : Current V} {x y : V}
    (h : IsingConnected U n x y) : IsingConnected U n y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
    refine (Relation.ReflTransGen.single ?_).trans ih
    rcases hyz with ⟨hy, hz, hne, hpos⟩
    exact ⟨hz, hy, hne.symm, by rwa [Sym2.eq_swap]⟩

private theorem pair_pairing {V : Type} (U : Finset V) (n : Current V) {x y : V} (hne : x ≠ y) :
    letI : DecidableEq V := Classical.decEq V
    IsingPairing U {x, y} n ↔ IsingConnected U n x y := by
  classical
  have hx : IsingConnected U n x x := .refl
  have hy : IsingConnected U n y y := .refl
  constructor
  · intro h
    by_contra hn
    have hh := h x (Finset.mem_insert_self _ _)
    have hf : ({x, y} : Finset V).filter (IsingConnected U n x) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact (hn hz).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hx⟩
    rw [hf, Finset.card_singleton] at hh
    exact Nat.not_even_one hh
  · intro h z hz
    have h' := isingConnected_symm h
    have hf : ({x, y} : Finset V).filter (IsingConnected U n z) = {x, y} := by
      apply Finset.filter_eq_self.mpr
      intro v hv
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hx
        · rwa [Finset.mem_singleton.mp hv]
      · obtain rfl := Finset.mem_singleton.mp hz
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact h'
        · rwa [Finset.mem_singleton.mp hv]
    rw [hf, Finset.card_pair hne]
    exact ⟨1, rfl⟩

/-- Switching a pair writes an unnormalized connection probability as
the product of the mass with toggled sources and the two-mark mass. -/
public theorem connectionWeight_eq (hSwitch : GPPSIsingSwitching.Stmt)
    {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) {x y : Fin N} (hne : x ≠ y) :
    (by
      classical
      let : DecidableEq (Fin N) := Classical.decEq _
      exact
        (∑' (n : Current (Fin N)) (m : Current (Fin N)),
          if IsingConnected Finset.univ (n + m) x y then
            isingWeight Finset.univ S (blockCoupling g lam N) n *
              isingWeight Finset.univ ∅ (blockCoupling g lam N) m
          else 0) =
        blockMass g lam N (S ∆ {x, y}) * blockMass g lam N {x, y}) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  have hs : (S ∆ {x, y}) ∆ {x, y} = S := symmDiff_symmDiff_cancel_right _ _
  have h := hSwitch (Fin N) Finset.univ Finset.univ (S ∆ {x, y}) {x, y}
    Finset.Subset.rfl (Finset.subset_univ _) (Finset.subset_univ _)
    (blockCoupling g lam N) (fun _ => 1) ⟨1, by simp⟩
  rw [hs] at h
  simp only [mul_one] at h
  dsimp only
  unfold blockMass
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [h]
  congr with n
  congr with m
  rw [pair_pairing _ _ hne]
  split <;> simp only [mul_one, mul_zero]

end Phi44.Proofs.GPPSSupport
