module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Diagonal restoration in the retained cumulant calculation, L2014–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Finset Classical

/-- Replace the omitted repeated pair by its square contribution. The residual is the
difference between the one-cutoff square and the diagonal product moment. -/
theorem pair_diagonal {Λ R : Type*} [Ring R] (L : Finset Λ)
    (w m D : Λ → R) (J : Λ → Λ → R) :
    (∑ i ∈ L, w i * D i) +
      (∑ p ∈ L ×ˢ L, w p.1 * ((if p.1 ≠ p.2 then J p.1 p.2 else 0) - m p.1 * m p.2)) =
      (∑ p ∈ L ×ˢ L, w p.1 * (J p.1 p.2 - m p.1 * m p.2)) +
        ∑ i ∈ L, w i * (D i - J i i) := by
  classical
  have h (i j : Λ) :
      w i * ((if i ≠ j then J i j else 0) - m i * m j) =
        w i * (J i j - m i * m j) - if i = j then w i * J i i else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ne_eq, not_true_eq_false, ite_false, ite_true]
      noncomm_ring
    · simp [hij]
  simp_rw [Finset.sum_product, h, Finset.sum_sub_distrib, mul_sub]
  have hs (i : Λ) : (∑ j ∈ L, if i = j then w i * J i i else 0) =
      if i ∈ L then w i * J i i else 0 := by
    rw [Finset.sum_ite_eq]
  simp_rw [hs]
  rw [Finset.sum_congr rfl (fun i hi => ite_eq_left hi)]
  simp only [Finset.sum_sub_distrib]
  abel

end SigmaModel.WindowRetained
