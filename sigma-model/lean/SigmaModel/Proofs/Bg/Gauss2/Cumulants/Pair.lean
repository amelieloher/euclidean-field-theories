module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import Mathlib.Tactic.Ring

/-!
# Two-variable cumulants and two-group connectivity

`JointCumulantTwo` and `ConnectsTwoGroups` at L2050 and L6549.

-/

public section

open Finset MeasureTheory

namespace SigmaModel.Bg

theorem JointCumulantTwo.proof : JointCumulantTwo.Stmt := by
  intro Ω 𝕜 _ _ μ F
  have hu : (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {⊤, ⊥} := by decide
  have hn : (⊤ : Finpartition (univ : Finset (Fin 2))) ≠ ⊥ := by decide
  have h1 : (⊤ : Finpartition (univ : Finset (Fin 2))).parts = {univ} := by decide
  have h2 : (⊥ : Finpartition (univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  unfold jointCumulant
  rw [hu, sum_pair hn, h1, h2]
  rw [prod_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

theorem ConnectsTwoGroups.proof : ConnectsTwoGroups.Stmt := by
  intro ι _ s group π
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h {0} fun b hb => by
      by_cases h0 : ∃ i ∈ b, group i = 0
      · obtain ⟨i, hi, h0⟩ := h0
        exact Or.inl fun j hj => by rw [← hc b hb i hi j hj, h0]; simp
      · push Not at h0
        exact Or.inr fun j hj => by simpa using h0 j hj
    revert this; decide
  · rintro ⟨b, hb, i, hi, j, hj, hij⟩ g hg
    have key : ∀ (g : Finset (Fin 2)) (x y : Fin 2), x ≠ y →
        ((x ∈ g ∧ y ∈ g) ∨ (x ∉ g ∧ y ∉ g)) → g = ∅ ∨ g = univ := by decide
    exact key g _ _ hij ((hg b hb).imp (fun h => ⟨h i hi, h j hj⟩) fun h => ⟨h i hi, h j hj⟩)
end SigmaModel.Bg
