module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Uniform thresholds over finitely many templates in DelSampleJoin

Take common spacing, stiffness, and length thresholds for the finitely many
arcs and profile changes, P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

theorem finite_uniform_thresholds {X : Type*} {A : Set X} (hA : A.Finite)
    (P : X → ℝ → ℝ → ℝ → Prop)
    (h : ∀ x ∈ A, ∃ h₀ b₀ K : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ K ∧
      ∀ h b len : ℝ, h ≤ h₀ → b₀ ≤ b → K ≤ len → P x h b len) :
    ∃ h₀ b₀ K : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ K ∧
      ∀ x ∈ A, ∀ h b len : ℝ, h ≤ h₀ → b₀ ≤ b → K ≤ len → P x h b len := by
  classical
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, 1, zero_lt_one, le_rfl, le_rfl, by simp⟩
  | @insert x A hx hA ih =>
      obtain ⟨hₓ, bₓ, Kₓ, hhₓ, hbₓ, hKₓ, heₓ⟩ := h x (Set.mem_insert x A)
      obtain ⟨h₀, b₀, K₀, hh₀, hb₀, hK₀, he₀⟩ :=
        ih (fun y hy => h y (Set.mem_insert_of_mem x hy))
      refine ⟨min h₀ hₓ, max b₀ bₓ, max K₀ Kₓ, lt_min hh₀ hhₓ,
        hb₀.trans (le_max_left _ _), hK₀.trans (le_max_left _ _), ?_⟩
      intro y hy h' b len hh hb hlen
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact heₓ h' b len (hh.trans (min_le_right _ _)) ((le_max_right _ _).trans hb)
          ((le_max_right _ _).trans hlen)
      · exact he₀ y hy h' b len (hh.trans (min_le_left _ _)) ((le_max_left _ _).trans hb)
          ((le_max_left _ _).trans hlen)

end SigmaModel.DelSampleJoin
