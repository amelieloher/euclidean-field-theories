module

public import SigmaModel.Statements.Join.Walk
public import Mathlib.Tactic.Linarith

/-! # Greedy walk, B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel

theorem JoinGreedyWalk.proof : JoinGreedyWalk.Stmt := by
  classical
  intro M N Θ S q₀ d h hd hstart hstep
  have hchoose : ∀ j (q : M), ∃ a : Fin 6,
      Θ (j + 1) (S a q) ≤ (∑ b : Fin 6, Θ (j + 1) (S b q)) / 6 := by
    intro j q
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin 6 => Θ (j + 1) (S a q)) Finset.univ_nonempty
    refine ⟨a, ?_⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b hb => ha b hb)
    simp at hsum
    linarith
  choose a ha using hchoose
  let q : ℕ → M := Nat.rec q₀ (fun j v => S (a j v) v)
  refine ⟨q, rfl, ?_, ?_⟩
  · intro j hj
    exact ⟨a j (q j), rfl⟩
  · have bound : ∀ j ≤ N, Θ j (q j) ≤ Θ 0 q₀ + j * d := by
      intro j
      induction j with
      | zero => intro _; simp [q]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hmon : (j : ℝ) * d ≤ N * d := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ N by omega)) hd
        have hstrict : Θ j (q j) ≤ h := by linarith
        have hb := (ha j (q j)).trans (hstep j (by omega) (q j) hstrict)
        change Θ (j + 1) (q (j + 1)) ≤ _ at hb
        push_cast
        linarith
    intro j hj
    refine ⟨bound j hj, ?_⟩
    have hmon : (j : ℝ) * d ≤ N * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd
    linarith [bound j hj]

end SigmaModel
