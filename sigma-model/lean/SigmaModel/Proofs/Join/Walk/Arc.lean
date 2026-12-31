module

public import SigmaModel.Proofs.Join.Walk.MeanStep

/-! # One normalized mesh arc, B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

open Compact

variable {p : ℕ}

/-- one mesh arc is a path -/
theorem arc_path (hv : JoinVariation.Stmt) {C ε M : ℝ} (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hB : ∀ c w : Sph 3, ∀ a : Fin 3, ∀ X ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        InnerProductGeometry.angle (joinCurve c w a X s) (joinCurve c w a X t) ≤ C * |s - t|)
    (Q P : Finset (Site p p)) (hM : (Q.card : ℝ) ≤ M) (c : Sph 3) (χ : Site p p → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (hχ0 : ∀ x ∉ P, χ x = 0) (v : Config (Site p p) 3)
    (a : Fin 3) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    JoinPath Q P v (move hv c χ a (sg * ε) v) (C * ε) (energyOn 1 Q v + 8 * M * C * ε) := by
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  have hsg1 : |sg| = 1 := by rcases hsg with h | h <;> simp [h]
  have hmem : ∀ t ∈ Set.Icc 0 (C * ε), sg * (t / C) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : 0 ≤ t / C := div_nonneg ht.1 hC.le
    have h2 : t / C ≤ 1 := by rw [div_le_iff₀ hC]; nlinarith [ht.2]
    rw [Set.mem_Icc, ← abs_le, abs_mul, hsg1, one_mul, abs_of_nonneg h1]; exact h2
  have hang : ∀ s ∈ Set.Icc 0 (C * ε), ∀ t ∈ Set.Icc 0 (C * ε), ∀ x,
      InnerProductGeometry.angle (move hv c χ a (sg * (s / C)) v x : Amb 3)
        (move hv c χ a (sg * (t / C)) v x : Amb 3) ≤ |s - t| := by
    intro s hs t ht x
    refine (hB c (v x) a (χ x) (hχ x) _ (hmem s hs) _ (hmem t ht)).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, hsg1, one_mul, ← sub_div, abs_div, abs_of_pos hC]
    field_simp
  refine ⟨by positivity, fun t => move hv c χ a (sg * (t / C)) v, ?_, ?_, ?_, hang, ?_⟩
  · simp [move_zero]
  · dsimp only; rw [mul_div_cancel_left₀ _ hC.ne']
  · intro t _ x hx; exact move_fix hv c χ a _ v (hχ0 x hx)
  · intro t ht
    have h0 : (0:ℝ) ∈ Set.Icc 0 (C * ε) := ⟨le_rfl, by positivity⟩
    have key := energy_lip hC Q hM v (move hv c χ a (sg * (t / C)) v) hε0.le (fun x => by
      have h1 := hang 0 h0 t ht x
      have h2 := chord_le_angle (move hv c χ a (sg * (0 / C)) v x : Amb 3)
        (move hv c χ a (sg * (t / C)) v x : Amb 3) (by simp) (by simp)
      have h3 : move hv c χ a (sg * (0 / C)) v = v := by simp [move_zero]
      rw [h3] at h1 h2
      refine h2.trans (h1.trans ?_)
      rw [zero_sub, abs_neg, abs_of_nonneg ht.1]; exact ht.2)
    exact key

end SigmaModel.JoinWalk
