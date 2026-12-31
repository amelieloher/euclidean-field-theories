module

public import SigmaModel.Statements.Spin.Pairings

/-!
# Transport of anchored coefficients to the joint coordinate space
L3477–L3489. The chart observation and its action use a joint fine/coarse
coordinate space. Transporting the harmonic polynomial to this space
preserves its exponential coefficient budget.
-/

public section

namespace SigmaModel.SpinSource

/-- Identifying coordinates can only decrease the anchored absolute
coefficient budget if their distances to the anchor agree. -/
theorem anchor_transport_le {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (loc : I → J) (A : (Fin m → I) → ℝ)
    (d : I → I → ℝ) (d' : J → J → ℝ) (o : I) (o' : J) (η : ℝ)
    (hd : ∀ i, d' o' (loc i) = d o i) :
    ∃ B : (Fin m → J) → ℝ,
      (∀ z, spinWickEval B z = spinWickEval A (z ∘ loc)) ∧
      spinWickAnchor d' η o' B ≤ spinWickAnchor d η o A := by
  classical
  let B (v : Fin m → J) := ∑ w ∈ Finset.univ.filter (fun w => loc ∘ w = v), A w
  refine ⟨B, ?_, ?_⟩
  · intro z
    simp only [spinWickEval, B, Function.comp_apply]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun w : Fin m → I => loc ∘ w) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun w => A w * ∏ j, z (loc (w j)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← (Finset.mem_filter.mp hw).2]
    rfl
  unfold spinWickAnchor
  dsimp only [B]
  calc
    _ ≤ ∑ v : Fin m → J,
        ∑ w ∈ Finset.univ.filter (fun w : Fin m → I => loc ∘ w = v),
          |A w| * Real.exp (η * ∑ j, d' o' (v j)) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun w : Fin m → I => loc ∘ w) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (fun w => |A w| * Real.exp (η * ∑ j, d o (w j)))]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w hw
      rw [← (Finset.mem_filter.mp hw).2]
      simp only [Function.comp_apply, hd]

end SigmaModel.SpinSource

