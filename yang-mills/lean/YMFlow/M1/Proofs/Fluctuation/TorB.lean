module
public import YMFlow.M1.Proofs.Fluctuation.Part2d
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus15

/-!
# Lifts, projections and periodic sums over boxes (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem liftPt_bounds (L : ℕ+) (y : Pt (Torus L)) (α : Dir) :
    0 ≤ liftPt y α ∧ liftPt y α < L := by
  simp only [liftPt]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (y α)⟩

/-- The sum of an `L`-periodic function over the box `[0, NL)⁴` is `N⁴` times its sum over the
torus. -/
theorem sum_box_periodic (L : ℕ+) (N : ℕ) (F : Pt ℤ → ℝ) (hF : ∀ x v, F (x + (L : ℤ) • v) = F x) :
    ∑ x ∈ Lib.Misc.boxN (N * L), F x = (N : ℝ) ^ 4 * ∑ y : Pt (Torus L), F (liftPt y) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast L.pos
  set D := (Finset.univ : Finset (Pt (Torus L))) ×ˢ Lib.Misc.boxN N
  have h1 : ∑ x ∈ Lib.Misc.boxN (N * L), F x = ∑ yn ∈ D, F (liftPt yn.1 + (L : ℤ) • yn.2) := by
    symm
    refine Finset.sum_nbij' (fun yn => liftPt yn.1 + (L : ℤ) • yn.2)
      (fun x => (proj L x, fun α => x α / (L : ℤ))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro yn hyn
      simp only [D, Finset.mem_product, Finset.mem_univ, true_and, Lib.Misc.mem_boxN] at hyn
      simp only [Lib.Misc.mem_boxN]
      intro α
      obtain ⟨a1, a2⟩ := liftPt_bounds L yn.1 α
      obtain ⟨n1, n2⟩ := hyn α
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      constructor <;> nlinarith
    · intro x hx
      simp only [Lib.Misc.mem_boxN] at hx
      simp only [D, Finset.mem_product, Finset.mem_univ, true_and, Lib.Misc.mem_boxN]
      intro α
      obtain ⟨x1, x2⟩ := hx α
      push_cast at x2
      exact ⟨Int.ediv_nonneg x1 hL.le, Int.ediv_lt_of_lt_mul hL (by linarith)⟩
    · intro yn _
      ext1
      · exact (Lib.Taylor.proj_add_smul L _ _).trans ((@Lib.Torus.proj_liftPt L _))
      · funext α
        obtain ⟨a1, a2⟩ := liftPt_bounds L yn.1 α
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt a1 a2, zero_add]
    · intro x _
      exact (Lib.Torus.eq_lift_add L x).symm
  rw [h1, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hF]
  rw [Finset.sum_const, nsmul_eq_mul, Lib.Misc.boxN, Fintype.card_piFinset]
  simp

end YMFlow.M1.Fluctuation
