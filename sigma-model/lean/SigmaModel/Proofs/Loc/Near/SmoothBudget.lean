module

public import SigmaModel.Statements.Loc.Density
public import SigmaModel.Proofs.Obs.Loads.Walk
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summing the load budgets of the smooth terms for `LocDerivativeNear`
(L2888, L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

private theorem load_price_summable :
    Summable (fun h : ℕ => (h : ℝ) ^ 2 * Real.exp (-32 * h)) := by
  have h : ‖Real.exp (-32)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  simpa only [← Real.exp_nat_mul, mul_comm (-32 : ℝ)] using
    (summable_pow_mul_geometric_of_norm_lt_one 2 h)

open Classical in
theorem smooth_load_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
      (M : ℕ) (_hM : 1 ≤ M) (a : G → Finset G → Finset (EdgeOf G) → ℝ)
      (A : ℝ) (_hA : 0 ≤ A), (∀ o P Y, 0 ≤ a o P Y) →
      (∀ x h, 1 ≤ h →
        (∑ o, ∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
          if x ∈ P ∧ T.load M P = h then a o P Y else 0) ≤
          A * (h : ℝ) ^ 2 * Real.exp (-64 * h)) →
      ∀ (x : G) (R : ℝ),
        (∑ o, ∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
          if x ∈ P ∧ R ≤ (T.load M P : ℝ) then a o P Y else 0) ≤
          C * A * Real.exp (-32 * R) := by
  let f := fun h : ℕ => (h : ℝ) ^ 2 * Real.exp (-32 * h)
  have hf (h : ℕ) : 0 ≤ f h := by dsimp [f]; positivity
  refine ⟨∑' h, f h, tsum_nonneg hf, ?_⟩
  intro G _ _ T M hM a A hA ha hb x R
  let H := (Finset.univ : Finset (Finset G)).image (T.load M)
  let w := fun o P Y => if x ∈ P ∧ R ≤ (T.load M P : ℝ) then a o P Y else 0
  have hsplit (P : Finset G) (D : ℝ) :
      (∑ h ∈ H, if T.load M P = h then D else 0) = D :=
    Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hload (h : ℕ) : (∑ o, ∑ P, ∑ Y, if T.load M P = h then w o P Y else 0) ≤
      A * Real.exp (-32 * R) * f h := by
    by_cases hR : R ≤ (h : ℝ)
    · cases h with
      | zero =>
        have hz (P : Finset G) : T.load M P ≠ 0 :=
          Nat.ne_of_gt (ObsLoads.load_eligible (T := T) hM P).1
        simp only [ite_eq_right (hz _), Finset.sum_const_zero]
        positivity
      | succ h =>
        have he (o P Y) : (if T.load M P = h + 1 then w o P Y else 0) =
            if x ∈ P ∧ T.load M P = h + 1 then a o P Y else 0 := by
          by_cases hP : T.load M P = h + 1 <;> simp only [w, hP, hR, and_true,
            and_false, ite_true, ite_false]
        simp only [he]
        refine (hb x _ (by omega)).trans ?_
        rw [show -64 * ((h + 1 : ℕ) : ℝ) = -32 * (h + 1 : ℕ) + -32 * (h + 1 : ℕ) by ring,
          Real.exp_add]
        dsimp only [f]

        have hdecay := Real.exp_le_exp.mpr (show -32 * ((h + 1 : ℕ) : ℝ) ≤ -32 * R by linarith)
        calc
          _ ≤ (A * ((h + 1 : ℕ) : ℝ) ^ 2) * (Real.exp (-32 * ((h + 1 : ℕ) : ℝ)) *
            Real.exp (-32 * R)) := by gcongr
          _ = _ := by ring
    · have hz (o P Y) : (if T.load M P = h then w o P Y else 0) = 0 := by
        by_cases hP : T.load M P = h <;> simp [w, hP, hR]
      simp only [hz, Finset.sum_const_zero]
      positivity
  change (∑ o, ∑ P, ∑ Y, w o P Y) ≤ _
  calc
    _ = ∑ h ∈ H, ∑ o, ∑ P, ∑ Y, if T.load M P = h then w o P Y else 0 := by
      simp_rw [Finset.sum_comm (s := H), hsplit]
    _ ≤ ∑ h ∈ H, A * Real.exp (-32 * R) * f h := Finset.sum_le_sum fun h _ => hload h
    _ ≤ (A * Real.exp (-32 * R)) * ∑' h, f h := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (load_price_summable.sum_le_tsum _ (fun h _ => hf h))
        (by positivity)
    _ = _ := by ring

end SigmaModel.LocNear
