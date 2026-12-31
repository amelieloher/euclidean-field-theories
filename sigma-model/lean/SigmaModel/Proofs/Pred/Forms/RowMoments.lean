module

public import SigmaModel.Statements.Pred.Forms
import SigmaModel.Proofs.Drift.MapRegularity.Localization
import SigmaModel.Proofs.Obs.Loads.Distance

/-! Exponential row moments for CutForms, P2:L2400–2408. -/

public section

namespace SigmaModel.Pred.Forms

open Compact

/-- The lattice exponential majorant has a summable second moment. -/
theorem summable_secondMoment {r : ℝ} (hr : 0 < r) :
    Summable (fun z : Lattice =>
      (1 + (stepNorm z : ℝ)) ^ 2 * Real.exp (-r * stepNorm z)) := by
  have h := DriftMapRegularity.summable_exp_lattice (half_pos hr)
  let k := min 1 (r / 4)
  have hk : 0 < k := lt_min zero_lt_one (by positivity)
  refine (h.mul_left (1 / k ^ 2)).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have h1 : k * (1 + (stepNorm z : ℝ)) ≤ Real.exp (k * stepNorm z) := by
    have := Real.add_one_le_exp (k * stepNorm z)
    have hk1 : k ≤ 1 := min_le_left _ _
    linarith
  have h2 : (1 + (stepNorm z : ℝ)) ^ 2 ≤
      (1 / k ^ 2) * (Real.exp (k * stepNorm z)) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ k * (1 + (stepNorm z : ℝ)))
      (Real.exp_nonneg _) |>.mpr h1]
  calc
    _ ≤ (1 / k ^ 2) * Real.exp (-(r - 2 * k) * stepNorm z) := by
      calc
        _ ≤ ((1 / k ^ 2) * Real.exp (k * stepNorm z) ^ 2) *
            Real.exp (-r * stepNorm z) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_assoc, pow_two (Real.exp _), ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hk2 : k ≤ r / 4 := min_le_right _ _
      have hd := ObsLoads.euclNorm_le_stepNorm z
      nlinarith [mul_nonneg (show 0 ≤ r / 2 - 2 * k by linarith)
        (Nat.cast_nonneg (α := ℝ) (stepNorm z)),
        mul_le_mul_of_nonneg_left hd (half_pos hr).le]

/-- Uniform absolute row sums and weighted second moments from an exponential envelope. -/
theorem exponential_rowBounds {r : ℝ} (hr : 0 < r) :
    ∃ S : ℝ, 0 < S ∧ ∀ (K : Lattice → Lattice → ℝ) (B a : ℝ),
      0 ≤ B → 0 ≤ a → a ≤ r / 2 →
      (∀ x y, |K x y| ≤ B * Real.exp (-r * stepNorm (x - y))) →
      (∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ B * S) ∧
      momentBound K a (B * S) := by
  let F (z : Lattice) := (1 + (stepNorm z : ℝ)) ^ 2 * Real.exp (-(r / 2) * stepNorm z)
  have hF : Summable F := summable_secondMoment (half_pos hr)
  have hF0 (z : Lattice) : 0 ≤ F z := by dsimp [F]; positivity
  refine ⟨∑' z, F z, hF.tsum_pos hF0 0 (by simp [F, stepNorm]), ?_⟩
  intro K B a hB ha har hK
  have hmajor (x y : Lattice) :
      |K x y| * (stepNorm (x - y) : ℝ)^2 * Real.exp (a * stepNorm (x - y)) ≤
        B * F (x - y) := by
    dsimp [F]
    have hd : 0 ≤ (stepNorm (x - y) : ℝ) := by positivity
    calc
      _ ≤ (B * Real.exp (-r * stepNorm (x - y))) *
          (1 + (stepNorm (x - y) : ℝ)) ^ 2 * Real.exp (a * stepNorm (x - y)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hK x y) (pow_le_pow_left₀ hd (by linarith) 2)
            (sq_nonneg _) (by positivity)) (Real.exp_nonneg _)
      _ = B * ((1 + (stepNorm (x - y) : ℝ)) ^ 2 *
          Real.exp ((a-r) * stepNorm (x - y))) := by
        rw [neg_mul, Real.exp_neg, sub_mul, Real.exp_sub]
        ring
      _ ≤ _ := by
        gcongr
        linarith
  have hplain (x y : Lattice) : |K x y| ≤ B * F (x - y) := by
    refine (hK x y).trans ?_
    dsimp [F]
    have he : Real.exp (-r * stepNorm (x - y)) ≤
        Real.exp (-(r / 2) * stepNorm (x - y)) := by
      apply Real.exp_le_exp.mpr
      gcongr
      linarith
    have hsq : 1 ≤ (1 + (stepNorm (x - y) : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (stepNorm (x-y))]
    calc
      _ ≤ B * Real.exp (-(r / 2) * stepNorm (x - y)) :=
        mul_le_mul_of_nonneg_left he hB
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact le_mul_of_one_le_left (Real.exp_nonneg _) hsq
  have hrows (x : Lattice) :
      Summable (fun y => B * F (x - y)) ∧
      (∑' y, B * F (x - y)) = B * ∑' z, F z := by
    let e : Lattice ≃ Lattice :=
      ⟨fun y => x - y, fun y => x - y, fun y => sub_sub_cancel x y, fun y => sub_sub_cancel x y⟩
    exact ⟨e.summable_iff.mpr (hF.mul_left B),
      (e.tsum_eq (fun z => B * F z)).trans (tsum_mul_left)⟩
  constructor
  · intro x
    have hs := (hrows x).1.of_nonneg_of_le (fun y => abs_nonneg _) (hplain x)
    exact ⟨hs, (hs.tsum_le_tsum (hplain x) (hrows x).1).trans_eq (hrows x).2⟩
  · intro x
    have hs := (hrows x).1.of_nonneg_of_le (fun y => by positivity) (hmajor x)
    exact ⟨hs, (hs.tsum_le_tsum (hmajor x) (hrows x).1).trans_eq (hrows x).2⟩

/-- Addition preserves absolute weighted row bounds. -/
theorem weighted_rows_add {X Y : Type*} (K J w : X → Y → ℝ) (M N : ℝ)
    (hw : ∀ x y, 0 ≤ w x y)
    (hK : ∀ x, Summable (fun y => |K x y| * w x y) ∧
      (∑' y, |K x y| * w x y) ≤ M)
    (hJ : ∀ x, Summable (fun y => |J x y| * w x y) ∧
      (∑' y, |J x y| * w x y) ≤ N) :
    ∀ x, Summable (fun y => |(K + J) x y| * w x y) ∧
      (∑' y, |(K + J) x y| * w x y) ≤ M + N := by
  intro x
  have hm (y : Y) : |(K + J) x y| * w x y ≤ |K x y| * w x y + |J x y| * w x y := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw x y)
  have hs := (hK x).1.add (hJ x).1
  have h := hs.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hw x y)) hm
  refine ⟨h, (h.tsum_le_tsum hm hs).trans ?_⟩
  rw [(hK x).1.tsum_add (hJ x).1]
  exact add_le_add (hK x).2 (hJ x).2

theorem absolute_rows_add {X Y : Type*} (K J : X → Y → ℝ) (M N : ℝ)
    (hK : ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ M)
    (hJ : ∀ x, Summable (fun y => |J x y|) ∧ (∑' y, |J x y|) ≤ N) :
    ∀ x, Summable (fun y => |(K + J) x y|) ∧ (∑' y, |(K + J) x y|) ≤ M+N := by
  simpa only [mul_one] using
    weighted_rows_add K J (fun _ _ => 1) M N (fun _ _ => zero_le_one)
      (by simpa only [mul_one] using hK) (by simpa only [mul_one] using hJ)

theorem momentBound_add {K J : Lattice → Lattice → ℝ} {a M N : ℝ}
    (hK : momentBound K a M) (hJ : momentBound J a N) :
    momentBound (K + J) a (M + N) := by
  simp only [momentBound, mul_assoc] at hK hJ ⊢
  exact weighted_rows_add K J (fun x y =>
    (stepNorm (x-y) : ℝ)^2 * Real.exp (a * stepNorm (x-y))) M N
    (fun _ _ => by positivity) hK hJ

end SigmaModel.Pred.Forms

