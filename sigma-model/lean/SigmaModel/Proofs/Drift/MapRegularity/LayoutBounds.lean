module

public import SigmaModel.Proofs.Drift.MapRegularity.LayoutDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.VertexBounds

/-!
# Factor estimates for Wick layouts, L2343–2348

The color indicators and coarse external legs are constant along
the input line. Fine legs and contractions use the scalar jet bound.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

variable {J X Y U S : Type} {d n : ℕ}

theorem WickLayout.leg_smooth [DecidableEq Y] (A : WickLayout J d U S)
    (site : Y × J → X) (P : ℝ → Matrix X Y ℝ) (u : ℝ)
    (hP : ∀ x y, ContDiffAt ℝ n (fun t => P t x y) u)
    (i : S) (w : Amb d) (x y : Y) :
    ContDiffAt ℝ n (fun t => A.leg site (P t) i w x y) u := by
  unfold WickLayout.leg
  cases A.offset i
  · exact (hP _ _).mul contDiffAt_const
  · exact contDiffAt_const

theorem WickLayout.leg_bound [DecidableEq Y] (A : WickLayout J d U S)
    (site : Y × J → X) (P : ℝ → Matrix X Y ℝ) (dist : Y → Y → ℝ)
    (hzero : ∀ x, dist x x = 0) {u a δ B : ℝ} (hδ : 0 ≤ δ) (hB : 1 ≤ B)
    (j : ℕ) (hP : ∀ x y k, |iteratedDeriv j (fun t => P t (site (x,k)) y) u| ≤
      B * Real.exp (-a * dist x y) * δ ^ j)
    (i : S) (w : Amb d) (hw : ‖w‖ ≤ 1) (x y : Y) :
    |iteratedDeriv j (fun t => A.leg site (P t) i w x y) u| ≤
      B * Real.exp (-a * dist x y) * δ ^ j := by
  have hcoord : |w (A.color i)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w (A.color i)).trans hw
  unfold WickLayout.leg
  cases A.offset i with
  | inl k =>
    change |iteratedDeriv j (fun t => P t (site (x,k)) y * w (A.color i)) u| ≤ _
    rw [iteratedDeriv_mul_const_field, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hcoord).trans (hP x y k)
  | inr k =>
    change |iteratedDeriv j (fun _ : ℝ => if x = y then w (A.color i) else 0) u| ≤ _
    cases j with
    | zero =>
      by_cases h : x = y
      · subst y
        simpa [hzero] using hcoord.trans hB
      · simp [h]
        exact mul_nonneg (zero_le_one.trans hB) (Real.exp_nonneg _)
    | succ j =>
      simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, abs_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hB) (Real.exp_nonneg _)) (pow_nonneg hδ _)

theorem WickLayout.contraction_smooth (A : WickLayout J d U S)
    (site : Y × J → X) (C : ℝ → Matrix X X ℝ) (u : ℝ)
    (hC : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u)
    (i j : S) (x y : Y) :
    ContDiffAt ℝ n (fun t => A.contraction site (C t) i j x y) u := by
  unfold WickLayout.contraction
  cases A.offset i <;> cases A.offset j <;> try exact contDiffAt_const
  by_cases h : A.color i = A.color j
  · simpa [h] using hC (site (x, _)) (site (y, _))
  · simpa [h] using (contDiffAt_const (c := (0 : ℝ)))

theorem WickLayout.contraction_bound (A : WickLayout J d U S)
    (site : Y × J → X) (C : ℝ → Matrix X X ℝ) (dist : Y → Y → ℝ)
    {u a δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (j : ℕ) (hC : ∀ x y k l, |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
      B * Real.exp (-a * dist x y) * δ ^ j)
    (i l : S) (x y : Y) :
    |iteratedDeriv j (fun t => A.contraction site (C t) i l x y) u| ≤
      B * Real.exp (-a * dist x y) * δ ^ j := by
  have hn := mul_nonneg (mul_nonneg hB (Real.exp_nonneg (-a * dist x y))) (pow_nonneg hδ j)
  unfold WickLayout.contraction
  cases A.offset i <;> cases A.offset l <;> try
    simpa only [Sum.elim_inr, Sum.elim_inl, iteratedDeriv_fun_const_zero, abs_zero] using hn
  by_cases h : A.color i = A.color l
  · simp only [Sum.elim_inl, h, ite_true]
    exact hC _ _ _ _
  · simpa [h] using hn

end SigmaModel.DriftMapRegularity
