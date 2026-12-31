module

public import SigmaModel.Statements.Grad.Metric
import SigmaModel.Proofs.Grad.Metric.TorusGeometry
import SigmaModel.Proofs.Loc.Chords.ChartChord

/-!
# GradMetricEquivalence

The metric of P2:L3301–3315 is uniformly equivalent to the counting norm.
The quantitative bounds are those of P2:L3447–3455 and L3463.
-/

public section

namespace SigmaModel.GradMetricEquivalence

open Compact Grad

variable {R n : ℕ}

private theorem chart_chord_le {τ : ℝ} {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (x y : Site R R) : ‖(q y : Amb n) - q x‖ ≤ (siteDist x y : ℝ) * τ :=
  norm_sub_le_siteDist_mul (fun z => (q z : Amb n))
    (fun z i => by simpa only [chord, Bond.tip, norm_sub_rev] using (hq (z, i)).le) x y

private theorem area_bounds (u s : Amb n) :
    0 ≤ area u s ∧ area u s ≤ ‖u‖ ^ 2 * ‖s‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u s) 2
  rw [sq_abs, mul_pow] at h
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (sq_nonneg _)⟩

private theorem weighted_chord_sq {a τ : ℝ} (ha : 0 < a)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (x y : Site R R) :
    ‖(q y : Amb n) - q x‖ ^ 2 ≤ (2 / a ^ 2 * τ ^ 2) * Real.exp (a * siteDist x y) := by
  let d : ℝ := siteDist x y
  have hd : d ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * d) := by
    have he := Real.pow_div_factorial_le_exp (a * d) (by positivity) 2
    norm_num at he
    rw [show 2 / a ^ 2 * Real.exp (a * d) = 2 * Real.exp (a * d) / a ^ 2 by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [he]
  calc
    _ ≤ (d * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (chart_chord_le hq x y) 2
    _ ≤ ((2 / a ^ 2) * Real.exp (a * d)) * τ ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg τ)
    _ = _ := by ring

variable [NeZero R]

private theorem pair_row_abs_le {a B τ : ℝ} (ha : 0 < a)
    {W : Matrix (Site R R) (Site R R) ℝ} {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (v : Site R R → Amb n) (x : Site R R)
    (hW : ∑ y, Real.exp (a * siteDist x y) * |W x y| ≤ B) :
    |∑ y, W x y * area (v x) ((q y : Amb n) - q x)| ≤
      (2 / a ^ 2 * τ ^ 2 * ‖v x‖ ^ 2) * B := by
  let c := 2 / a ^ 2 * τ ^ 2
  calc
    _ ≤ ∑ y, |W x y * area (v x) ((q y : Amb n) - q x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (c * ‖v x‖ ^ 2) * (Real.exp (a * siteDist x y) * |W x y|) := by
      apply Finset.sum_le_sum
      intro y _
      obtain ⟨h₀, h₁⟩ := area_bounds (v x) ((q y : Amb n) - q x)
      rw [abs_mul, abs_of_nonneg h₀]
      calc
        _ ≤ |W x y| * (‖v x‖ ^ 2 * (c * Real.exp (a * siteDist x y))) :=
          mul_le_mul_of_nonneg_left
            (h₁.trans (mul_le_mul_of_nonneg_left (weighted_chord_sq ha hq x y)
              (sq_nonneg _))) (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hW (by dsimp [c]; positivity)

private theorem pair_abs_le {a B τ : ℝ} (ha : 0 < a)
    {W : Matrix (Site R R) (Site R R) ℝ}
    (hW : ∀ x, ∑ y, Real.exp (a * siteDist x y) * |W x y| ≤ B)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (v : Site R R → Amb n) :
    |pairForm W q v| ≤ (B / a ^ 2 * τ ^ 2) * countSq v := by
  rw [pairForm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    _ ≤ ∑ x, |∑ y, W x y * area (v x) ((q y : Amb n) - q x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (2 / a ^ 2 * τ ^ 2 * ‖v x‖ ^ 2) * B :=
      Finset.sum_le_sum fun x _ => pair_row_abs_le ha hq v x (hW x)
    _ = _ := by
      simp only [countSq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

private theorem edgeForm_bounds (q : Config (Site R R) n) (v : Site R R → Amb n) :
    0 ≤ edgeForm q v ∧ edgeForm q v ≤ 16 * countSq v := by
  constructor
  · unfold edgeForm projectedEdge
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  let f (x y : Site R R) := if siteDist x y = 1 then 2 * ‖v x‖ ^ 2 else 0
  calc
    _ ≤ ∑ x, ∑ y, (f x y + f y x) := by
      unfold edgeForm projectedEdge
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have hxy := Bg.PathGeometry.dist_comm y x
      by_cases h : siteDist x y = 1
      · simp only [f, hxy, ite_eq_left h]
        have hp := (LocChordWindow.proj_norm (q x) (v y - v x)).trans (norm_sub_le _ _)
        have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
        nlinarith only [hs, sq_nonneg (‖v x‖ - ‖v y‖)]
      · simp [f, hxy, h]
    _ = 2 * ∑ x, ∑ y, f x y := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun x y => f y x), two_mul]
    _ ≤ 2 * ∑ x, 8 * ‖v x‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
      simpa only [f, ← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using
        sum_siteDist_eq_one_const_le x (show 0 ≤ 2 * ‖v x‖ ^ 2 by positivity)
    _ = _ := by rw [countSq, ← Finset.mul_sum, ← mul_assoc]; norm_num

private theorem chordForm_bounds {τ : ℝ} (hτ : 0 ≤ τ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (v : Site R R → Amb n) :
    0 ≤ chordForm q v ∧ chordForm q v ≤ (2 * τ) ^ Compact.p * countSq v := by
  have hv (x : Site R R) : edgeVariation (Bg.ambientConfig q) x ≤ 2 * τ := by
    rw [edgeVariation, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ y, if siteDist x y = 1 then τ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro y _
        by_cases h : siteDist x y = 1
        · have hc := chart_chord_le hq x y
          rw [h, Nat.cast_one, one_mul] at hc
          simpa only [Bg.ambientConfig, ite_eq_left h] using
            pow_le_pow_left₀ (norm_nonneg _) hc 2
        · simp [h]
      _ ≤ 4 * τ ^ 2 := sum_siteDist_eq_one_const_le x (sq_nonneg τ)
      _ = _ := by ring
  unfold chordForm
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold edgeVariation; positivity, ?_⟩
  rw [countSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hv x) (by norm_num [Compact.p])

private theorem mass_bounds {W : Matrix (Site R R) (Site R R) ℝ}
    (hm : ∀ x, 3 / 4 ≤ rowMass W x ∧ rowMass W x ≤ 5 / 4) (v : Site R R → Amb n) :
    (3 / 4) * countSq v ≤ ∑ x, rowMass W x * ‖v x‖ ^ 2 ∧
      (∑ x, rowMass W x * ‖v x‖ ^ 2) ≤ (5 / 4) * countSq v := by
  simp only [countSq, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x).1 (sq_nonneg _),
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x).2 (sq_nonneg _)⟩

end SigmaModel.GradMetricEquivalence

namespace SigmaModel

open Compact Grad GradMetricEquivalence

theorem GradMetricEquivalence.proof : GradMetricEquivalence.Stmt := by
  intro a B ha hB
  let C := B / a ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, Real.sqrt ((1 / 4) / C), hC, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro Kvel τ hK hτ hτ₀ R n _ _ W hW hm q hq v _
  have hsmall : C * τ ^ 2 ≤ 1 / 4 := by
    have hs := pow_le_pow_left₀ hτ.le hτ₀ 2
    rw [Real.sq_sqrt (by positivity)] at hs
    simpa only [mul_comm C] using (le_div_iff₀ hC).mp hs
  obtain ⟨hm₀, hm₁⟩ := mass_bounds hm v
  obtain ⟨hp₀, hp₁⟩ := abs_le.mp (pair_abs_le ha hW hq v)
  obtain ⟨he₀, he₁⟩ := edgeForm_bounds q v
  obtain ⟨hs₀, hs₁⟩ := chordForm_bounds hτ.le hq v
  have hl : (3 / 4 - C * τ ^ 2) * countSq v ≤ metric Kvel W q v := by
    unfold metric
    change -(C * τ ^ 2 * countSq v) ≤ pairForm W q v at hp₀
    linarith only [hm₀, hp₀, mul_nonneg hK he₀, hs₀]
  refine ⟨hl, ?_, ?_⟩
  · unfold metric
    change pairForm W q v ≤ C * τ ^ 2 * countSq v at hp₁
    linarith only [hm₁, hp₁, mul_le_mul_of_nonneg_left he₁ hK, hs₁]
  · have hv : 0 ≤ countSq v := by unfold countSq; positivity
    calc
      countSq v / 2 = (1 / 2) * countSq v := by ring
      _ ≤ (3 / 4 - C * τ ^ 2) * countSq v :=
        mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hv
      _ ≤ _ := hl

end SigmaModel

