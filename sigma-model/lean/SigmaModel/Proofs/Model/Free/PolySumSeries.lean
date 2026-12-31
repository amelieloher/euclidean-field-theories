module

public import SigmaModel.Statements.Model.Series

/-!
# PolySumSeries

Absolute convergence of the folded polynomial series in L1085–L1088.
The majorant uses the displacement weights and degree-two compensation of L1063–L1072.
-/

public section

namespace SigmaModel

private theorem tangAt_norm_le_one {n : ℕ} (q : Config (Site 0 0) n) (o x : Site 0 0) :
    ‖tangAt q o x‖ ≤ 1 := by
  unfold tangAt tang
  have hs : ‖(q x : Amb n) - inner ℝ (q o : Amb n) (q x : Amb n) • (q o : Amb n)‖ ^ 2 =
      1 - (inner ℝ (q o : Amb n) (q x : Amb n)) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (q x : Amb n),
      norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ (q o : Amb n) (q x : Amb n))]


private theorem unitSquare_bounds {n : ℕ} (q : Config (Site 0 0) n) (o : Site 0 0) :
    0 ≤ unitSquare q o ∧ unitSquare q o ≤ 1 := by
  unfold unitSquare
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [tangAt_norm_le_one q o (o + step 0 0 i),
        tangAt_norm_le_one q o (o - step 0 0 i),
        norm_nonneg (tangAt q o (o + step 0 0 i)),
        norm_nonneg (tangAt q o (o - step 0 0 i))]
    _ = _ := by norm_num

private theorem one_le_polyWeight {σ : ℝ} (hσ : 0 ≤ σ) (x : Site 0 0) :
    1 ≤ polyWeight σ x := by
  unfold polyWeight
  refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
  exact one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm x)])

private theorem polyTerm_abs_le {n h : ℕ} (q : Config (Site 0 0) n) (o : Site 0 0)
    (r : Fin h → Site 0 0 × Site 0 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    |polyTerm r o q| ≤ (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) +
      if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1, 0) ^ 2 else 0 := by
  let monomial : Bool × Bool × Bool → ℝ := fun g =>
    ∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))
  have hmonomial (g : Bool × Bool × Bool) : |monomial g| ≤ 1 := by
    dsimp [monomial]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (tangAt_norm_le_one _ _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using tangAt_norm_le_one _ _ _)
  have havg : |(∑ g, monomial g) / 8| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
    calc
      _ ≤ ∑ g, |monomial g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Bool × Bool × Bool, (1 : ℝ) := Finset.sum_le_sum fun g _ => hmonomial g
      _ = _ := by norm_num [Fintype.card_prod]
  have hweight : 1 ≤ ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 :=
    Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (one_le_polyWeight hσ _) (one_le_polyWeight hσ _)
  unfold polyTerm
  refine (abs_sub _ _).trans (add_le_add (havg.trans hweight) ?_)
  split_ifs
  · rw [abs_mul, abs_of_nonneg (unitSquare_bounds q o).1]
    exact mul_le_mul (Finset.abs_sum_le_sum_abs _ _)
      ((unitSquare_bounds q o).2.trans (one_le_pow₀ (one_le_polyWeight hσ _)))
      (unitSquare_bounds q o).1 (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · rw [abs_zero]

theorem PolySumSeries.proof : PolySumSeries.Stmt := by
  classical
  intro a σ C ha n w _ q u o p hp
  dsimp only
  let weight (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) +
      if p.2 = 1 then
        (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2
      else 0
  have hσ := (ha p hp).1.le
  have hterm (r : Fin p.2 → Site 0 0 × Site 0 0) :
      |(if IsShort u (polyGraph r (liftSite o)) (unfold q)
        then polyTerm r (liftSite o) (unfold q) else 0)| ≤ weight r := by
    have hpoly : |polyTerm r (liftSite o) (unfold q)| ≤ weight r :=
      polyTerm_abs_le _ _ r hσ
    split_ifs
    · exact hpoly
    · rw [abs_zero]
      exact (abs_nonneg _).trans hpoly
  have hs : Summable (fun r =>
      |a p.1 p.2 r * if IsShort u (polyGraph r (liftSite o)) (unfold q)
        then polyTerm r (liftSite o) (unfold q) else 0|) := by
    refine summable_of_sum_le (c := C) (fun r => abs_nonneg _) fun s => ?_
    refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 s)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hterm r) (abs_nonneg _)
  exact ⟨hs, hs.of_norm_bounded fun r => (Real.norm_eq_abs _).le⟩

end SigmaModel
