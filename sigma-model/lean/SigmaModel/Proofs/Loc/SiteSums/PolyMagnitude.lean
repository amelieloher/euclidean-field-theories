module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Proofs.Loc.SiteSums.PolyGeometry

/-! Polynomial magnitudes and anchor counts (L2889–L2890).

The tangent projection estimate follows the project's
`SigmaModel/Proofs/Model/Free/PolySumSeries.lean`.
-/

public section

namespace SigmaModel.LocSiteSums

noncomputable def displacementFactor {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  ∏ j, (1 + √(sqNorm (r j).1)) * (1 + √(sqNorm (r j).2))

private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hsum := Finset.sum_nonneg fun j (_ : j ∈ s) => ha j
    have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + a i by linarith [ha i])
    nlinarith [mul_nonneg (ha i) hsum]

private theorem displacement_sum_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    1 + ∑ j, (√(sqNorm (r j).1) + √(sqNorm (r j).2)) ≤ displacementFactor r := by
  refine (one_add_sum_le_prod Finset.univ _ (fun j => by positivity)).trans ?_
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  nlinarith [mul_nonneg (Real.sqrt_nonneg (sqNorm (r j).1)) (Real.sqrt_nonneg (sqNorm (r j).2))]

theorem displacement_one_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    1 ≤ displacementFactor r :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by positivity)).trans
    (displacement_sum_le r)

private theorem coord_le_sqrt_sqNorm (v : Site 0 0) :
    |(coordInt v.1 : ℝ)| ≤ √(sqNorm v) ∧ |(coordInt v.2 : ℝ)| ≤ √(sqNorm v) := by
  have he : sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 := rfl
  have hs := Real.sq_sqrt (by rw [he]; positivity : 0 ≤ sqNorm v)
  have hp := Real.sqrt_nonneg (sqNorm v)
  constructor
  · nlinarith [sq_abs (coordInt v.1 : ℝ), abs_nonneg (coordInt v.1 : ℝ),
      sq_nonneg (coordInt v.2 : ℝ)]
  · nlinarith [sq_abs (coordInt v.2 : ℝ), abs_nonneg (coordInt v.2 : ℝ),
      sq_nonneg (coordInt v.1 : ℝ)]

private theorem stepNorm_le_sqrt (v : Site 0 0) :
    (stepNorm (toLattice v) : ℝ) ≤ 2 * √(sqNorm v) := by
  obtain ⟨h₀, h₁⟩ := coord_le_sqrt_sqNorm v
  have he : (stepNorm (toLattice v) : ℝ) = |(coordInt v.1 : ℝ)| + |(coordInt v.2 : ℝ)| := by
    change (((coordInt v.1).natAbs + (coordInt v.2).natAbs : ℕ) : ℝ) = _
    simp
  rw [he]
  linarith

theorem polyRadius_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    (polyRadius r : ℝ) ≤ 2 * displacementFactor r := by
  have h := displacement_sum_le r
  rw [polyRadius, Nat.cast_add, Nat.cast_sum]
  have hs : (∑ j, ((stepNorm (toLattice (r j).1) + stepNorm (toLattice (r j).2) : ℕ) : ℝ)) ≤
      2 * ∑ j, (√(sqNorm (r j).1) + √(sqNorm (r j).2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    push_cast
    linarith [stepNorm_le_sqrt (r j).1, stepNorm_le_sqrt (r j).2]
  norm_num at hs ⊢
  linarith

private theorem tangAt_norm_le {n : ℕ} (q : Config (Site 0 0) n) (o x : Site 0 0) :
    ‖tangAt q o x‖ ≤ 1 := by
  unfold tangAt tang
  have hs : ‖(q x : Amb n) - inner ℝ (q o : Amb n) (q x : Amb n) • (q o : Amb n)‖ ^ 2 =
      1 - (inner ℝ (q o : Amb n) (q x : Amb n)) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (q x : Amb n),
      norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ (q o : Amb n) (q x : Amb n))]

private theorem unitSquare_le {n : ℕ} (q : Config (Site 0 0) n) (o : Site 0 0) :
    0 ≤ unitSquare q o ∧ unitSquare q o ≤ 1 := by
  unfold unitSquare
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h₁ := tangAt_norm_le q o (o + step 0 0 j)
      have h₂ := tangAt_norm_le q o (o - step 0 0 j)
      have h₃ := norm_nonneg (tangAt q o (o + step 0 0 j))
      have h₄ := norm_nonneg (tangAt q o (o - step 0 0 j))
      nlinarith
    _ = _ := by norm_num

private theorem dispInner_bound (v w : Site 0 0) :
    |dispInner v w| ≤ 2 * √(sqNorm v) * √(sqNorm w) := by
  obtain ⟨hv₁, hv₂⟩ := coord_le_sqrt_sqNorm v
  obtain ⟨hw₁, hw₂⟩ := coord_le_sqrt_sqNorm w
  unfold dispInner
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hv₁ hw₁ (abs_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul hv₂ hw₂ (abs_nonneg _) (Real.sqrt_nonneg _)
  linarith

private theorem poly_average_le {n k : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    |(∑ g ∈ sym, ∏ j, inner ℝ (tangAt q o (o + sqMap g (r j).1))
      (tangAt q o (o + sqMap g (r j).2))) / sym.card| ≤ 1 := by
  by_cases h : 0 < sym.card
  · have hs : 0 < (sym.card : ℝ) := by exact_mod_cast h
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ sym, (1 : ℝ) := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact (mul_le_mul_of_nonneg_right (tangAt_norm_le _ _ _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using tangAt_norm_le q o (o + sqMap g (r j).2))
      _ = _ := by simp
  · simp [show sym.card = 0 by omega]

theorem polyTermOn_bound {n k : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    |polyTermOn sym r o q| ≤ 2 * displacementFactor r := by
  unfold polyTermOn
  refine (abs_sub _ _).trans ((add_le_add (poly_average_le sym r o q) le_rfl).trans ?_)
  split_ifs with h
  · subst k
    rw [Fin.sum_univ_one, abs_mul, abs_of_nonneg (unitSquare_le q o).1]
    have hunit := mul_le_mul_of_nonneg_left (unitSquare_le q o).2
      (abs_nonneg (dispInner (r 0).1 (r 0).2))
    rw [mul_one] at hunit
    have hh := dispInner_bound (r 0).1 (r 0).2
    rw [displacementFactor, Fin.prod_univ_one]
    nlinarith [Real.sqrt_nonneg (sqNorm (r 0).1), Real.sqrt_nonneg (sqNorm (r 0).2)]
  · simp only [abs_zero, add_zero]
    linarith [displacement_one_le r]

theorem displacement_cubed_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    displacementFactor r ^ 3 ≤ ∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2 := by
  rw [displacementFactor, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  rw [mul_pow]
  have h (v : Site 0 0) : (1 + √(sqNorm v)) ^ 3 ≤ polyWeight σ v := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  exact mul_le_mul (h _) (h _) (by positivity)
    ((by positivity : 0 ≤ (1 + √(sqNorm (r j).1)) ^ 3).trans (h _))

end SigmaModel.LocSiteSums
