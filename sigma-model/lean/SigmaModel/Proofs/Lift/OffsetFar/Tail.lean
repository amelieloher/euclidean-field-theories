module

public import SigmaModel.Defs.Lift.Moments
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Loc.Far.Moment

/-! LiftOffsetFar. The period-independent weighted far-offset sum of L4108–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Classical Tools MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {G : Type} [AddCommGroup G]

/-- The radius of the tuple is the maximum quotient distance of its entries. -/
@[expose] def radius (T : Periods G) {h : ℕ} (z : Fin h → G) : ℝ :=
  ((Finset.univ.sup fun j => (T.dist 0 (z j)).toNNReal : ℝ≥0) : ℝ)

theorem radius_nonneg (T : Periods G) {h : ℕ} (z : Fin h → G) :
    0 ≤ radius T z := NNReal.coe_nonneg _

theorem le_radius (T : Periods G) {h : ℕ} (z : Fin h → G) (j : Fin h) :
    T.dist 0 (z j) ≤ radius T z := by
  unfold radius
  rw [← Real.coe_toNNReal _ (dist_nonneg _ _ _)]
  exact_mod_cast Finset.le_sup (f := fun j => (T.dist 0 (z j)).toNNReal) (Finset.mem_univ j)

theorem radius_attained (T : Periods G) {h : ℕ} (z : Fin h → G) (hh : 0 < h) :
    ∃ j, T.dist 0 (z j) = radius T z := by
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, by simp⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne (fun j => (T.dist 0 (z j)).toNNReal)
  refine ⟨j, ?_⟩
  unfold radius
  rw [hj, Real.coe_toNNReal _ (dist_nonneg _ _ _)]

theorem offsetRadius_eq (X : TorusChain) (i : ℕ) {h : ℕ} (z : Fin h → X.Grp (i + 1)) :
    X.liftOffsetRadius i z = radius (X.per (i + 1)) z := rfl

private theorem product_weight_le (T : Periods G) {h : ℕ} (z : Fin h → G)
    {u : ℝ} (hu : 1 ≤ u) (m : ℕ) (hR : radius T z ≤ u ^ m) :
    (1 + radius T z) ^ 2 * ∏ j, (1 + (T.graphDist 0 (z j) : ℝ)) ^ 3 ≤
      4 * 27 ^ h * u ^ (m * (3 * h + 2)) := by
  have hu' : 1 ≤ u ^ m := one_le_pow₀ hu
  have h1 : 1 + radius T z ≤ 2 * u ^ m := by linarith
  have h2 (j : Fin h) : 1 + (T.graphDist 0 (z j) : ℝ) ≤ 3 * u ^ m := by
    have hd := graphDist_le_two_dist T 0 (z j)
    linarith [le_radius T z j]
  calc
    _ ≤ (2 * u ^ m) ^ 2 * ∏ j : Fin h, (3 * u ^ m) ^ 3 := by
      gcongr
      · linarith [radius_nonneg T z]
      · exact h2 j
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
      rw [show (m * (3 * h + 2)) = m * 2 + m * 3 * h by ring, pow_add,
        pow_mul (3 : ℝ) 3 h]
      norm_num
      ring

private theorem scalar_tail (h D E : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G]
      (T : Periods G) (z : Fin h → G) (b : ℝ), 1 ≤ b →
      b ^ (D + 3) < radius T z →
      (1 + radius T z) ^ 2 * (b ^ E * Real.exp (-c * radius T z / b ^ D)) ≤
        C * b ^ (-a) * ∏ j, (1 + (T.graphDist 0 (z j) : ℝ)) ^ (-3 : ℝ) := by
  let N := E + ⌈a⌉₊ + (D + 1) * (3 * h + 2)
  let C := 4 * 27 ^ h * (N.factorial : ℝ) * (1 / c) ^ N
  refine ⟨C, by positivity, ?_⟩
  intro G _ T z b hb hfar
  let R := radius T z
  let u := R / b ^ D
  have hb' : 0 < b := by linarith
  have hu : b ≤ u := by
    apply (le_div_iff₀ (pow_pos hb' _)).2
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hb (by omega)).trans hfar.le
  have hu₁ : 1 ≤ u := hb.trans hu
  have hR : R ≤ u ^ (D + 1) := by
    calc
      R = u * b ^ D := by dsimp [u]; field_simp
      _ ≤ u * u ^ D := by gcongr
      _ = _ := by rw [pow_succ']
  have hba : b ^ a ≤ u ^ ⌈a⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hu ha.le).trans
      (Real.rpow_le_rpow_of_exponent_le hu₁ (Nat.le_ceil _))
  let w : Fin h → ℝ := fun j => 1 + (T.graphDist 0 (z j) : ℝ)
  have hw (j : Fin h) : 0 < w j := by dsimp [w]; positivity
  let W := ∏ j, w j ^ 3
  have hW : 0 < W := Finset.prod_pos fun j _ => pow_pos (hw j) _
  have hprod := product_weight_le T z hu₁ (D + 1) hR
  change (1 + R) ^ 2 * W ≤ _ at hprod
  have hpow : b ^ E * b ^ a * ((1 + R) ^ 2 * W) ≤ 4 * 27 ^ h * u ^ N := by
    calc
      _ ≤ u ^ E * u ^ ⌈a⌉₊ * (4 * 27 ^ h * u ^ ((D + 1) * (3 * h + 2))) := by
        gcongr
      _ = _ := by dsimp [N]; simp only [pow_add]; ring
  have hexp : u ^ N * Real.exp (-(c * u)) ≤ (N.factorial : ℝ) * (1 / c) ^ N := by
    have H := Real.pow_div_factorial_le_exp (c * u) (by positivity) N
    rw [div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ)), mul_pow] at H
    have H' := (le_div_iff₀ (pow_pos hc N)).2 (by linarith only [H] :
      u ^ N * c ^ N ≤ Real.exp (c * u) * N.factorial)
    have H'' := mul_le_mul_of_nonneg_right H' (Real.exp_nonneg (-(c * u)))
    rw [div_mul_eq_mul_div, mul_right_comm (Real.exp (c * u)) _,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, div_eq_mul_inv,
      ← inv_pow] at H''
    simpa [one_div] using H''
  have hmain := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-(c * u)))
  have he : -c * R / b ^ D = -(c * u) := by dsimp [u]; ring
  have hneg : (∏ j, w j ^ (-3 : ℝ)) = W⁻¹ := by
    simp only [Real.rpow_neg (hw _).le, Real.rpow_natCast, show (3 : ℝ) = (3 : ℕ) by norm_num]
    simp [W]
  change (1 + R) ^ 2 * (b ^ E * Real.exp (-c * R / b ^ D)) ≤ C * b ^ (-a) *
    (∏ j, w j ^ (-3 : ℝ))
  rw [he, hneg, Real.rpow_neg hb'.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hW]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hb' a)).2
  calc
    _ = b ^ E * b ^ a * ((1 + R) ^ 2 * W) * Real.exp (-(c * u)) := by ring
    _ ≤ (4 * 27 ^ h * u ^ N) * Real.exp (-(c * u)) := hmain
    _ = (4 * 27 ^ h) * (u ^ N * Real.exp (-(c * u))) := by ring
    _ ≤ (4 * 27 ^ h) * ((N.factorial : ℝ) * (1 / c) ^ N) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C := by dsimp [C]; ring

/-- Uniform weighted sum of any exponential majorant on the far offset region. -/
theorem weighted_tail (h D E : ℕ) (a c K : ℝ) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) :
    ∃ W : ℝ, 0 < W ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (T : Periods G) (b : ℝ), 1 ≤ b →
      ∀ f : (Fin h → G) → ℝ≥0∞,
        (∀ z, b ^ (D + 3) < radius T z →
          f z ≤ ENNReal.ofReal (K * b ^ E * Real.exp (-c * radius T z / b ^ D))) →
        ∑ z ∈ Finset.univ.filter (fun z => b ^ (D + 3) < radius T z),
          ENNReal.ofReal ((1 + radius T z) ^ 2) * f z ≤ ENNReal.ofReal (W * b ^ (-a)) := by
  obtain ⟨C, hC, htail⟩ := scalar_tail h D E a c ha hc
  let A := 1 + 4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-2 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨K * C * A ^ h, by positivity, ?_⟩
  intro G _ _ T b hb f hf
  let w (x : G) := (1 + (T.graphDist 0 x : ℝ)) ^ (-3 : ℝ)
  have hw (x : G) : 0 ≤ w x := by dsimp [w]; positivity
  have hmass : ∑ x, w x ≤ A := by
    have h := (sum_poly_graphDist (show (-3 : ℝ) < -2 by norm_num) T 0).2
    simp only [tsum_fintype, show (-3 : ℝ) + 1 = -2 by norm_num] at h
    dsimp [A, w]
    linarith
  have hsum : ∑ z : Fin h → G, ∏ j, w (z j) ≤ A ^ h := by
    calc
      _ = ∏ j : Fin h, ∑ x : G, w x := by
        simpa using Finset.sum_prod_piFinset (ι := Fin h) (Finset.univ : Finset G)
          (fun _ x => w x)
      _ ≤ ∏ _ : Fin h, A := by gcongr
      _ = _ := by simp
  let S := Finset.univ.filter (fun z : Fin h → G => b ^ (D + 3) < radius T z)
  have hb' : 0 < b := by linarith
  have hbnd (z : Fin h → G) (hz : z ∈ S) :
      ENNReal.ofReal ((1 + radius T z) ^ 2) * f z ≤
        ENNReal.ofReal ((K * C * b ^ (-a)) * ∏ j, w (z j)) := by
    have hfar := (Finset.mem_filter.mp hz).2
    refine le_trans (b := ENNReal.ofReal ((1 + radius T z) ^ 2) *
      ENNReal.ofReal (K * b ^ E * Real.exp (-c * radius T z / b ^ D))) ?_ ?_
    · gcongr
      exact hf z hfar
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = K * ((1 + radius T z) ^ 2 * (b ^ E *
          Real.exp (-c * radius T z / b ^ D))) := by ring
      _ ≤ K * (C * b ^ (-a) * ∏ j, w (z j)) :=
        mul_le_mul_of_nonneg_left (htail T z b hb hfar) hK.le
      _ = _ := by ring
  calc
    _ ≤ ∑ z ∈ S, ENNReal.ofReal ((K * C * b ^ (-a)) * ∏ j, w (z j)) :=
      Finset.sum_le_sum hbnd
    _ ≤ ∑ z : Fin h → G, ENNReal.ofReal ((K * C * b ^ (-a)) * ∏ j, w (z j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = ENNReal.ofReal ((K * C * b ^ (-a)) * ∑ z : Fin h → G, ∏ j, w (z j)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro z _
      positivity
    _ ≤ ENNReal.ofReal ((K * C * b ^ (-a)) * A ^ h) := by gcongr
    _ = _ := by ring_nf

end
end SigmaModel.LiftOffsetFar
