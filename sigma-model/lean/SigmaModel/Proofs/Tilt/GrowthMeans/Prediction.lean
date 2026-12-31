module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Weights
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Cal.CancelRecursion.Geometry

/-!
# The predictions near the coarse spin of their block, for TiltGrowthMeans, P2:L5469–5473

The row of the prediction matrix sums to one, so the coarse spin of the block may be
subtracted before the bound of the matrix is used. This gives the distance of a prediction from
the coarse spin of its block and, with the factor `1/L`, between neighbouring predictions, in
terms of the edge average of the coarse field. The normalisation is Lipschitz at lengths above
`3/4`.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open Compact Finset

variable {n : ℕ}

/-- The edge average of a coarse field at a coarse site. -/
@[expose] def tav {R : ℕ} [NeZero R] (α : ℝ) (V : Config (Site R R) n) (y : Site R R) : ℝ :=
  Grad.edgeAverage α (Bg.ambientConfig V) y

theorem tav_nonneg {R : ℕ} [NeZero R] (α : ℝ) (V : Config (Site R R) n) (y : Site R R) :
    0 ≤ tav α V y :=
  GradCoordinateMoments.edgeAverage_nonneg _ _ _

private theorem kernel_diff_sum {g : Grid} {a α S : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hαa : α ≤ a/4)
    (hS : ∀ y : g.Y, ∑ Y, Real.exp (-(a/2) * siteDist y Y) ≤ S)
    (V : Config g.Y n) (y : g.Y) (c : g.Y → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ Y, |c Y| ≤ M * Real.exp (-a * siteDist y Y)) (hc0 : ∑ Y, c Y = 0) :
    ‖∑ Y, c Y • (V Y : Amb n)‖ ≤ M * (4/a) * S * tav α V y := by
  have hsplit : ∑ Y, c Y • (V Y : Amb n) = ∑ Y, c Y • ((V Y : Amb n) - (V y : Amb n)) := by
    simp only [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, hc0, zero_smul, sub_zero]
  have ht := tav_nonneg α V y
  have hpt (Y : g.Y) : ‖c Y • ((V Y : Amb n) - (V y : Amb n))‖ ≤
      M * (4/a) * tav α V y * Real.exp (-(a/2) * siteDist y Y) := by
    set r : ℝ := (siteDist y Y : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h1 : ‖(V Y : Amb n) - (V y : Amb n)‖ ≤ r * (Real.exp (α * r) * tav α V y) :=
      GradCoordinateMoments.norm_sub_le_edgeAverage hα (Bg.ambientConfig V) y Y
    have h2 : r * (Real.exp (-a * r) * Real.exp (α * r)) ≤ (4/a) * Real.exp (-(a/2) * r) := by
      have h3 : a/4 * r ≤ Real.exp (a/4 * r) := by
        linarith [Real.add_one_le_exp (a/4 * r)]
      have h4 : r ≤ (4/a) * Real.exp (a/4 * r) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith
      have h5 : Real.exp (-a * r) * Real.exp (α * r) ≤ Real.exp (-(3*a/4) * r) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hαa hr0
        linarith
      refine (mul_le_mul h4 h5 (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hc Y) h1 (norm_nonneg _) (by positivity)).trans ?_
    rw [← hr]
    calc M * Real.exp (-a * r) * (r * (Real.exp (α * r) * tav α V y))
        = M * tav α V y * (r * (Real.exp (-a * r) * Real.exp (α * r))) := by ring
      _ ≤ M * tav α V y * ((4/a) * Real.exp (-(a/2) * r)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hM ht)
      _ = M * (4/a) * tav α V y * Real.exp (-(a/2) * r) := by ring
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun Y _ => hpt Y).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hS y)
    (mul_nonneg (mul_nonneg hM (by positivity)) ht)).trans (le_of_eq (by ring))

/-- The two bounds of the predictions, with a constant of the rate and the amplitude of the
prediction bound only. -/
theorem exists_predict_bounds {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ Kp : ℝ, 0 < Kp ∧ ∀ (g : Grid), g.Legal → ∀ (n : ℕ) (φ : ℝ → ℝ)
      (K : Matrix g.X g.X ℝ), g.PredictionBound φ K a B → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      ∀ (V : Config g.Y n) (α : ℝ), 0 ≤ α → α ≤ a/4 →
      (∀ x, ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ Kp * tav α V (g.index x)) ∧
      ∀ w w', siteDist w w' = 1 → ‖g.predict φ K V w' - g.predict φ K V w‖ ≤
        Kp / g.L * (tav α V (g.index w) + tav α V (g.index w')) := by
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum (a := a/2) (by positivity)
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  refine ⟨B * (4/a) * S, by positivity, fun g hg n φ K hP hrow V α hα hαa => ?_⟩
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hbound (x : g.X) (Y : g.Y) (μ : Fin 2) :
      |g.P φ K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y) ∧
      |g.P φ K (x + step g.fine g.fine μ) Y - g.P φ K x Y| ≤
        B / g.L * Real.exp (-a * siteDist (g.index x) Y) := by
    have h := hP x Y μ
    have h1 : 0 ≤ (g.L : ℝ) * |g.P φ K (x + step g.fine g.fine μ) Y - g.P φ K x Y| :=
      mul_nonneg hL.le (abs_nonneg _)
    refine ⟨(le_add_of_nonneg_right h1).trans h, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hstep (x : g.X) (μ : Fin 2) :
      ‖g.predict φ K V (x + step g.fine g.fine μ) - g.predict φ K V x‖ ≤
        B * (4/a) * S / g.L * tav α V (g.index x) := by
    have h : g.predict φ K V (x + step g.fine g.fine μ) - g.predict φ K V x =
        ∑ Y, (g.P φ K (x + step g.fine g.fine μ) Y - g.P φ K x Y) • (V Y : Amb n) := by
      simp only [Grid.predict, sub_smul, sum_sub_distrib]
    rw [h]
    refine (kernel_diff_sum ha hα hαa (hS g.coarse) V (g.index x) _ (M := B / g.L)
      (div_nonneg hB.le hL.le) (fun Y => (hbound x Y μ).2) ?_).trans (le_of_eq (by ring))
    rw [sum_sub_distrib, hrow, hrow, sub_self]
  refine ⟨fun x => ?_, fun w w' h => ?_⟩
  · -- the distance from the coarse spin of the block
    have h : g.predict φ K V x - (V (g.index x) : Amb n) =
        ∑ Y, (g.P φ K x Y - if Y = g.index x then 1 else 0) • (V Y : Amb n) := by
      simp only [Grid.predict, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul,
        sum_ite_eq', mem_univ, ite_true]
    rw [h]
    have hself : siteDist (g.index x) (g.index x) = 0 :=
      (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl
    have hc (Y : g.Y) : |g.P φ K x Y - if Y = g.index x then 1 else 0| ≤
        |g.P φ K x Y| + if Y = g.index x then 1 else 0 := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      split_ifs <;> simp
    -- the indicator does not contribute, since the difference of the spins vanishes there
    have h0 : ∑ Y, (g.P φ K x Y - if Y = g.index x then 1 else 0) • (V Y : Amb n) =
        ∑ Y, (g.P φ K x Y) • ((V Y : Amb n) - (V (g.index x) : Amb n)) := by
      simp only [smul_sub, sub_smul, sum_sub_distrib, ← sum_smul, hrow, one_smul, ite_smul,
        zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [h0]
    have h1 : ∑ Y, (g.P φ K x Y) • ((V Y : Amb n) - (V (g.index x) : Amb n)) =
        ∑ Y, (if Y = g.index x then 0 else g.P φ K x Y) •
          ((V Y : Amb n) - (V (g.index x) : Amb n)) := by
      refine sum_congr rfl fun Y _ => ?_
      split_ifs with h
      · rw [h, sub_self, smul_zero, smul_zero]
      · rfl
    have ht := tav_nonneg α V (g.index x)
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    have hpt (Y : g.Y) : ‖(if Y = g.index x then 0 else g.P φ K x Y) •
        ((V Y : Amb n) - (V (g.index x) : Amb n))‖ ≤
        B * (4/a) * tav α V (g.index x) * Real.exp (-(a/2) * siteDist (g.index x) Y) := by
      set r : ℝ := (siteDist (g.index x) Y : ℝ) with hr
      have hr0 : 0 ≤ r := Nat.cast_nonneg _
      have h2 : ‖(V Y : Amb n) - (V (g.index x) : Amb n)‖ ≤
          r * (Real.exp (α * r) * tav α V (g.index x)) :=
        GradCoordinateMoments.norm_sub_le_edgeAverage hα (Bg.ambientConfig V) (g.index x) Y
      have h3 : r * (Real.exp (-a * r) * Real.exp (α * r)) ≤
          (4/a) * Real.exp (-(a/2) * r) := by
        have h4 : r ≤ (4/a) * Real.exp (a/4 * r) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          linarith [Real.add_one_le_exp (a/4 * r)]
        have h5 : Real.exp (-a * r) * Real.exp (α * r) ≤ Real.exp (-(3*a/4) * r) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hαa hr0
          linarith
        refine (mul_le_mul h4 h5 (by positivity) (by positivity)).trans (le_of_eq ?_)
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have h6 : |if Y = g.index x then 0 else g.P φ K x Y| ≤ B * Real.exp (-a * r) := by
        split_ifs
        · rw [abs_zero]
          positivity
        · exact (hbound x Y 0).1
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul h6 h2 (norm_nonneg _) (by positivity)).trans ?_
      calc B * Real.exp (-a * r) * (r * (Real.exp (α * r) * tav α V (g.index x)))
          = B * tav α V (g.index x) * (r * (Real.exp (-a * r) * Real.exp (α * r))) := by ring
        _ ≤ B * tav α V (g.index x) * ((4/a) * Real.exp (-(a/2) * r)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hB.le ht)
        _ = B * (4/a) * tav α V (g.index x) * Real.exp (-(a/2) * r) := by ring
    refine (sum_le_sum fun Y _ => hpt Y).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hS g.coarse (g.index x))
      (mul_nonneg (mul_nonneg hB.le (by positivity)) ht)).trans (le_of_eq (by ring))
  · have hK : 0 ≤ B * (4/a) * S / g.L := by positivity
    have h1 := tav_nonneg α V (g.index w)
    have h2 := tav_nonneg α V (g.index w')
    obtain ⟨μ, h' | h'⟩ := CalCancelRecursion.step_of_dist_one h
    · rw [h']
      refine (hstep w μ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hK)
      exact tav_nonneg _ _ _
    · rw [h', norm_sub_rev]
      refine (hstep w' μ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) hK)
      exact tav_nonneg _ _ _

/-- The normalisation of two vectors of length at least `3/4`. -/
theorem norm_hat_sub_hat_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E}
    (hu : 3/4 ≤ ‖u‖) (hv : 3/4 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 3 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) hu
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv
  have h : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u‖⁻¹ * ‖u - v‖ := by
    have h2 : ‖u‖⁻¹ - ‖v‖⁻¹ = ‖u‖⁻¹ * (‖v‖ - ‖u‖) * ‖v‖⁻¹ := by
      field_simp
    rw [h2, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu0),
      abs_of_pos (inv_pos.mpr hv0), mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu0.le)
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm]
  have h3 : ‖u‖⁻¹ ≤ 4/3 := by
    rw [inv_le_comm₀ hu0 (by norm_num)]
    norm_num
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (u - v))
  linarith [norm_nonneg (u - v)]

/-- The normalisation of a vector against a unit vector. -/
theorem norm_hat_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E}
    (hu : u ≠ 0) (hv : ‖v‖ = 1) : ‖‖u‖⁻¹ • u - v‖ ≤ 2 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : ‖‖u‖⁻¹ • u - u‖ ≤ ‖u - v‖ := by
    have h2 : ‖u‖⁻¹ • u - u = (‖u‖⁻¹ - 1) • u := by rw [sub_smul, one_smul]
    have h3 : (‖u‖⁻¹ - 1) * ‖u‖ = 1 - ‖u‖ := by
      rw [sub_mul, inv_mul_cancel₀ hu0.ne', one_mul]
    rw [h2, norm_smul, Real.norm_eq_abs, ← abs_of_pos hu0, ← abs_mul, abs_of_pos hu0, h3, ← hv]
    refine (abs_norm_sub_norm_le v u).trans ?_
    rw [norm_sub_rev]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (‖u‖⁻¹ • u) u v
  linarith

end SigmaModel.TiltGrowthMeans
