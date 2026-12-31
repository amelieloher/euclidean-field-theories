module

public import SigmaModel.Proofs.Loc.LogDet.RateBounds
public import SigmaModel.Proofs.Loc.LogDet.ShapeSeries

/-! The uniform approximation of the two ends of the transverse sum (L3147-L3150). -/

public section

open Real Finset

namespace SigmaModel.LocLogDetStrip

private noncomputable def halfWeight (w : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 2 * (k + 1) < w then f k else if 2 * (k + 1) = w then f k / 2 else 0

private theorem halfWeight_support (w : ℕ) (f : ℕ → ℝ) {k : ℕ}
    (hk : k ∉ range (w - 1)) : halfWeight w f k = 0 := by
  have hk' := not_lt.mp (mt mem_range.mpr hk)
  unfold halfWeight
  split_ifs <;> first | rfl | omega

private theorem sum_halfWeight (w : ℕ) (f : ℕ → ℝ)
    (hs : ∀ k ∈ range (w - 1), f (w - 1 - 1 - k) = f k) :
    (∑ k ∈ range (w - 1), f k) = 2 * ∑' k, halfWeight w f k := by
  rw [tsum_eq_sum (s := range (w - 1)) (fun _ => halfWeight_support w f)]
  have hp (k : ℕ) (hk : k ∈ range (w - 1)) :
      f k = halfWeight w f k + halfWeight w f (w - 1 - 1 - k) := by
    have hk' := mem_range.mp hk
    simp only [halfWeight, hs k hk]
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl hp, sum_add_distrib, sum_range_reflect]
  ring

private noncomputable def errorWeight (l u : ℝ) (k : ℕ) : ℝ :=
  (3 * π ^ 3 * u + 4) / (1 - exp (-l)) *
    (((k : ℝ) + 1) ^ 3 * exp (-l * ((k : ℝ) + 1)))

private theorem errorWeight_summable {l : ℝ} (hl : 0 < l) (u : ℝ) :
    Summable (errorWeight l u) := by
  unfold errorWeight
  apply Summable.mul_left
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (summable_pow_mul_exp_neg_nat_mul 3 hl)

private theorem scaled_rate_bounds {l u : ℝ} {t w : ℕ} (hw : 0 < (w : ℝ))
    (h : LocAspect l u t w) {j : ℝ} (hj : 0 < j) (hjw : 2 * j ≤ w) :
    l * j ≤ (t : ℝ) * rate (j / w) ∧
    (t : ℝ) * rate (j / w) ≤ 2 * π * ((t : ℝ) / w) * j ∧
    2 * π * ((t : ℝ) / w) * j - (t : ℝ) * rate (j / w) ≤
      3 * π ^ 3 * u * j ^ 3 / (w : ℝ) ^ 2 := by
  have ht : 0 ≤ (t : ℝ) := by positivity
  obtain ⟨hl, hu, he⟩ := rate_bounds (s := j / w) ⟨by positivity,
    (div_le_iff₀ hw).2 (by linarith)⟩
  have heq : (t : ℝ) * (j / w) = ((t : ℝ) / w) * j := by ring
  constructor
  · calc
      l * j ≤ ((t : ℝ) / w) * j := mul_le_mul_of_nonneg_right h.1 hj.le
      _ ≤ (t : ℝ) * (2 * (j / w)) := by rw [← heq]; nlinarith [div_pos hj hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl ht
  constructor
  · calc
      _ ≤ (t : ℝ) * (2 * π * (j / w)) := mul_le_mul_of_nonneg_left hu ht
      _ = _ := by ring
  · calc
      _ = (t : ℝ) * (2 * π * (j / w) - rate (j / w)) := by ring
      _ ≤ (t : ℝ) * (3 * π ^ 3 * (j / w) ^ 3) := mul_le_mul_of_nonneg_left he ht
      _ = 3 * π ^ 3 * ((t : ℝ) / w) * j ^ 3 / (w : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact h.2

private theorem halfWeight_error {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {t w : ℕ} (hw : 0 < (w : ℝ)) (haspect : LocAspect l u t w) (k : ℕ) :
    |halfWeight w (fun i => correction ((t : ℝ) * rate ((↑i + 1) / w))) k -
      locShapeTerm ((t : ℝ) / w) k| ≤ errorWeight l u k / (w : ℝ) ^ 2 := by
  let j : ℝ := (k : ℝ) + 1
  let r : ℝ := (t : ℝ) / w
  let a := (t : ℝ) * rate (j / w)
  let b := 2 * π * r * j
  let c := l * j
  let d := 1 - exp (-l)
  let e := exp (-c) / d
  let A := 3 * π ^ 3 * u
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj : 1 ≤ j := by dsimp [j]; linarith
  have hc : 0 < c := mul_pos hl (zero_lt_one.trans_le hj)
  have hc₀ : l ≤ c := by dsimp [c]; nlinarith only [mul_nonneg hl.le (sub_nonneg.mpr hj)]
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hl))
  have hdenom : d ≤ 1 - exp (-c) := sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hc₀)) _
  have he : 0 ≤ e := by positivity
  have hu : 0 < u := hl.trans_le hlu
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound : exp (-c) / (1 - exp (-c)) ≤ e := by
    dsimp [e]
    gcongr
  have hr : l ≤ r := haspect.1
  have hcb : c ≤ b := by
    have hπ : 1 ≤ 2 * π := by
      have hp := sin_le (x := π / 2) (by positivity)
      rw [sin_pi_div_two] at hp
      linarith
    calc
      c ≤ r * j := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ (2 * π) * (r * j) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hπ (mul_nonneg (hl.le.trans hr) (zero_le_one.trans hj))
      _ = b := by unfold b; ring
  have hb : |correction b| ≤ e := (correction_abs_le hc hcb).trans hbound
  have hsmall (hk : 2 * (k + 1) ≤ w) :
      |correction a - correction b| ≤ e * (A * j ^ 3 / (w : ℝ) ^ 2) := by
    have hreal : 2 * j ≤ (w : ℝ) := by dsimp [j]; exact_mod_cast hk
    obtain ⟨hca, hab, herr⟩ := scaled_rate_bounds hw haspect (show 0 < j by positivity) hreal
    exact (correction_sub_le hc hca hab).trans (mul_le_mul hbound herr (sub_nonneg.mpr hab) he)
  have hlarge (hk : w ≤ 2 * (k + 1)) : |correction b| ≤ e * (4 * j ^ 3 / (w : ℝ) ^ 2) := by
    have hreal : (w : ℝ) ≤ 2 * j := by dsimp [j]; exact_mod_cast hk
    have hsq := pow_le_pow_left₀ hw.le hreal 2
    have hcube : j ^ 2 ≤ j ^ 3 := by
      nlinarith only [mul_nonneg (sq_nonneg j) (sub_nonneg.mpr hj)]
    refine hb.trans (le_mul_of_one_le_right he ((le_div_iff₀ (by positivity)).2 ?_))
    nlinarith only [hsq, hcube]
  have hterm : locShapeTerm r k = correction b := by
    unfold locShapeTerm correction b j
    push_cast
    rw [show -2 * π * ((k : ℝ) + 1) * r = -(2 * π * r * ((k : ℝ) + 1)) by ring]
  have htotal :
      errorWeight l u k / (w : ℝ) ^ 2 =
        e * (A * j ^ 3 / (w : ℝ) ^ 2) + e * (4 * j ^ 3 / (w : ℝ) ^ 2) := by
    unfold errorWeight e A d c j
    ring_nf
  rw [hterm, htotal]
  unfold halfWeight
  change |(if 2 * (k + 1) < w then correction a
    else if 2 * (k + 1) = w then correction a / 2 else 0) - correction b| ≤ _
  split_ifs with hk hk'
  · exact (hsmall hk.le).trans (le_add_of_nonneg_right (by positivity))
  · calc
      _ ≤ (|correction a - correction b| + |correction b|) / 2 := by
        rw [show correction a / 2 - correction b =
          ((correction a - correction b) + -correction b) / 2 by ring,
          abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        simpa only [abs_neg] using
          div_le_div_of_nonneg_right (abs_add_le (correction a - correction b) (-correction b))
            (show (0 : ℝ) ≤ 2 by norm_num)
      _ ≤ _ := by
        linarith [hsmall hk'.le, hlarge hk'.ge, abs_nonneg (correction a - correction b),
          abs_nonneg (correction b)]
  · rw [zero_sub, abs_neg]
    exact (hlarge (by omega)).trans (le_add_of_nonneg_left (by positivity))

theorem correction_sum_error {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ t w : ℕ, 0 < w → LocAspect l u t w →
      |2 * (∑ k ∈ range (w - 1), correction ((t : ℝ) * rate ((↑k + 1) / w))) -
        4 * ∑' k, locShapeTerm ((t : ℝ) / w) k| ≤ B / (w : ℝ) ^ 2 := by
  have hu := hl.trans_le hlu
  have hs := errorWeight_summable hl u
  have hE (k : ℕ) : 0 ≤ errorWeight l u k := by
    unfold errorWeight
    have := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hl))
    positivity
  have hsum : 0 ≤ ∑' k, errorWeight l u k := tsum_nonneg hE
  refine ⟨4 * (∑' k, errorWeight l u k) + 1, by linarith, ?_⟩
  intro t w hw ha
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  let f (k : ℕ) := correction ((t : ℝ) * rate ((↑k + 1) / w))
  have hsym (k : ℕ) (hk : k ∈ range (w - 1)) : f (w - 1 - 1 - k) = f k := by
    have hkr := mem_range.mp hk
    have h : w - 1 - 1 - k + (k + 1) + 1 = w := by omega
    have hR := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_add, Nat.cast_one] at hR
    have harg : ((↑(w - 1 - 1 - k) : ℝ) + 1) / w = 1 - ((↑k : ℝ) + 1) / w := by
      field_simp
      linarith
    simp only [f, harg, rate_reflect]
  have hsf : Summable (halfWeight w f) :=
    summable_of_ne_finset_zero (s := range (w - 1)) fun _ => halfWeight_support w f
  have hsh := LocShapeSeries.proof.1 _ (hl.trans_le ha.1)
  have hnorm := (hsf.sub hsh).norm
  have hpoint (k : ℕ) :
      ‖halfWeight w f k - locShapeTerm ((t : ℝ) / w) k‖ ≤ errorWeight l u k / (w : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact halfWeight_error hl hlu hwR ha k
  have hcomp := hnorm.tsum_le_tsum hpoint (hs.div_const _)
  have hbound := (norm_tsum_le_tsum_norm hnorm).trans hcomp
  rw [hsf.tsum_sub hsh, Real.norm_eq_abs, tsum_div_const] at hbound
  change |2 * (∑ k ∈ range (w - 1), f k) - 4 * ∑' k, locShapeTerm ((t : ℝ) / w) k| ≤ _
  rw [sum_halfWeight w f hsym, show 2 * (2 * ∑' k, halfWeight w f k) -
    4 * ∑' k, locShapeTerm ((t : ℝ) / w) k =
    4 * ((∑' k, halfWeight w f k) - ∑' k, locShapeTerm ((t : ℝ) / w) k) by ring,
    abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans (by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end SigmaModel.LocLogDetStrip