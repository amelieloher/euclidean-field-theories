module

public import KPZ.Statements.Sec11.Limit

/-! Transforming the window gain estimate into the original units for Lemma 11.14. -/

open Set

namespace KPZ.Confinement

/-- A spatial growth weight with exponent at most one is bounded by the
linear weight in units of `n`. -/
public theorem spatial_weight_le {n w a : ℝ} (hn : 1 ≤ n) (hw : 0 ≤ w)
    (ha₀ : 0 ≤ a) (ha : a ≤ 1) :
    (1 + w) ^ a ≤ n ^ (a - 1) * (n + w) := by
  have hnw : 0 < n + w := by linarith
  calc
    _ ≤ (n + w) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha₀
    _ = (n + w) ^ (a - 1) * (n + w) := by
      rw [← Real.rpow_add_one hnw.ne']
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (sub_nonpos.mpr ha)) hnw.le

private theorem rescale_gain {n q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (Z : Landscape × LimitHeight) {s t : ℝ} (hst : s < t) (y x : Plane) :
    q * landscapeGain (rescaleLimit n q hn Z).1 s t hst y x =
      landscapeGain Z.1 (n * s) (n * t) (mul_lt_mul_of_pos_left hst hn)
        (Real.sqrt (n * q) • y) (Real.sqrt (n * q) • x) := by
  have hd : 0 < t - s := sub_pos.mpr hst
  have hr : 0 ≤ Real.sqrt (n * q) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (mul_nonneg hn.le hq.le)
  unfold landscapeGain
  have hv : landscapeValue (rescaleLimit n q hn Z).1 s t hst y x =
      q⁻¹ * landscapeValue Z.1 (n * s) (n * t) (mul_lt_mul_of_pos_left hst hn)
        (Real.sqrt (n * q) • y) (Real.sqrt (n * q) • x) := rfl
  rw [hv, mul_add, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  congr 1
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr, mul_pow, hsq, ← mul_sub]
  field_simp [hn.ne', hd.ne']

/-- Undo the scaling in the `[-2,1]` window and use the gain and size
bounds to get the spatially linear bound at duration `n`. -/
public theorem gain_le_linear {n q Cq δ cStar α U k : ℝ} (hn : 1 ≤ n)
    (hq : 0 < q) (hnq : 1 ≤ n * q) (hqu : q ≤ Cq * n ^ cStar) (hCq : 0 ≤ Cq)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hc : cStar ≤ 1 / 2)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) (hU : 0 ≤ U) (hUn : U ≤ n ^ (1 / 50 : ℝ))
    (Z : Landscape × LimitHeight)
    (hwindow : ∀ (s t : ℝ) (hst : s < t), s ∈ Icc (-2 : ℝ) 1 → t ∈ Icc (-2 : ℝ) 1 →
      ∀ y x : Plane, |landscapeGain (rescaleLimit n q (zero_lt_one.trans_le hn) Z).1 s t hst y x| ≤
        U * (t - s) ^ (δ / 2) * (1 + ‖y‖ + ‖x‖) ^ α)
    {s t : ℝ} (hst : s < t) (hs : -2 * n ≤ s) (ht : t ≤ n)
    (y x : Plane) (hx : ‖x‖ ≤ k) :
    |landscapeGain Z.1 s t hst y x| ≤
      (2 * Cq * (1 + k)) * n ^ (-2 / 25 : ℝ) * (n + ‖y‖) := by
  have hn₀ := zero_lt_one.trans_le hn
  let R := Real.sqrt (n * q)
  have hR : 0 < R := Real.sqrt_pos.2 (mul_pos hn₀ hq)
  have hR₁ : 1 ≤ R := by simpa [R] using Real.sqrt_le_sqrt hnq
  have hk : 0 ≤ k := (norm_nonneg x).trans hx
  have hs' : s / n ∈ Icc (-2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hn₀).2 hs, (div_le_iff₀ hn₀).2 (by linarith only [hst, ht])⟩
  have ht' : t / n ∈ Icc (-2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hn₀).2 (by linarith only [hs, hst]),
      (div_le_iff₀ hn₀).2 (by simpa only [one_mul] using ht)⟩
  have hst' := div_lt_div_of_pos_right hst hn₀
  have hscale := rescale_gain hn₀ hq Z hst' (R⁻¹ • y) (R⁻¹ • x)
  have hscaled :
      |landscapeGain Z.1 s t hst y x| ≤
        q * (U * (t / n - s / n) ^ (δ / 2) * (1 + ‖R⁻¹ • y‖ + ‖R⁻¹ • x‖) ^ α) := by
    have he := congrArg abs hscale
    change |q * landscapeGain (rescaleLimit n q hn₀ Z).1 _ _ _ _ _| =
      |landscapeGain Z.1 (n * (s / n)) (n * (t / n)) _ (R • R⁻¹ • y) (R • R⁻¹ • x)| at he
    simp only [abs_mul, abs_of_pos hq, mul_div_cancel₀ _ hn₀.ne', smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul] at he
    rw [← he]
    exact mul_le_mul_of_nonneg_left (hwindow _ _ hst' hs' ht' _ _) hq.le
  have htime : (t / n - s / n) ^ (δ / 2) ≤ 2 := by
    calc
      _ ≤ (3 : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hst'.le) (by linarith only [ht'.2, hs'.1]) (by positivity)
      _ ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr (by norm_num)
  have hnorm (v : Plane) : ‖R⁻¹ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR₁)
  have hspace : (1 + ‖R⁻¹ • y‖ + ‖R⁻¹ • x‖) ^ α ≤ (1 + k) * (1 + ‖y‖) ^ α := by
    calc
      _ ≤ ((1 + k) * (1 + ‖y‖)) ^ α := by
        apply Real.rpow_le_rpow (by positivity) _ hα
        nlinarith only [hnorm y, hnorm x, hx, mul_nonneg hk (norm_nonneg y)]
      _ = (1 + k) ^ α * (1 + ‖y‖) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (1 + k) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = _ := Real.rpow_one _
  have hexp : n ^ cStar * n ^ (1 / 50 : ℝ) * n ^ (α - 1) ≤ n ^ (-2 / 25 : ℝ) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ ≤ q * (U * (t / n - s / n) ^ (δ / 2) * (1 + ‖R⁻¹ • y‖ + ‖R⁻¹ • x‖) ^ α) := hscaled
    _ ≤ (Cq * n ^ cStar) * (n ^ (1 / 50 : ℝ) * 2 * ((1 + k) * (1 + ‖y‖) ^ α)) := by gcongr
    _ ≤ (Cq * n ^ cStar) *
        (n ^ (1 / 50 : ℝ) * 2 * ((1 + k) * (n ^ (α - 1) * (n + ‖y‖)))) := by
      gcongr
      exact spatial_weight_le hn (norm_nonneg _) hα (by linarith)
    _ = (2 * Cq * (1 + k)) * (n ^ cStar * n ^ (1 / 50 : ℝ) * n ^ (α - 1)) * (n + ‖y‖) := by ring
    _ ≤ _ := by gcongr

end KPZ.Confinement
