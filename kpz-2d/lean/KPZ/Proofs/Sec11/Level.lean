module

public import KPZ.Statements.Sec11.Level

/-! # Choice of the level
Compare the negative logarithm with the envelope in Lemma 11.9 of the paper. -/

namespace KPZ

public theorem exists_level_of_quadratic_lower_exponential_upper_holds :
    exists_level_of_quadratic_lower_exponential_upper.Stmt := by
  intro c hc _hc₁
  refine ⟨max 2 (max (8 / c ^ 2) (4 * Real.log (1 / c) / c)), le_max_left .., ?_⟩
  intro ζ p hζ hζ₁ hp b hb
  have hb₂ : 2 ≤ b := (le_max_left ..).trans hb
  have hb₀ : 0 < b := by linarith
  have hbc : 8 ≤ b * c ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hc)).mp
      ((le_max_left ..).trans ((le_max_right ..).trans hb))
  have hblog : 4 * Real.log (1 / c) ≤ b * c :=
    (div_le_iff₀ hc).mp ((le_max_right ..).trans ((le_max_right ..).trans hb))
  let φ (u : ℝ) := -Real.log (p u)
  let g (u : ℝ) := min (u ^ 4) (b ^ 7 * Real.sqrt u)
  have hg (u : ℝ) (hu : 0 < u) : 0 < g u := by
    exact lt_min (pow_pos hu _) (mul_pos (pow_pos hb₀ _) (Real.sqrt_pos.2 hu))
  have hlo (u : ℝ) (hu : b / 2 ≤ u) : c / 2 * u ≤ φ u := by
    have hu₁ : 1 ≤ u := by linarith
    have h := Real.log_le_log (hp u hu₁).1.1 (hp u hu₁).2.2
    rw [div_eq_mul_inv, Real.log_mul (Real.exp_ne_zero _) (inv_ne_zero hc.ne'),
      Real.log_exp, ← one_div] at h
    change _ ≤ -Real.log (p u)
    nlinarith only [h, hblog, mul_nonneg hc.le (show 0 ≤ u - b / 2 by linarith)]
  have hhi (u : ℝ) (hu : 1 ≤ u) : φ u ≤ u ^ 2 / c := by
    have h := Real.log_le_log (Real.exp_pos _) (hp u hu).2.1
    rw [Real.log_exp] at h
    change -Real.log (p u) ≤ _
    rw [neg_div] at h
    linarith
  let q (u : ℝ) := φ u / g u
  have small (u d : ℝ) (hu : b / 2 ≤ u) (hud : u ≤ d) :
      c / 2 / d ^ 3 ≤ q u := by
    have hu₀ : 0 < u := by linarith
    have hd : 0 < d := hu₀.trans_le hud
    calc
      c / 2 / d ^ 3 ≤ c / 2 / u ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hu₀ _) (by gcongr)
      _ = (c / 2 * u) / u ^ 4 := by field_simp
      _ ≤ φ u / u ^ 4 := div_le_div_of_nonneg_right (hlo u hu) (by positivity)
      _ ≤ q u := div_le_div_of_nonneg_left
        ((by positivity : 0 ≤ c / 2 * u).trans (hlo u hu)) (hg u hu₀) (min_le_left ..)
  have large (u d : ℝ) (hu : b / 2 ≤ u) (hd : 0 < d) (hdu : d ^ 2 ≤ u) :
      (c / 2 * d) / b ^ 7 ≤ q u := by
    have hu₀ : 0 < u := by linarith
    have hs := Real.sqrt_pos.2 hu₀
    calc
      (c / 2 * d) / b ^ 7 ≤ (c / 2 * Real.sqrt u) / b ^ 7 := by
        gcongr
        exact Real.le_sqrt_of_sq_le hdu
      _ = (c / 2 * u) / (b ^ 7 * Real.sqrt u) := by
        field_simp
        nlinarith only [Real.sq_sqrt hu₀.le]
      _ ≤ φ u / (b ^ 7 * Real.sqrt u) :=
        div_le_div_of_nonneg_right (hlo u hu) (by positivity)
      _ ≤ q u := div_le_div_of_nonneg_left
        ((by positivity : 0 ≤ c / 2 * u).trans (hlo u hu)) (hg u hu₀) (min_le_right ..)
  let S := q '' Set.Ici (b / 2)
  have hpivot : b / 2 ≤ b ^ 2 := by nlinarith
  have hmem : q (b ^ 2) ∈ S := ⟨b ^ 2, hpivot, rfl⟩
  have hfloor (x : ℝ) (hx : x ∈ S) : c / 2 / b ^ 6 ≤ x := by
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases hub : u ≤ b ^ 2
    · convert small u (b ^ 2) hu hub using 1
      ring
    · have h := large u b hu hb₀ (le_of_not_ge hub)
      convert h using 1
      field_simp
  have hS : BddBelow S := ⟨_, hfloor⟩
  let ε := sInf S
  have hε : 0 < ε := (by positivity : 0 < c / 2 / b ^ 6).trans_le
    (le_csInf ⟨_, hmem⟩ hfloor)
  obtain ⟨_, ⟨z, hz, rfl⟩, hnear⟩ :=
    exists_lt_of_csInf_lt ⟨_, hmem⟩ (show ε < (1 + ζ / 16) * ε by nlinarith)
  have hz₀ : 0 < z := by change b / 2 ≤ z at hz; linarith
  have hpiv : q (b ^ 2) ≤ 1 / (c * b ^ 4) := by
    have h := hhi (b ^ 2) (by nlinarith)
    unfold q g
    rw [Real.sqrt_sq hb₀.le, show b ^ 7 * b = (b ^ 2) ^ 4 by ring, min_self]
    apply (div_le_iff₀ (by positivity)).mpr
    convert h using 1
    field_simp
  have hup : q z < 2 / (c * b ^ 4) := calc
    q z < (1 + ζ / 16) * ε := hnear
    _ ≤ 2 * (1 / (c * b ^ 4)) :=
      mul_le_mul (by linarith) ((csInf_le hS hmem).trans hpiv) hε.le (by norm_num)
    _ = _ := by ring
  have hout : 2 / (c * b ^ 4) ≤ c / 2 / b ^ 3 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      2 * b ^ 3 ≤ (b * c ^ 2 / 2) * b ^ 3 := by gcongr; linarith
      _ = c / 2 * (c * b ^ 4) := by ring
  have hzb : b ≤ z := le_of_not_gt fun h =>
    (hup.trans_le hout).not_ge (small z b hz h.le)
  have hz8 : z ≤ b ^ 8 := le_of_not_gt fun h => by
    have hh := large z (b ^ 4) hz (pow_pos hb₀ _) (by convert h.le using 1; ring)
    have heq : c / 2 * b ^ 4 / b ^ 7 = c / 2 / b ^ 3 := by field_simp
    exact (hup.trans_le hout).not_ge (heq ▸ hh)
  have hnear' : φ z ≤ (1 + ζ / 16) * (ε * g z) := by
    have h := (div_lt_iff₀ (hg z hz₀)).mp hnear
    linarith only [h]
  have transfer (a k m : ℝ) (ha : b / 2 ≤ a * z)
      (hgrow : m * g z ≤ g (a * z)) (hk : 0 ≤ k)
      (hm : k * (1 + ζ / 16) ≤ m) : p (a * z) ≤ p z ^ k := by
    have haz : 0 < a * z := by linarith
    have hl := (le_div_iff₀ (hg _ haz)).mp (csInf_le hS (show q (a * z) ∈ S from
      ⟨a * z, ha, rfl⟩))
    have hφ : k * φ z ≤ φ (a * z) := calc
      k * φ z ≤ k * ((1 + ζ / 16) * (ε * g z)) :=
        mul_le_mul_of_nonneg_left hnear' hk
      _ = (k * (1 + ζ / 16)) * (ε * g z) := by ring
      _ ≤ m * (ε * g z) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = ε * (m * g z) := by ring
      _ ≤ ε * g (a * z) := mul_le_mul_of_nonneg_left hgrow hε.le
      _ ≤ φ (a * z) := hl
    have hpa := (hp (a * z) (by linarith)).1.1
    have hpz := (hp z (by linarith)).1.1
    apply (Real.log_le_log_iff hpa (Real.rpow_pos_of_pos hpz _)).1
    rw [Real.log_rpow hpz]
    change k * (-Real.log (p z)) ≤ -Real.log (p (a * z)) at hφ
    linarith
  have grow (a m : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m)
      (h₁ : m ≤ a ^ 4) (h₂ : m ≤ Real.sqrt a) : m * g z ≤ g (a * z) := by
    unfold g
    rw [Real.sqrt_mul ha, mul_pow]
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) hm).trans
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
    · calc
        m * min (z ^ 4) (b ^ 7 * Real.sqrt z) ≤ m * (b ^ 7 * Real.sqrt z) :=
          mul_le_mul_of_nonneg_left (min_le_right ..) hm
        _ ≤ Real.sqrt a * (b ^ 7 * Real.sqrt z) :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := by ring
  refine ⟨z, ⟨hzb, hz8⟩, ?_, ?_⟩
  · apply transfer (49 / 50) (3 / 4) (9 / 10)
    · linarith
    · exact grow (49 / 50) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
        (Real.le_sqrt_of_sq_le (by norm_num))
    · norm_num
    · linarith
  · let m := (1 + ζ / 8) * (1 + ζ / 16)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    apply transfer (1 + ζ / 2) (1 + ζ / 8) m
    · nlinarith only [hzb, hb₀, mul_nonneg hζ.le hz₀.le]
    · apply grow _ _ (by positivity) hm
      · have h : m ≤ 1 + ζ / 2 := by
          dsimp [m]
          nlinarith only [hζ, mul_nonneg hζ.le (show 0 ≤ 1 - ζ by linarith)]
        exact h.trans (le_self_pow₀ (by linarith) (by decide))
      · apply Real.le_sqrt_of_sq_le
        dsimp [m]
        have h₁ : 0 ≤ ζ * (1 - ζ) := mul_nonneg hζ.le (by linarith)
        have h₂ : 0 ≤ ζ ^ 2 * (1 - ζ) := mul_nonneg (sq_nonneg _) (by linarith)
        have h₃ : 0 ≤ ζ ^ 3 * (1 - ζ) := mul_nonneg (by positivity) (by linarith)
        nlinarith only [hζ, h₁, h₂, h₃]
    · positivity
    · rfl

end KPZ
