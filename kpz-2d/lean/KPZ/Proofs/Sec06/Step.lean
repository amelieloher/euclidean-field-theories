module

public import KPZ.Statements.Sec06.Step

/-! Proposition 6.14. -/

public section
open scoped BigOperators
namespace KPZ

theorem sumInverseCouplingStepErrors : KPZ.SumInverseCouplingStepErrors.Stmt := by
  intro a θ C₀ c₀ c₁ ha hθ hC₀
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs : 0 < Real.log a / (2 * Real.pi) := div_pos (Real.log_pos ha) hπ
  set s := Real.log a / (2 * Real.pi) with hsdef
  have hp1 : 1 < a ^ θ := Real.one_lt_rpow ha hθ
  set p := a ^ θ with hpdef
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q := p⁻¹ with hqdef
  have hq0 : 0 < q := inv_pos.mpr hp0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp1
  let D := 1 + |c₀| + |c₁| + 3 * C₀
  have hD1 : 1 ≤ D := by
    have := abs_nonneg c₀; have := abs_nonneg c₁
    simp only [D]; linarith only [‹0 ≤ |c₀|›, ‹0 ≤ |c₁|›, hC₀]
  let M1 := 2 * Real.pi * |c₁| + 2 * Real.pi * C₀ * ((1 + s) / s + 1 / s)
  let M2 := 2 * Real.pi * C₀ * (2 / (1 - q))
  let M3 := 2 * Real.pi * C₀ * (2 * (p / (p - 1)))
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  have hM1 : 0 ≤ M1 := by simp only [M1]; positivity
  have hM2 : 0 ≤ M2 := by simp only [M2]; positivity
  have hM3 : 0 ≤ M3 := by simp only [M3]; positivity
  refine ⟨D⁻¹, 4 * Real.pi * M1 + M2 + M3 + 1, by positivity, by positivity, ?_⟩
  intro ε L b hε hεL g i j hij R u hbj huj hRL h
  have hL : 0 < L := hε.trans_le hεL
  -- denominators
  have hw (k : ℕ) : b - k * Real.log a / (2 * Real.pi) = b - k * s := by rw [hsdef]; ring
  have hwpos (k : ℕ) (hk : k ≤ j) : 0 < b - k * s := by
    have h1 : (k : ℝ) ≤ j := by exact_mod_cast hk
    have h2 : 0 < b - j * s := by rw [← hw]; exact hbj
    exact h2.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right h1 hs.le) b)
  have hu (k : ℕ) : u k = (b - k * s)⁻¹ := by simp only [u, hw]
  have hupos (k : ℕ) (hk : k ≤ j) : 0 < u k := by rw [hu]; exact inv_pos.mpr (hwpos k hk)
  have huinv (k : ℕ) : (u k)⁻¹ = b - k * s := by rw [hu, inv_inv]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have huj1 : u j ≤ 1 := huj.trans (inv_le_one_of_one_le₀ hD1)
  have humono (k : ℕ) (hk : k ≤ j) : u k ≤ u j := by
    rw [hu, hu]
    apply inv_anti₀ (hwpos j le_rfl)
    have h1 : (k : ℝ) ≤ j := by exact_mod_cast hk
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right h1 hs.le) b
  -- product identity
  have hprod (k : ℕ) (hk : k + 1 ≤ j) : s * (u k * u (k+1)) = u (k+1) - u k := by
    have h1 := hwpos k (by omega)
    have h2 := hwpos (k+1) hk
    rw [hu, hu]
    have e : b - ((k + 1 : ℕ) : ℝ) * s = (b - k * s) - s := by push_cast; ring
    rw [e] at h2 ⊢
    generalize b - (k : ℝ) * s = w at h1 h2 ⊢
    have h1' := h1.ne'
    have h2' := h2.ne'
    rw [inv_sub_inv h2' h1', ← mul_inv, div_eq_mul_inv]
    congr 1
    · ring
    · rw [mul_comm]
  let Q := fun k : ℕ => a ^ (-(k : ℝ) * θ)
  have hQ (k : ℕ) : Q k = q ^ k := by
    simp only [Q, hqdef, hpdef]
    rw [← Real.rpow_neg ha0.le, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    congr 1; ring
  let P := fun k : ℕ => (R k / L) ^ θ
  have hRpos (k : ℕ) : 0 < R k := by simp only [R]; positivity
  have hPs (k : ℕ) : P (k+1) = p * P k := by
    simp only [P, hpdef]
    rw [← Real.mul_rpow ha0.le (by have := hRpos k; positivity)]
    congr 1
    simp only [R]; ring
  have hPpos (k : ℕ) : 0 < P k := by
    have := hRpos k
    simp only [P]; positivity
  have hPj : P j ≤ 1 := Real.rpow_le_one (by have := hRpos j; positivity)
    ((div_le_one hL).mpr hRL) hθ.le
  have hQj : Q j ≤ 1 := by rw [hQ]; exact pow_le_one₀ hq0.le hq1.le
  let r := fun k : ℕ => (2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k
  have hr (k : ℕ) (hk : k ∈ Finset.Icc i j) : |r k| ≤ C₀ * (u k ^ 2 + Q k + P k) := (h k hk).2
  have hg (k : ℕ) (hk : k ∈ Finset.Icc i j) : 0 < g k := (h k hk).1
  -- step
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico i j) :
      |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log a| ≤
        M1 * (u (k+1) - u k) + M2 * (Q k - Q (k+1)) + M3 * (P (k+1) - P k) := by
    have hk' := Finset.mem_Ico.mp hk
    have m1 : k ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    have m2 : k + 1 ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have e : (g (k + 1))⁻¹ - (g k)⁻¹ + Real.log a =
        2 * Real.pi * (c₁ * (u (k+1) - u k) + r (k+1) - r k) := by
      have g1 := (hg k m1).ne'
      have g2 := (hg (k+1) m2).ne'
      have e1 : (g k)⁻¹ = 2 * Real.pi * (2 * Real.pi * g k)⁻¹ := by field_simp
      have e2 : (g (k+1))⁻¹ = 2 * Real.pi * (2 * Real.pi * g (k+1))⁻¹ := by field_simp
      have e3 : Real.log a = 2 * Real.pi * s := by rw [hsdef]; field_simp
      rw [e1, e2, e3]
      simp only [r, huinv]
      push_cast
      ring
    have hΔ : 0 < u (k+1) - u k := by
      rw [← hprod k (by omega)]
      have := hupos k (by omega); have := hupos (k+1) (by omega); positivity
    have a1 : |c₁ * (u (k+1) - u k) + r (k+1) - r k| ≤
        |c₁| * (u (k+1) - u k) + |r (k+1)| + |r k| := by
      calc _ ≤ |c₁ * (u (k+1) - u k) + r (k+1)| + |r k| := abs_sub _ _
        _ ≤ |c₁ * (u (k+1) - u k)| + |r (k+1)| + |r k| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos hΔ]
    have b0 : u k ^ 2 ≤ (1 / s) * (u (k+1) - u k) := by
      rw [← hprod k (by omega)]
      have h1 := hupos k (by omega)
      have h3 : u k ≤ u (k+1) := by linarith only [hΔ]
      have : (1 / s) * (s * (u k * u (k+1))) = u k * u (k+1) := by field_simp
      rw [this, pow_two]
      exact mul_le_mul_of_nonneg_left h3 h1.le
    have b1 : u (k+1) ^ 2 ≤ ((1 + s) / s) * (u (k+1) - u k) := by
      have h1 := hupos k (by omega)
      have h2 := hupos (k+1) (by omega)
      have h4 : u (k+1) ≤ 1 := (humono (k+1) (by omega)).trans huj1
      have h5 := hprod k (by omega)
      have h6 : u (k+1) ≤ (1 + s) * u k := by
        have : s * (u k * u (k+1)) ≤ s * (u k * 1) := by gcongr
        linarith only [this, h5]
      have : ((1 + s) / s) * (u (k+1) - u k) = (1 + s) * (u k * u (k+1)) := by
        rw [← h5]; field_simp
      rw [this, pow_two]
      calc u (k+1) * u (k+1) ≤ ((1 + s) * u k) * u (k+1) := mul_le_mul_of_nonneg_right h6 h2.le
        _ = _ := by ring
    have b2 : Q k + Q (k+1) ≤ (2 / (1 - q)) * (Q k - Q (k+1)) := by
      rw [hQ, hQ, pow_succ]
      have : (2 / (1 - q)) * (q ^ k - q ^ k * q) = 2 * q ^ k := by field_simp
      rw [this]
      have h1 := mul_le_mul_of_nonneg_left hq1.le (pow_pos hq0 k).le
      linarith only [h1]
    have b3 : P k + P (k+1) ≤ (2 * (p / (p - 1))) * (P (k+1) - P k) := by
      have h1 := hPpos k
      rw [hPs]
      have : (2 * (p / (p - 1))) * (p * P k - P k) = 2 * (p * P k) := by field_simp
      rw [this]
      have h2 := mul_le_mul_of_nonneg_right hp1.le h1.le
      linarith only [h2]
    rw [e, abs_mul, abs_of_pos hπ]
    have c1 := hr k m1
    have c2 := hr (k+1) m2
    calc 2 * Real.pi * |c₁ * (u (k+1) - u k) + r (k+1) - r k|
        ≤ 2 * Real.pi * (|c₁| * (u (k+1) - u k) + C₀ * (u (k+1) ^ 2 + Q (k+1) + P (k+1)) +
            C₀ * (u k ^ 2 + Q k + P k)) := by
          apply mul_le_mul_of_nonneg_left _ hπ.le
          linarith only [a1, c1, c2]
      _ = 2 * Real.pi * (|c₁| * (u (k+1) - u k)) + 2 * Real.pi * C₀ *
            (u (k+1) ^ 2 + u k ^ 2 + (Q k + Q (k+1)) + (P k + P (k+1))) := by ring
      _ ≤ 2 * Real.pi * (|c₁| * (u (k+1) - u k)) + 2 * Real.pi * C₀ *
            (((1 + s) / s) * (u (k+1) - u k) + (1 / s) * (u (k+1) - u k) +
              (2 / (1 - q)) * (Q k - Q (k+1)) +
              (2 * (p / (p - 1))) * (P (k+1) - P k)) := by
          gcongr
      _ = _ := by simp only [M1, M2, M3]; ring
  have hsum : ∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log a| ≤
      M1 * (u j - u i) + M2 * (Q i - Q j) + M3 * (P j - P i) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_Ico_sub u hij.le, Finset.sum_Ico_sub P hij.le]
    congr 2
    have : ∀ k, Q k - Q (k+1) = (fun k => -Q k) (k+1) - (fun k => -Q k) k := fun k => by ring
    simp_rw [this]
    rw [Finset.sum_Ico_sub (fun k => -Q k) hij.le]
    ring
  -- u_j ≤ 4π g_j
  have mj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
  have hgj := hg j mj
  have hujp := hupos j le_rfl
  have hgu : u j ≤ 4 * Real.pi * g j := by
    have h1 := (abs_le.mp (hr j mj)).2
    have h2 : u j ^ 2 ≤ 1 := pow_le_one₀ hujp.le huj1
    have h3 : D ≤ (u j)⁻¹ := by
      rw [le_inv_comm₀ hD0 hujp]; exact huj
    have h4 : C₀ * (u j ^ 2 + Q j + P j) ≤ C₀ * 3 := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      linarith only [h2, hQj, hPj]
    have h5 : c₁ * u j ≤ |c₁| := by
      calc c₁ * u j ≤ |c₁| * u j := mul_le_mul_of_nonneg_right (le_abs_self _) hujp.le
        _ ≤ |c₁| * 1 := mul_le_mul_of_nonneg_left huj1 (abs_nonneg _)
        _ = _ := mul_one _
    have h6 := le_abs_self c₀
    have h7 : (2 * Real.pi * g j)⁻¹ ≤ 2 * (u j)⁻¹ := by
      simp only [r] at h1
      simp only [D] at h3
      linarith only [h1, h3, h4, h5, h6]
    have h8 : 0 < 2 * Real.pi * g j := by positivity
    have h9 : u j / 2 ≤ 2 * Real.pi * g j := by
      have : (2 * (u j)⁻¹) = (u j / 2)⁻¹ := by field_simp
      rw [this] at h7
      exact (inv_le_inv₀ h8 (by positivity)).mp h7
    linarith only [h9]
  have hui := hupos i hij.le
  have hPi := hPpos i
  have hQjp : 0 < Q j := by rw [hQ]; positivity
  have hQip : 0 < Q i := by rw [hQ]; positivity
  have hPjp := hPpos j
  change _ ≤ (4 * Real.pi * M1 + M2 + M3 + 1) * (g j + Q i + P j)
  calc _ ≤ M1 * (u j - u i) + M2 * (Q i - Q j) + M3 * (P j - P i) := hsum
    _ ≤ M1 * (4 * Real.pi * g j) + M2 * Q i + M3 * P j := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left ((sub_le_self _ hui.le).trans hgu) hM1)
          (mul_le_mul_of_nonneg_left (sub_le_self _ hQjp.le) hM2))
        (mul_le_mul_of_nonneg_left (sub_le_self _ hPi.le) hM3)
    _ ≤ _ := by
      have hB : 0 ≤ 4 * Real.pi * M1 := by positivity
      linarith only [mul_nonneg hB hQip.le, mul_nonneg hB hPjp.le, mul_nonneg hM2 hgj.le,
        mul_nonneg hM2 hPjp.le, mul_nonneg hM3 hgj.le, mul_nonneg hM3 hQip.le,
        hgj.le, hQip.le, hPjp.le]

end KPZ
