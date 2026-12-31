module

public import SigmaModel.Statements.Obs.Energy

/-! Uniform choices of the side and scale parameters in EnergyLower (L1294–L1297). -/

public section

namespace SigmaModel.ObsEnergyLower

theorem side_constants {c₀ d B K C Cmask : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      B * K / ℓ ≤ √c₀ / 8 ∧ (B * K / ℓ) * √c₀ ≤ d / 4 ∧
      B * K / ℓ * (B * Cmask + B) + K * B * C / ℓ ≤ d / 2 := by
  let R := max 2 (max (8 * B * K / √c₀)
    (max (4 * B * K * √c₀ / d) (2 * B * K * (B * Cmask + B + C) / d)))
  obtain ⟨L, hL⟩ := exists_nat_ge R
  have hL₂ : 2 ≤ L := by
    have h := (le_max_left _ _).trans hL
    exact_mod_cast h
  refine ⟨L, hL₂, fun ℓ hℓ => ?_⟩
  have hL' : R ≤ (ℓ : ℝ) := hL.trans (by exact_mod_cast hℓ)
  have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have h₁ : 8 * B * K / √c₀ ≤ (ℓ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right 2 _).trans hL')
  have h₂ : 4 * B * K * √c₀ / d ≤ (ℓ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hL'))
  have h₃ : 2 * B * K * (B * Cmask + B + C) / d ≤ (ℓ : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hL'))
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hℓ₀ (by norm_num)]
    linarith [(div_le_iff₀ hs).mp h₁]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hℓ₀ (by norm_num)]
    linarith [(div_le_iff₀ hd).mp h₂]
  · rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hℓ₀ (by norm_num)]
    nlinarith only [(div_le_iff₀ hd).mp h₃]

/-- The nested integer cutoff loses at most a factor two when the range is large. -/
theorem cut_floor (M : ℕ) (hM : 2000000 ≤ (M : ℝ)) :
    (M : ℝ) / 2000000 ≤ cutRange M := by
  have hm : 2000000 ≤ M := by exact_mod_cast hM
  have he : cutRange M = M / 1000000 := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    norm_num
  have hn : M ≤ 2000000 * cutRange M := by
    rw [he]
    omega
  have hh : (M : ℝ) ≤ 2000000 * (cutRange M : ℝ) := by exact_mod_cast hn
  linarith

theorem scale_constants {c R t E : ℝ} (hc : 0 < c) (hR : 0 < R) (ht : 0 < t)
    (hE : 0 ≤ E) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (M : ℕ) (u : ℝ), 0 < u → θ⁻¹ ≤ M →
      (M : ℝ) ^ 2 * u ≤ θ → Real.exp (-θ * M) ≤ θ * u → Real.log (2 / u) ≤ θ * M →
      (ℓ : ℝ) + 1 ≤ M ∧ R * Real.log (2 / u) + 1 ≤ M ∧
      E * (M : ℝ) ^ 2 * (u * Real.exp (-(c / ℓ) * cutRange M) + u ^ 3) ≤
      t / 2 * u ^ 2 := by
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hqrate : 0 ≤ 4000000 * (ℓ : ℝ) / c := by positivity
  have hqerror : 0 ≤ 4 * E / t := by positivity
  let Q : ℝ := 1 + 2000000 + (ℓ + 1) + 2 * R + 4000000 * ℓ / c + 4 * E / t
  have hq₁ : 1 ≤ Q := by dsimp [Q]; linarith [hqrate, hqerror]
  have hq : 0 < Q := by linarith
  let θ := Q⁻¹
  have hθ : 0 < θ := inv_pos.mpr hq
  refine ⟨θ, hθ, fun M u hu hM huM htail hlog => ?_⟩
  have hθ₁ : θ ≤ 1 := inv_le_one_of_one_le₀ hq₁
  have hM' : Q ≤ (M : ℝ) := by simpa [θ] using hM
  have hbig : 2000000 ≤ (M : ℝ) := by
    dsimp [Q] at hM'
    linarith [hqrate, hqerror]
  have hside : (ℓ : ℝ) + 1 ≤ M := by
    dsimp [Q] at hM'
    linarith [hqrate, hqerror]
  have hRθ : R * θ ≤ 1 / 2 := by
    have hh : 2 * R ≤ Q := by dsimp [Q]; linarith [hqrate, hqerror]
    dsimp [θ]
    rw [← div_eq_mul_inv, div_le_iff₀ hq]
    linarith
  have hradius : R * Real.log (2 / u) + 1 ≤ M := by
    have h₁ := mul_le_mul_of_nonneg_left hlog hR.le
    have h₂ := mul_le_mul_of_nonneg_right hRθ (Nat.cast_nonneg (α := ℝ) M)
    linarith
  have hrate : 2 * θ ≤ c / (2000000 * ℓ) := by
    have hh : 4000000 * ℓ / c ≤ Q := by dsimp [Q]; linarith [hqerror]
    have hh' := (div_le_iff₀ hc).mp hh
    dsimp [θ]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hq (by positivity)]
    nlinarith only [hh']
  have hcut := mul_le_mul_of_nonneg_left (cut_floor M hbig)
    (show 0 ≤ c / (ℓ : ℝ) by positivity)
  have hrateM := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) M)
  have hτ : Real.exp (-(c / ℓ) * cutRange M) ≤ u ^ 2 := by
    calc
      _ ≤ Real.exp (-θ * M + -θ * M) := by
        apply Real.exp_le_exp.mpr
        have he : c / (ℓ : ℝ) * ((M : ℝ) / 2000000) =
            c / (2000000 * ℓ) * M := by ring
        rw [he] at hcut
        nlinarith only [hcut, hrateM]
      _ = Real.exp (-θ * M) ^ 2 := by rw [Real.exp_add, pow_two]
      _ ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) htail 2
      _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left hu.le hθ₁) 2
  have hEθ : 2 * E * θ ≤ t / 2 := by
    have hh : 4 * E / t ≤ Q := by dsimp [Q]; linarith [hqrate]
    have hh' := (div_le_iff₀ ht).mp hh
    dsimp [θ]
    rw [← div_eq_mul_inv, div_le_iff₀ hq]
    linarith
  refine ⟨hside, hradius, ?_⟩
  calc
    _ ≤ E * (M : ℝ) ^ 2 * (u * u ^ 2 + u ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hτ hu.le) _)
        (by positivity)
    _ = 2 * E * ((M : ℝ) ^ 2 * u) * u ^ 2 := by ring
    _ ≤ 2 * E * θ * u ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huM (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hEθ (sq_nonneg _)

end SigmaModel.ObsEnergyLower

