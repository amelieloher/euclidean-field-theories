module

public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Proofs.Loc.PinLower.Covariance
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure

/-! Uniform tangent box scales for LocPinLower (L3157, L3170–L3173). -/

public section

open Filter Finset

namespace SigmaModel.LocPin

noncomputable def boxRadius (b : ℝ) : ℝ := Real.log b ^ 2 / Real.sqrt b

theorem boxRadius_sq {b : ℝ} (hb : 0 < b) :
    boxRadius b ^ 2 = Real.log b ^ 4 / b := by
  unfold boxRadius
  rw [div_pow, Real.sq_sqrt hb.le, ← pow_mul]

theorem boxRadius_fourth {b : ℝ} (hb : 0 < b) :
    boxRadius b ^ 4 = Real.log b ^ 8 / b ^ 2 := by
  rw [show boxRadius b ^ 4 = (boxRadius b ^ 2) ^ 2 by ring, boxRadius_sq hb, div_pow,
    ← pow_mul]

theorem eventually_pin_scales (n : ℕ) (P D : ℝ) (hP : 1000 ≤ P) :
    ∀ᶠ b : ℝ in atTop, 2 ≤ b ∧ 1 ≤ Real.log b ∧
      4 * (n : ℝ) * boxRadius b ≤ 1 / 2 ∧
      ∀ (s : StepScales n) (i : ℕ), s.P = P → s.D = D → s.InRange i b →
        0 < s.u i ∧ 4 * (n : ℝ) * boxRadius b ≤ s.u i ∧ s.δ i ≤ 4 / b ^ 2 := by
  let c : ℝ := (4 * (n : ℝ) + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ∀ᶠ b : ℝ in atTop, 4 * (n : ℝ) * boxRadius b ≤ 1 / 2 := by
    filter_upwards [Tools.eventually_log_rpow_le 2 (a := 1/2) (ε := c / 2)
      (by norm_num) (by positivity), eventually_gt_atTop (0 : ℝ)] with b h hb
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
    have h' : boxRadius b ≤ c / 2 := by
      unfold boxRadius
      apply (div_le_iff₀ (Real.sqrt_pos_of_pos hb)).mpr
      rwa [Real.sqrt_eq_rpow]
    calc
      _ ≤ 4 * (n : ℝ) * (c / 2) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ _ := by dsimp [c]; field_simp; linarith
  have hδ : ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ Real.log h ^ D ≤ h := by
    filter_upwards [Tools.eventually_log_rpow_le D (a := 1) (ε := 1)
      (by norm_num) (by norm_num), eventually_ge_atTop (1 : ℝ)] with h hh h1
    exact ⟨h1, by simpa using hh⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.mp hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall, Tools.eventually_scales D hc hP, eventually_ge_atTop (2 * h₀)] with b hb hlog hs ht hh
  refine ⟨hb, hlog, hs, ?_⟩
  intro s i hP' hD' hr
  obtain ⟨_, _, _, _, _, _, hu, _, _, _, _, _, _, _, hchord⟩ := ht s i hP' hD' hr
  refine ⟨hu, ?_, ?_⟩
  · have hrad : boxRadius b ≤ (Real.sqrt b)⁻¹ * Real.log b ^ 8 := by
      unfold boxRadius
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by norm_num)) (by positivity)
    have hm : 4 * (n : ℝ) * c / 2 ≤ 1 := by dsimp [c]; field_simp; linarith
    calc
      _ ≤ 4 * (n : ℝ) * ((Real.sqrt b)⁻¹ * Real.log b ^ 8) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      _ ≤ 4 * (n : ℝ) * (c * s.u i / 2) := mul_le_mul_of_nonneg_left hchord (by positivity)
      _ = (4 * (n : ℝ) * c / 2) * s.u i := by ring
      _ ≤ _ := mul_le_of_le_one_left hu.le hm
  · let h := s.h i
    have hge : h₀ ≤ h := by linarith [hr.2]
    obtain ⟨h1, hlogh⟩ := hh₀ h hge
    have h' : 0 < h := by linarith
    change Real.log h ^ s.D / h ^ 3 ≤ _
    rw [hD']
    calc
      _ ≤ h / h ^ 3 := div_le_div_of_nonneg_right hlogh (by positivity)
      _ = 4 / (2 * h) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr; exact hr.2

theorem polynomial_scale {b v : ℝ} (hb : 1 ≤ b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * (4 * v ^ 2) ^ p.2) ≤
      104 * b * v ^ 4 + 8 * v ^ 2 := by
  have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv hv1
  have hv6 : v ^ 6 ≤ v ^ 4 := pow_le_pow_of_le_one hv hv1 (by norm_num)
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  norm_num [polyOrders]
  nlinarith only [mul_le_mul_of_nonneg_left hv6 hb',
    mul_le_mul_of_nonneg_right hb (show 0 ≤ v ^ 4 by positivity),
    mul_le_mul_of_nonneg_right hinv (sq_nonneg v)]

theorem pin_poly_bound {n : ℕ} {b : ℝ} (hb : 2 ≤ b) (hl : 1 ≤ Real.log b)
    (hv : 4 * (n : ℝ) * boxRadius b ≤ 1) :
    let v := 4 * (n : ℝ) * boxRadius b
    (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * (4 * v ^ 2) ^ p.2) ≤
      (104 * (4 * (n : ℝ)) ^ 4 + 8 * (4 * (n : ℝ)) ^ 2) * b⁻¹ * Real.log b ^ 8 := by
  intro v
  have hb' : 0 < b := by linarith
  have hv0 : 0 ≤ v := by dsimp [v, boxRadius]; positivity
  apply (polynomial_scale (by linarith) hv0 hv).trans
  dsimp only [v]
  rw [mul_pow, boxRadius_fourth hb', mul_pow (4 * (n : ℝ)) (boxRadius b), boxRadius_sq hb']
  have hh : Real.log b ^ 4 ≤ Real.log b ^ 8 := pow_le_pow_right₀ hl (by norm_num)
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * (4 * (n : ℝ)) ^ 2 / b by positivity)
  calc
    _ = 104 * (4 * (n : ℝ)) ^ 4 * b⁻¹ * Real.log b ^ 8 +
        8 * (4 * (n : ℝ)) ^ 2 / b * Real.log b ^ 4 := by field_simp
    _ ≤ _ := by rw [add_mul, add_mul]; simp only [div_eq_mul_inv] at h ⊢; linarith

theorem side_box_bounds {b : ℝ} {t w : ℕ} (hb : 0 < b) (hl : 1 ≤ Real.log b)
    (hside : (max t w : ℝ) ≤ Real.sqrt b * Real.log b ^ (-12 : ℤ)) :
    (t : ℝ) ≤ Real.sqrt b ∧ (w : ℝ) ≤ Real.sqrt b ∧ (t : ℝ) * w ≤ b := by
  have hp : Real.log b ^ (-12 : ℤ) ≤ 1 := by
    rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have h := hside.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hp)
  have ht : (t : ℝ) ≤ Real.sqrt b := (le_max_left (t : ℝ) (w : ℝ)).trans h
  have hw : (w : ℝ) ≤ Real.sqrt b := (le_max_right (t : ℝ) (w : ℝ)).trans h
  exact ⟨ht, hw, (mul_le_mul ht hw (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (by rw [← sq, Real.sq_sqrt hb.le])⟩

theorem eventually_pin_tail (n : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ b : ℝ in atTop, ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ w →
      2 ≤ b → 1 ≤ Real.log b → (w : ℝ) ≤ Real.sqrt b → (t : ℝ) * w ≤ b →
      2 * (Fintype.card (GaussianCoordinates.TangentIndex
          (DriftTorus.FreeSites (0 : Site t w)) n) : ℝ) *
      Real.exp (-(boxRadius b ^ 2) / (2 * (b⁻¹ * (K * Real.log (2 * w))))) ≤ b⁻¹ := by
  let c := (4 * K)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [Tools.eventually_rpow_mul_exp_log_le_inv hc
    (show 0 < 2 * ((n : ℝ) + 1) by positivity) 1 1 (p := 3) (by decide)] with b h t w _ _
      hw hb hl hws ha
  have hb' : 0 < b := by linarith
  have hw' : (0 : ℝ) < w := by exact_mod_cast NeZero.pos w
  have hlog : Real.log (2 * (w : ℝ)) ≤ 2 * Real.log b := by
    have hwb : (w : ℝ) ≤ b := hws.trans (Real.sqrt_le_iff.mpr ⟨hb'.le, by nlinarith⟩)
    rw [Real.log_mul (by norm_num) hw'.ne']
    linarith [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hb,
      Real.log_le_log hw' hwb]
  have hlogpos : 0 < Real.log (2 * (w : ℝ)) :=
    Real.log_pos (by exact_mod_cast show 1 < 2 * w by omega)
  have hlpos : 0 < Real.log b := by linarith
  have hden : 0 < 2 * (b⁻¹ * (K * Real.log (2 * (w : ℝ)))) := by positivity
  have he : c * Real.log b ^ 3 ≤ boxRadius b ^ 2 / (2 * (b⁻¹ * (K * Real.log (2 * w)))) := by
    rw [boxRadius_sq hb', le_div_iff₀ hden]
    dsimp [c]
    have h₂ := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ Real.log b ^ 3 / (2 * b) by positivity)
    convert h₂ using 1 <;> (field_simp <;> norm_num)
  have hcard : (Fintype.card (GaussianCoordinates.TangentIndex
      (DriftTorus.FreeSites (0 : Site t w)) n) : ℝ) ≤ ((n : ℝ) + 1) * b := by
    have hcard' : (Fintype.card (DriftTorus.FreeSites (0 : Site t w)) : ℝ) ≤ (t : ℝ) * w := by
      rw [← Bg.TorusGreenLemmas.site_card]
      exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hn : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show n - 1 ≤ n + 1 by omega)
    calc
      _ ≤ b * ((n : ℝ) + 1) :=
        mul_le_mul (hcard'.trans ha) hn (Nat.cast_nonneg _) hb'.le
      _ = _ := mul_comm _ _
  calc
    _ ≤ 2 * (((n : ℝ) + 1) * b) * Real.exp (-c * Real.log b ^ 3) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hcard (by norm_num))
        (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      simpa [Real.rpow_neg hb'.le, mul_assoc] using h

end SigmaModel.LocPin
