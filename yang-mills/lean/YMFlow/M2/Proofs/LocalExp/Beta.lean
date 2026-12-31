module

public import YMFlow.M2.Proofs.LocalExp.Tilde
public import YMFlow.M2.Proofs.LocalExp.Assemble
public import YMFlow.M2.Proofs.LocalExp.Levels

/-!
# p.local, Step 3 (12:352): `s'`, `ϱ'` against `s̃_i(s)`, `ϱ̃_i(s)`

With `x = β_m⁻¹`, `s = x^{1/2}`, `w_i = β_{m+i}⁻¹` and `z_i(x) = x u_i(x)`, l.betaexp (i) gives
`|u_i(x) - 1| ≤ 1/4` and l.betaexp (ii) gives `|w_i - z_i(x)| ≤ D_i = C(1+i)β_m^{-n-2}`. Then
`s' = w_i^{1/2}` and `s̃_i(s) = z_i(x)^{1/2}` differ by at most `2D_i/x^{1/2}`, and
`ϱ' = (w_{i+1}/w_i)^{1/2}`, `ϱ̃_i(s) = (u_{i+1}(x)/u_i(x))^{1/2}` by at most `8(D_i+D_{i+1})/x`.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ}

/-- `|√X - √Y| ≤ |X - Y|/√Y`. -/
theorem abs_sqrt_sub_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) :
    |Real.sqrt X - Real.sqrt Y| ≤ |X - Y| / Real.sqrt Y := by
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  have hsX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hs : 0 < Real.sqrt X + Real.sqrt Y := by linarith
  have e : X - Y = (Real.sqrt X - Real.sqrt Y) * (Real.sqrt X + Real.sqrt Y) := by
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hY.le
    nlinarith
  rw [le_div_iff₀ hsY, e, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- The ratio of two numbers near `u₁`, `u₀` (both within `1/4` of one) against `u₁/u₀`. -/
theorem ratio_close {a₀ a₁ u₀ u₁ e₀ e₁ : ℝ} (hu₀ : |u₀ - 1| ≤ 1 / 4) (hu₁ : |u₁ - 1| ≤ 1 / 4)
    (h₀ : |a₀ - u₀| ≤ e₀) (h₁ : |a₁ - u₁| ≤ e₁) (he₀ : e₀ ≤ 1 / 4) :
    |a₁ / a₀ - u₁ / u₀| ≤ 4 * (e₀ + e₁) := by
  obtain ⟨p₀, q₀⟩ := abs_le.1 hu₀
  obtain ⟨p₁, q₁⟩ := abs_le.1 hu₁
  obtain ⟨r₀, s₀⟩ := abs_le.1 h₀
  obtain ⟨r₁, s₁⟩ := abs_le.1 h₁
  have ha₀ : 1 / 2 ≤ a₀ := by linarith
  have hd : 0 < a₀ * u₀ := mul_pos (by linarith) (by linarith)
  rw [div_sub_div _ _ (by linarith) (by linarith), abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have e₁0 : 0 ≤ e₁ := (abs_nonneg _).trans h₁
  have e₀0 : 0 ≤ e₀ := (abs_nonneg _).trans h₀
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha₀ (show 0 ≤ u₀ by linarith)]

/-- `|u_i(x) - 1| ≤ 1/4` on the real points of the disc of l.betaexp (i). -/
theorem uR_near_one (a : ℕ → ℕ → ℝ) (m n i : ℕ) {c x : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hx : 0 ≤ x) (hxc : x ≤ c / (1 + (i : ℝ))) : |uR a m n i x - 1| ≤ 1 / 4 := by
  have hz : ‖(x : ℂ)‖ ≤ c / (1 + (i : ℝ)) := by rw [Complex.norm_real, Real.norm_of_nonneg hx]; exact hxc
  have h := norm_uC_sub_one a m n i _ (hb _ hz)
  rwa [uC_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h

/-- `s'` against `s̃_i(s)`: with `x > 0`, `|w - z_i(x)| ≤ D`, `|w|^{1/2}` and `s̃_i(x^{1/2})` differ by at
most `2D/x^{1/2}`. -/
theorem s_close (a : ℕ → ℕ → ℝ) (m n i : ℕ) {c x w D : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hx : 0 < x) (hxc : x ≤ c / (1 + (i : ℝ))) (hw : 0 ≤ w) (hD : |w - zflow a m n i x| ≤ D) :
    |Real.sqrt w - sTilde a m n i (Real.sqrt x)| ≤ 2 * D / Real.sqrt x := by
  have hu := uR_near_one a m n i hb hx.le hxc
  have hu0 : 3 / 4 ≤ uR a m n i x := by linarith [(abs_le.1 hu).1]
  have hy : 0 < x * uR a m n i x := mul_pos hx (by linarith)
  have hst : sTilde a m n i (Real.sqrt x) = Real.sqrt (x * uR a m n i x) := by
    rw [sTilde_eq, Real.sq_sqrt hx.le, Real.sqrt_mul hx.le]
  rw [hst]
  refine (abs_sqrt_sub_le hw hy).trans ?_
  rw [← zflow_eq] at hy ⊢
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  -- `√(z_i(x)) ≥ √x / 2`
  have hlow : Real.sqrt x / 2 ≤ Real.sqrt (zflow a m n i x) := by
    rw [zflow_eq, Real.sqrt_mul hx.le]
    have : (1 / 2 : ℝ) ≤ Real.sqrt (uR a m n i x) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hy) hsx]
  nlinarith

/-- `ϱ'` against `ϱ̃_i(s)`: with `|w_k - z_{i+k}(x)| ≤ D_k` (`k = 0, 1`) and `D₀ ≤ x/4`,
`(w₁/w₀)^{1/2}` and `ϱ̃_i(x^{1/2})` differ by at most `8(D₀+D₁)/x`. -/
theorem rho_close (a : ℕ → ℕ → ℝ) (m n i : ℕ) {c x w₀ w₁ D₀ D₁ : ℝ}
    (hb₀ : ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hb₁ : ∀ z : ℂ, ‖z‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) → ‖zflowC a m n (i + 1) z - z‖ ≤ ‖z‖ / 4)
    (hx : 0 < x) (hxc : x ≤ c / (1 + ((i + 1 : ℕ) : ℝ))) (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    (hD₀ : |w₀ - zflow a m n i x| ≤ D₀) (hD₁ : |w₁ - zflow a m n (i + 1) x| ≤ D₁)
    (hsm : D₀ ≤ x / 4) :
    |Real.sqrt (w₁ / w₀) - rhoTilde a m n i (Real.sqrt x)| ≤ 8 * (D₀ + D₁) / x := by
  have hc0 : c / (1 + ((i + 1 : ℕ) : ℝ)) ≤ c / (1 + (i : ℝ)) := by
    have : 0 ≤ c := by
      by_contra h
      have : c / (1 + ((i + 1 : ℕ) : ℝ)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    push_cast; gcongr; linarith
  have hu₀ := uR_near_one a m n i hb₀ hx.le (hxc.trans hc0)
  have hu₁ := uR_near_one a m n (i + 1) hb₁ hx.le hxc
  rw [rhoTilde_eq, Real.sq_sqrt hx.le]
  have hx' : x ≠ 0 := hx.ne'
  -- the relative errors
  have hr : ∀ {w y D : ℝ}, |w - x * y| ≤ D → |w / x - y| ≤ D / x := fun {w y D} h => by
    rw [show w / x - y = (w - x * y) / x by field_simp, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right h hx.le
  rw [zflow_eq] at hD₀ hD₁
  have hR := ratio_close hu₀ hu₁ (hr hD₀) (hr hD₁) (by rw [div_le_iff₀ hx]; linarith)
  have hq : w₁ / w₀ = (w₁ / x) / (w₀ / x) := by field_simp
  have hp₀ : 3 / 4 ≤ uR a m n i x := by linarith [(abs_le.1 hu₀).1]
  have hY : (1 / 4 : ℝ) ≤ uR a m n (i + 1) x / uR a m n i x := by
    rw [le_div_iff₀ (by linarith)]; linarith [(abs_le.1 hu₁).1, (abs_le.1 hu₀).2]
  have hsY : (1 / 2 : ℝ) ≤ Real.sqrt (uR a m n (i + 1) x / uR a m n i x) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hY
  refine (abs_sqrt_sub_le (div_nonneg hw₁ hw₀.le) (by linarith)).trans ?_
  rw [hq]
  have hD : 0 ≤ D₀ / x + D₁ / x := by
    have := (abs_nonneg _).trans (hr hD₀); have := (abs_nonneg _).trans (hr hD₁); linarith
  rw [div_le_iff₀ (by linarith)]
  calc _ ≤ 4 * (D₀ / x + D₁ / x) := hR
    _ ≤ 4 * (D₀ / x + D₁ / x) * (2 * Real.sqrt (uR a m n (i + 1) x / uR a m n i x)) := by
        nlinarith
    _ = 8 * (D₀ + D₁) / x * Real.sqrt (uR a m n (i + 1) x / uR a m n i x) := by ring

/-- `y^{-1/2} = (y⁻¹)^{1/2}`. -/
theorem rpow_neg_half {y : ℝ} (hy : 0 ≤ y) : y ^ (-(1 / 2 : ℝ)) = Real.sqrt y⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.inv_rpow hy, Real.rpow_neg hy]

/-- **Step 3 (12:352), the replacement of `(s', ϱ')`**: from l.betaexp (i) (the bound on the disc) and
(ii) (the bound on `β_{m+i}⁻¹`), at a level `m` with `β_m ≥ C`, `i + 1 ≤ β_m^{1/2}`, `U_{m+i+1}` defined,
`β_m⁻¹ ≤ c/(2+i)` and `C(1+i)β_m^{-n-2} ≤ β_m⁻¹/4`:
`|s' - s̃_i(s)| ≤ 2C(1+i)β_m^{-n-3/2}` and `|ϱ' - ϱ̃_i(s)| ≤ 8C(3+2i)β_m^{-n-1}`, `s = β_m^{-1/2}`. -/
theorem beta_close {K : Construction N ε} (n : ℕ) (a : ℕ → ℕ → ℝ) {c C : ℝ}
    (hI : ∀ m i : ℕ, ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hII : ∀ (F : Flow K) (m i : ℕ), C ≤ F.βs m → (i : ℝ) ≤ Real.sqrt (F.βs m) → F.Def (m + i) →
      |(F.βs (m + i))⁻¹ - zflow a m n i (F.βs m)⁻¹| ≤ C * (1 + (i : ℝ)) * F.βs m ^ (-((n : ℝ) + 2)))
    (Fl : Flow K) (m i : ℕ) (hC : C ≤ Fl.βs m) (hi : ((i + 1 : ℕ) : ℝ) ≤ Real.sqrt (Fl.βs m))
    (hdef : Fl.Def (m + (i + 1))) (hxc : (Fl.βs m)⁻¹ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)))
    (hsm : C * (1 + (i : ℝ)) * Fl.βs m ^ (-((n : ℝ) + 2)) ≤ (Fl.βs m)⁻¹ / 4) :
    |Fl.βs (m + i) ^ (-(1 / 2 : ℝ)) - sTilde a m n i (Fl.βs m ^ (-(1 / 2 : ℝ)))| ≤
        2 * C * (1 + (i : ℝ)) * Fl.βs m ^ (-((n : ℝ) + 3 / 2)) ∧
      |Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))) - rhoTilde a m n i (Fl.βs m ^ (-(1 / 2 : ℝ)))| ≤
        8 * C * (3 + 2 * (i : ℝ)) * Fl.βs m ^ (-((n : ℝ) + 1)) := by
  have hdi : Fl.Def (m + i) := def_mono Fl hdef (by omega)
  have hd0 : Fl.Def m := def_mono Fl hdef (by omega)
  have hβ : 0 < Fl.βs m := by linarith [three_halves_le K Fl m hd0]
  have hβ0 : 0 < Fl.βs (m + i) := by linarith [three_halves_le K Fl _ hdi]
  have hβ1 : 0 < Fl.βs (m + (i + 1)) := by linarith [three_halves_le K Fl _ hdef]
  have hx : 0 < (Fl.βs m)⁻¹ := inv_pos.2 hβ
  have hc0 : c / (1 + ((i + 1 : ℕ) : ℝ)) ≤ c / (1 + (i : ℝ)) := by
    have : 0 ≤ c := by
      by_contra h
      have : c / (1 + ((i + 1 : ℕ) : ℝ)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    push_cast; gcongr; linarith
  have hi' : (i : ℝ) ≤ Real.sqrt (Fl.βs m) := le_trans (by push_cast; linarith) hi
  have hD₀ := hII Fl m i hC hi' hdi
  have hD₁ := hII Fl m (i + 1) hC hi hdef
  set P := Fl.βs m ^ (-((n : ℝ) + 2)) with hP
  have hsq : Real.sqrt (Fl.βs m)⁻¹ = Fl.βs m ^ (-(1 / 2 : ℝ)) := (rpow_neg_half hβ.le).symm
  constructor
  · rw [rpow_neg_half hβ0.le, rpow_neg_half hβ.le]
    refine (s_close a m n i (hI m i) hx (hxc.trans hc0) (inv_nonneg.2 hβ0.le) hD₀).trans
      (le_of_eq ?_)
    rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hβ.le, neg_neg, hP]
    have : Fl.βs m ^ (-((n : ℝ) + 2)) * Fl.βs m ^ (1 / 2 : ℝ) = Fl.βs m ^ (-((n : ℝ) + 3 / 2)) := by
      rw [← Real.rpow_add hβ]; ring_nf
    linear_combination (2 * C * (1 + (i : ℝ))) * this
  · rw [rpow_neg_half hβ.le, show Fl.βs (m + i) / Fl.βs (m + (i + 1)) =
        (Fl.βs (m + (i + 1)))⁻¹ / (Fl.βs (m + i))⁻¹ by rw [inv_div_inv]]
    refine (rho_close a m n i (hI m i) (hI m (i + 1)) hx hxc (inv_pos.2 hβ0)
      (inv_nonneg.2 hβ1.le) hD₀ hD₁ hsm).trans (le_of_eq ?_)
    rw [div_eq_mul_inv, inv_inv, hP]
    have : Fl.βs m ^ (-((n : ℝ) + 2)) * Fl.βs m = Fl.βs m ^ (-((n : ℝ) + 1)) := by
      rw [← Real.rpow_add_one hβ.ne']; ring_nf
    push_cast
    linear_combination (8 * C * (3 + 2 * (i : ℝ))) * this

end YMFlow.M2.Proofs.LocalExp
