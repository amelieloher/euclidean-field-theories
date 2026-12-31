module

public import KPZ.Proofs.Sec11.Window.AllGains

/-! # Localization of maximizing cut points using the window gain bound -/

open Filter Set
open scoped Topology

namespace KPZ.WindowProof

/-- The window gain bound with both powers replaced by upper bounds. -/
public theorem coarse_gain {L : Landscape} {a d α β U : ℝ} (hd8 : d ≤ 8)
    (hα : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hU : 0 ≤ U)
    (hG : ∀ s t : ℝ, ∀ hst : s < t, s ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      ∀ x y : Plane, |landscapeGain L s t hst x y| ≤
        U * (t-s) ^ β * (1 + ‖x‖ + ‖y‖) ^ α)
    {s t : ℝ} (hst : s < t) (hs : s ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d))
    (x y : Plane) :
    |landscapeGain L s t hst x y| ≤ 8 * U * (1 + ‖x‖ + ‖y‖) := by
  have ht8 : t-s ≤ 8 := by linarith [hs.1, ht.2]
  have h₁ : (t-s) ^ β ≤ 8 := (Real.rpow_le_rpow (sub_nonneg.mpr hst.le) ht8 hβ).trans
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hβ1)
  have h₂ : (1 + ‖x‖ + ‖y‖) ^ α ≤ 1 + ‖x‖ + ‖y‖ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + ‖x‖ + ‖y‖ by
        linarith [norm_nonneg x, norm_nonneg y]) hα
  refine (hG s t hst hs ht x y).trans ?_
  rw [mul_comm (8 : ℝ) U]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hU) h₂ (Real.rpow_nonneg (by positivity) α)
    (by positivity)

private theorem kinetic_le {M r : ℝ} (hM : 1 ≤ M) (hr : 0 < r) (hd : 1/M ≤ r)
    {w : ℝ} (hw : 0 ≤ w) (hwM : w ≤ 2*M) : w ^ 2 / (2*r) ≤ 2*M^3 := by
  have hM0 : 0 < M := by linarith
  have hi : r⁻¹ ≤ M := by
    have := inv_anti₀ (one_div_pos.mpr hM0) hd
    simpa only [one_div, inv_inv] using this
  have hh : w ^ 2 ≤ (2*M) ^ 2 := by gcongr
  have h := mul_le_mul hh hi (by positivity : 0 ≤ r⁻¹) (by positivity : 0 ≤ (2*M) ^ 2)
  rw [div_eq_mul_inv, mul_inv_rev]
  linarith only [h, show (2*M)^2 * M = 4*M^3 by ring, show (2 : ℝ)⁻¹ = 1/2 by norm_num]

private theorem u_times_m_le_cube {U M : ℝ} (hU : 1 ≤ U) (hM : 1 ≤ M) :
    U * M ≤ (U*M)^3 := by
  have h := one_le_mul_of_one_le_of_one_le hU hM
  exact le_self_pow₀ h (by norm_num)

/-- A polynomial bound on the value for durations bounded below by (1/M). -/
public theorem coarse_value {L : Landscape} {U M s t : ℝ} (hst : s < t) (x y : Plane)
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hd : 1/M ≤ t-s) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hg : |landscapeGain L s t hst x y| ≤ 8 * U * (1 + ‖x‖ + ‖y‖)) :
    |landscapeValue L s t hst x y| ≤ 26 * (U*M)^3 := by
  have h₁ : 8 * U * (1 + ‖x‖ + ‖y‖) ≤ 24 * (U*M) := by
    have h := mul_le_mul_of_nonneg_left (show 1+‖x‖+‖y‖ ≤ 3*M by linarith) (show 0 ≤ 8*U by linarith)
    linarith only [h]
  have hk := kinetic_le hM (sub_pos.mpr hst) hd (norm_nonneg (x-y))
    ((norm_sub_le _ _).trans (by linarith))
  have he : landscapeValue L s t hst x y =
      landscapeGain L s t hst x y - ‖x-y‖^2 / (2*(t-s)) := by
    unfold landscapeGain
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖x-y‖^2 / (2*(t-s)))]
  have h₃ : M^3 ≤ (U*M)^3 := by
    gcongr
    exact le_mul_of_one_le_left (by positivity) hU
  linarith only [hg, h₁, hk, h₃, u_times_m_le_cube hU hM]

private theorem displacement_arith {U M p q : ℝ} (hU : 1 ≤ U) (hM : 1 ≤ M)
    (h : (p^2 + q^2)/16 ≤ 106*(U*M)^3 + 16*U*(p+q)) :
    p + q ≤ 1000000 * (U*M)^3 := by
  have hUM : 1 ≤ U*M := one_le_mul_of_one_le_of_one_le hU hM
  have hUle : U ≤ U*M := le_mul_of_one_le_right (by positivity) hM
  have hs : U^2 ≤ (U*M)^3 := by
    calc U^2 ≤ (U*M)^2 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have h1 : 1 ≤ (U*M)^3 := one_le_pow₀ hUM
  have he : (p+q)^2 ≤ 268928 * (U*M)^3 := by
    nlinarith only [h, hs, sq_nonneg (p-q), sq_nonneg (p+q - 512*U)]
  nlinarith only [he, h1, sq_nonneg (p+q-1/2)]

private theorem kinetic_ge (w r : ℝ) (hr : 0 < r) (hr8 : r ≤ 8) :
    w^2 / 16 ≤ w^2 / (2*r) :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- A bound on the outer displacements of a path split into three pieces. -/
public theorem three_piece_displacement {L : Landscape} {U M s u v t : ℝ}
    (hsu : s < u) (huv : u < v) (hvt : v < t)
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hm : 1/M ≤ t-s) (h8 : t-s ≤ 8)
    {x p q y : Plane} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (h : landscapeValue L s t (hsu.trans (huv.trans hvt)) x y ≤
      landscapeValue L s u hsu x p + landscapeValue L u v huv p q + landscapeValue L v t hvt q y)
    (hG₀ : |landscapeGain L s t (hsu.trans (huv.trans hvt)) x y| ≤ 8*U*(1+‖x‖+‖y‖))
    (hG₁ : |landscapeGain L s u hsu x p| ≤ 8*U*(1+‖x‖+‖p‖))
    (hG₂ : |landscapeGain L u v huv p q| ≤ 8*U*(1+‖p‖+‖q‖))
    (hG₃ : |landscapeGain L v t hvt q y| ≤ 8*U*(1+‖q‖+‖y‖)) :
    ‖x-p‖ + ‖q-y‖ ≤ 1000000 * (U*M)^3 := by
  have hval := (abs_le.mp (coarse_value (hsu.trans (huv.trans hvt)) x y hU hM hm hx hy hG₀)).1
  have hkp := kinetic_ge ‖x-p‖ (u-s) (by linarith) (by linarith)
  have hkq := kinetic_ge ‖q-y‖ (t-v) (by linarith) (by linarith)
  have hkm : 0 ≤ ‖p-q‖^2 / (2*(v-u)) := by positivity
  have hp : ‖p‖ ≤ ‖x-p‖ + M :=
    (abs_le.mp (abs_norm_sub_norm_le x p)).1 |> fun h => by linarith
  have hq : ‖q‖ ≤ ‖q-y‖ + M :=
    (abs_le.mp (abs_norm_sub_norm_le q y)).2 |> fun h => by linarith
  have htotal : 8*U*(1+‖x‖+‖p‖) + 8*U*(1+‖p‖+‖q‖) + 8*U*(1+‖q‖+‖y‖) ≤
      80*(U*M) + 16*U*(‖x-p‖+‖q-y‖) := by
    have h' := mul_le_mul_of_nonneg_left
      (show 3 + ‖x‖ + 2*‖p‖ + 2*‖q‖ + ‖y‖ ≤ 10*M + 2*(‖x-p‖+‖q-y‖) by linarith)
      (show 0 ≤ 8*U by linarith)
    linarith only [h']
  have h₁ := (le_abs_self _).trans hG₁
  have h₂ := (le_abs_self _).trans hG₂
  have h₃ := (le_abs_self _).trans hG₃
  unfold landscapeGain at h₁ h₂ h₃
  apply displacement_arith hU hM
  linarith only [hval, h, hkp, hkq, hkm, htotal, h₁, h₂, h₃, u_times_m_le_cube hU hM]

/-- A bound on a maximizing point for a single cut. -/
public theorem two_piece_displacement {L : Landscape} {U M s u t : ℝ}
    (hsu : s < u) (hut : u < t)
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hm : 1/M ≤ t-s) (h8 : t-s ≤ 8)
    {x p y : Plane} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (h : landscapeValue L s t (hsu.trans hut) x y ≤
      landscapeValue L s u hsu x p + landscapeValue L u t hut p y)
    (hG₀ : |landscapeGain L s t (hsu.trans hut) x y| ≤ 8*U*(1+‖x‖+‖y‖))
    (hG₁ : |landscapeGain L s u hsu x p| ≤ 8*U*(1+‖x‖+‖p‖))
    (hG₂ : |landscapeGain L u t hut p y| ≤ 8*U*(1+‖p‖+‖y‖)) :
    ‖x-p‖ + ‖p-y‖ ≤ 1000000 * (U*M)^3 := by
  have hval := (abs_le.mp (coarse_value (hsu.trans hut) x y hU hM hm hx hy hG₀)).1
  have hkp := kinetic_ge ‖x-p‖ (u-s) (by linarith) (by linarith)
  have hkq := kinetic_ge ‖p-y‖ (t-u) (by linarith) (by linarith)
  have hp : 2*‖p‖ ≤ ‖x-p‖ + ‖p-y‖ + 2*M := by
    linarith [(abs_le.mp (abs_norm_sub_norm_le x p)).1, (abs_le.mp (abs_norm_sub_norm_le p y)).2]
  have htotal : 8*U*(1+‖x‖+‖p‖) + 8*U*(1+‖p‖+‖y‖) ≤
      80*(U*M) + 16*U*(‖x-p‖+‖p-y‖) := by
    have h' := mul_le_mul_of_nonneg_left
      (show 2 + ‖x‖ + 2*‖p‖ + ‖y‖ ≤ 10*M + 2*(‖x-p‖+‖p-y‖) by
        linarith [norm_nonneg (x-p), norm_nonneg (p-y)]) (show 0 ≤ 8*U by linarith)
    linarith only [h']
  have h₁ := (le_abs_self _).trans hG₁
  have h₂ := (le_abs_self _).trans hG₂
  unfold landscapeGain at h₁ h₂
  apply displacement_arith hU hM
  linarith only [hval, h, hkp, hkq, htotal, h₁, h₂, u_times_m_le_cube hU hM]

end KPZ.WindowProof
