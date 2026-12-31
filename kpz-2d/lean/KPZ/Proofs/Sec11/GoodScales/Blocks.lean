module

public import KPZ.Proofs.Sec11.GoodScales.Coordinates
public import KPZ.Statements.Sec11.Optimal
public import Mathlib.Data.Nat.Dist

/-! Scale comparisons for the deterministic block bounds of Lemma 11.11. -/

noncomputable section

open Set

namespace KPZ.GoodScalesProof

public def blockConstant (C δ cStar : ℝ) : ℝ :=
  (8 : ℝ) ^ (δ / 2) * C * C ^ (δ / (4 + 4 * cStar)) * (8 : ℝ) ^ (δ / 4) * (8 : ℝ) ^ (δ / 2)

public theorem one_le_blockConstant {C δ cStar : ℝ}
    (hC : 1 ≤ C) (hδ : 0 < δ) (hc : 0 ≤ cStar) : 1 ≤ blockConstant C δ cStar := by
  unfold blockConstant
  refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_rpow (by norm_num) (by positivity))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity)) hC)
      (Real.one_le_rpow hC (by positivity)))
    (Real.one_le_rpow (by norm_num) (by positivity))

private theorem change_block {δ α r R q Q U s t a b : ℝ}
    (hδ : 0 < δ) (hα : 0 ≤ α) (hr : 0 < r) (hR : 0 < R) (hq : 0 < q) (hQ : 0 < Q)
    (hU : 0 ≤ U) (Z : Landscape × LimitHeight)
    (hwin : ∀ (s t : ℝ) (hst : s < t), s ∈ Icc a b → t ∈ Icc a b → ∀ x y,
      |landscapeGain (rescaleLimit R Q hR Z).1 s t hst x y| ≤
        U * (t - s) ^ (δ / 2) * (1 + ‖x‖ + ‖y‖) ^ α)
    (hwidth : b - a ≤ 8) (hst : s < t) (hs : a ≤ r / R * s) (ht : r / R * t ≤ b)
    {B : ℝ} (hB : 1 ≤ B) (hB' : Real.sqrt (r*q) / Real.sqrt (R*Q) ≤ B) (x y : Plane) :
    |landscapeGain (rescaleLimit r q hr Z).1 s t hst x y| ≤
      (8 : ℝ) ^ (δ / 2) * U * (Q/q) * B ^ α * (1 + ‖x‖ + ‖y‖) ^ α := by
  let d := Real.sqrt (r*q) / Real.sqrt (R*Q)
  have hd : 0 ≤ d := by positivity
  have hd' (z : Plane) : Real.sqrt (R*Q) • (d • z) = Real.sqrt (r*q) • z := by
    rw [smul_smul]
    congr 1
    dsimp [d]
    field_simp [Real.sqrt_ne_zero'.2 (mul_pos hR hQ)]
  have he (v : ℝ) : R * (r / R * v) = r * v := by
    field_simp
  have hst' := mul_lt_mul_of_pos_left hst (div_pos hr hR)
  have h := hwin _ _ hst' ⟨hs, hst'.le.trans ht⟩ ⟨hs.trans hst'.le, ht⟩ (d • x) (d • y)
  rw [gain_rescale R Q hR hQ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hQ.le),
    ← div_eq_inv_mul] at h
  simp only [he, hd'] at h
  have h := (div_le_iff₀ hQ).mp h
  have hw : (r / R * t - r / R * s) ^ (δ / 2) ≤ (8 : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hst'.le) (by linarith) (by positivity)
  have hX : (1 + ‖d • x‖ + ‖d • y‖) ^ α ≤ B ^ α * (1 + ‖x‖ + ‖y‖) ^ α := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ B) (by positivity : 0 ≤ 1 + ‖x‖ + ‖y‖)]
    apply Real.rpow_le_rpow (by positivity) _ hα
    simp only [norm_smul, Real.norm_of_nonneg hd]
    linarith only [hB, mul_le_mul_of_nonneg_right hB' (norm_nonneg x),
      mul_le_mul_of_nonneg_right hB' (norm_nonneg y)]
  rw [gain_rescale r q hr hq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
  calc
    _ ≤ q⁻¹ * (U * (r / R * t - r / R * s) ^ (δ / 2) * (1 + ‖d • x‖ + ‖d • y‖) ^ α * Q) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq.le)
    _ ≤ q⁻¹ * (U * (8 : ℝ) ^ (δ / 2) * (B ^ α * (1 + ‖x‖ + ‖y‖) ^ α) * Q) := by gcongr
    _ = _ := by ring

private theorem scale_ratio {r₀ : ℝ} (hr₀ : 0 < r₀) (i j : ℕ) :
    ((8 : ℝ) ^ j * r₀) / ((8 : ℝ) ^ i * r₀) = (8 : ℝ) ^ ((j : ℤ) - i) := by
  rw [zpow_sub₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  field_simp

private theorem forward_factor {r R q Q C δ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hq : 0 < q) (hQ : 0 < Q)
    (hC : 1 ≤ C) (hδ : 0 < δ) (hB : 1 ≤ R/r)
    (hlo : C⁻¹ * (R/r) ^ δ ≤ Q/q) :
    Real.sqrt (r*q) / Real.sqrt (R*Q) ≤ C := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hlo' : q ≤ C * Q := by
    have hh := (mul_le_mul_of_nonneg_left (Real.one_le_rpow hB hδ.le) (inv_nonneg.mpr hC0.le)).trans hlo
    have h := (le_div_iff₀ hq).mp hh
    rw [mul_comm C Q]
    exact (div_le_iff₀ hC0).mp (by simpa only [mul_one, mul_comm C⁻¹ q, div_eq_mul_inv] using h)
  have hrR := (le_div_iff₀ hr).mp hB
  have hsq : r*q ≤ (C * Real.sqrt (R*Q))^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR.le hQ.le)]
    have h1 := mul_le_mul_of_nonneg_right hrR hq.le
    have h2 := mul_le_mul_of_nonneg_left hlo' hR.le
    have h3 := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith) (mul_nonneg hR.le hQ.le)
    nlinarith only [h1,h2,h3]
  exact (div_le_iff₀ (Real.sqrt_pos.2 (mul_pos hR hQ))).2
    (Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩)

private theorem backward_factor {r R q Q C cStar : ℝ}
    (hr : 0 < r) (hR : 0 < R) (_hq : 0 < q) (hQ : 0 < Q)
    (hC : 1 ≤ C) (hc : 0 ≤ cStar) (hB : 1 ≤ r/R)
    (hhi : q/Q ≤ C * (r/R) ^ cStar) :
    Real.sqrt (r*q) / Real.sqrt (R*Q) ≤ C * (r/R) ^ (1 + cStar) := by
  let B := C * (r/R) ^ (1 + cStar)
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hB (by positivity))
  have hsq : r*q ≤ (B * Real.sqrt (R*Q))^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR.le hQ.le)]
    have hq' := (div_le_iff₀ hQ).mp hhi
    have hB' : r * (C * (r/R) ^ cStar * Q) = B * (R*Q) := by
      dsimp [B]
      rw [Real.rpow_add (div_pos hr hR), Real.rpow_one]
      field_simp
    calc
      _ ≤ r * (C * (r/R) ^ cStar * Q) := mul_le_mul_of_nonneg_left hq' hr.le
      _ = _ := hB'
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hB1, sq_nonneg (B - 1)])
        (mul_nonneg hR.le hQ.le)
  exact (div_le_iff₀ (Real.sqrt_pos.2 (mul_pos hR hQ))).2
    (Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩)

public theorem window_to_blocks {r₀ δ cStar C V : ℝ} (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδc : δ ≤ cStar) (hc : cStar < 1 / 2) (hC : 1 ≤ C) (hV : 1 ≤ V)
    (q : ℕ → ℝ) (hq : ∀ j, 0 < q j)
    (hquot : ∀ i j : ℕ, i ≤ j →
      C⁻¹ * ((8 : ℝ) ^ ((j : ℤ) - i)) ^ δ ≤ q j / q i ∧
      q j / q i ≤ C * ((8 : ℝ) ^ ((j : ℤ) - i)) ^ cStar)
    (Z : Landscape × LimitHeight) (i : ℕ) (U : ℕ → ℝ) (U' : ℝ)
    (hU : ∀ j, 1 ≤ U j) (hU' : 1 ≤ U')
    (hsmall : ∀ j, j ≠ i+1 → U j ≤ V * (8 : ℝ) ^ ((δ / 4) * Nat.dist (i+1) j))
    (hsmall' : U' ≤ V)
    : (let r := fun j : ℕ => (8 : ℝ) ^ j * r₀
     let hr := fun j : ℕ => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 8) j) hr₀
     let F := fun j => (rescaleLimit (r j) (q j) (hr j) Z).1
     let α := δ / (4 + 4 * cStar)
     (∀ j s t (hst : s < t), s ∈ Icc (-8 : ℝ) (-1) → t ∈ Icc (-8 : ℝ) (-1) → ∀ x y,
       |landscapeGain (F j) s t hst x y| ≤ U (j+1) * (t-s)^(δ/2) * (1+‖x‖+‖y‖)^α) →
     (∀ s t (hst : s < t), s ∈ Icc (-1 : ℝ) 0 → t ∈ Icc (-1 : ℝ) 0 → ∀ x y,
       |landscapeGain (F 0) s t hst x y| ≤ U 0 * (t-s)^(δ/2) * (1+‖x‖+‖y‖)^α) →
     (∀ s t (hst : s < t), s ∈ Icc (-8 : ℝ) (-2) → t ∈ Icc (-8 : ℝ) (-2) → ∀ x y,
       |landscapeGain (F i) s t hst x y| ≤ U' * (t-s)^(δ/2) * (1+‖x‖+‖y‖)^α) →
     ∀ k : ℤ, -(i : ℤ)-1 ≤ k →
       let a : ℝ := if k = 0 then -8 else
         if k = -(i : ℤ)-1 then -(8 : ℝ)^(-(i : ℤ)) else -(8 : ℝ)^(k+1)
       let b : ℝ := if k = 0 then -2 else if k = -(i : ℤ)-1 then 0 else -(8 : ℝ)^k
       ∀ s t (hst : s < t), a ≤ s → t ≤ b → ∀ x y,
         |landscapeGain (F i) s t hst x y| ≤
           (blockConstant C δ cStar * V) * (8 : ℝ) ^ max (3 * (k : ℝ) / 4) (δ * k / 2) *
             (1 + ‖x‖ + ‖y‖) ^ α) := by
  dsimp only
  intro hwin hbase hmid k hk s t hst hs ht x y
  let r := fun j : ℕ => (8 : ℝ) ^ j * r₀
  let hr := fun j : ℕ => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 8) j) hr₀
  let F := fun j => (rescaleLimit (r j) (q j) (hr j) Z).1
  let α := δ / (4 + 4 * cStar)
  let κ := δ / 4
  let W := (8 : ℝ) ^ (δ / 2)
  let w := (1 + ‖x‖ + ‖y‖) ^ α
  have hw : 0 ≤ w := by positivity
  have hc0 := hδ.le.trans hδc
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hW : 1 ≤ W := Real.one_le_rpow (by norm_num) (by positivity)
  have hCα : 1 ≤ C ^ α := Real.one_le_rpow hC hα
  have hκ : 1 ≤ (8 : ℝ) ^ κ := Real.one_le_rpow (by norm_num) (by positivity)
  change |landscapeGain (F i) s t hst x y| ≤
    blockConstant C δ cStar * V * (8 : ℝ) ^ max (3 * (k : ℝ) / 4) (δ * k / 2) * w
  let D := W * C * C ^ α * (8 : ℝ) ^ κ
  have hD : blockConstant C δ cStar = D * W := rfl
  have hD0 : 0 ≤ D := by positivity
  have hDD : D ≤ blockConstant C δ cStar := hD ▸ le_mul_of_one_le_right hD0 hW
  have hDV : 0 ≤ blockConstant C δ cStar * V := mul_nonneg (hD0.trans hDD) (zero_le_one.trans hV)
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  by_cases hk0 : k = 0
  · subst k
    change -8 ≤ s at hs
    change t ≤ -2 at ht
    have h := hmid s t hst ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst.le, ht⟩ x y
    change _ ≤ U' * (t-s)^(δ/2) * w at h
    have hU0 : 0 ≤ U' := zero_le_one.trans hU'
    have hd : (t-s)^(δ/2) ≤ W := Real.rpow_le_rpow (sub_nonneg.mpr hst.le) (by linarith) (by positivity)
    simp only [Int.cast_zero, mul_zero, zero_div, max_self, Real.rpow_zero, mul_one]
    calc
      _ ≤ U' * W * w := h.trans (by gcongr)
      _ = W * U' * w := by ring
      _ ≤ D * V * w := by
        dsimp only [D]
        have hWC : W ≤ W * C := le_mul_of_one_le_right (zero_le_one.trans hW) hC
        have hWCa : W * C ≤ W * C * C ^ α := le_mul_of_one_le_right (by positivity) hCα
        have hWCκ : W * C * C ^ α ≤ W * C * C ^ α * (8 : ℝ) ^ κ :=
          le_mul_of_one_le_right (by positivity) hκ
        gcongr
        exact hWC.trans (hWCa.trans hWCκ)
      _ ≤ _ := by gcongr
  · have negBound (j : ℕ) (hj : j ≤ i) (A B : ℝ)
        (hlen : B-A ≤ 8) (hs' : A ≤ r i / r j * s) (ht' : r i / r j * t ≤ B)
        (T : ℝ) (hT0 : 0 ≤ T) (hT : T ≤ V * (8 : ℝ) ^ (κ * ((i : ℝ) - j) + κ))
        (hwin' : ∀ a b (hab : a < b), a ∈ Icc A B → b ∈ Icc A B → ∀ x y,
          |landscapeGain (F j) a b hab x y| ≤ T * (b-a)^(δ/2) * (1+‖x‖+‖y‖)^α) :
        |landscapeGain (F i) s t hst x y| ≤ D * V *
          (8 : ℝ) ^ (-(δ * ((i : ℝ) - j) / 2)) * w := by
      let d : ℝ := (i : ℝ) - j
      have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hj)
      have hR : r i / r j = (8 : ℝ) ^ d := by
        rw [scale_ratio hr₀ j i, ← Real.rpow_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      have hB : 1 ≤ r i / r j := hR ▸ Real.one_le_rpow (by norm_num) hd
      obtain ⟨hlo, hhi⟩ := hquot j i hj
      rw [← scale_ratio hr₀ j i] at hlo hhi
      have hqi : 0 < q i := hq i
      have hqj : 0 < q j := hq j
      have hlo' : q j / q i ≤ C * (8 : ℝ) ^ (-δ * d) := by
        have hp : (r i / r j) ^ δ = (8 : ℝ) ^ (d * δ) := by rw [hR, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
        rw [hp] at hlo
        rw [show -δ * d = -(d * δ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
        have hh := (le_div_iff₀ (hq j)).mp hlo
        apply (div_le_iff₀ (hq i)).2
        rw [show C * ((8 : ℝ) ^ (d * δ))⁻¹ * q i = C * q i / ((8 : ℝ) ^ (d * δ)) by ring]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _)).2
        have hcc : 0 < C := zero_lt_one.trans_le hC
        have hh' := mul_le_mul_of_nonneg_left hh hcc.le
        rw [← mul_assoc C, ← mul_assoc C C⁻¹, mul_inv_cancel₀ hcc.ne', one_mul] at hh'
        convert hh' using 1
        ring
      have hB' := backward_factor (hr i) (hr j) (hq i) (hq j) hC hc0 hB hhi
      let B' := C * (r i / r j) ^ (1 + cStar)
      have hB1 : 1 ≤ B' := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hB (by positivity))
      have hBa : B' ^ α = C ^ α * (8 : ℝ) ^ (d * (δ / 4)) := by
        dsimp only [B']
        rw [Real.mul_rpow (by positivity : 0 ≤ C) (by positivity), hR,
          ← Real.rpow_mul (by positivity : 0 ≤ (8 : ℝ) ^ d),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
        congr 2
        dsimp [α]
        field_simp
      have h := change_block hδ hα (hr i) (hr j) (hq i) (hq j) hT0 Z hwin' hlen hst hs' ht'
        hB1 hB' x y
      change _ ≤ W * T * (q j/q i) * B' ^ α * w at h
      rw [hBa] at h
      refine h.trans ?_
      calc
        _ ≤ W * (V * (8 : ℝ) ^ (κ * d + κ)) * (C * (8 : ℝ) ^ (-δ * d)) *
              (C ^ α * (8 : ℝ) ^ (d * (δ / 4))) * w := by gcongr
        _ = _ := by
          dsimp only [D]
          rw [show κ * d + κ = κ + κ * d by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
          rw [show -(δ * d / 2) = κ*d + (-δ*d) + d*(δ/4) by dsimp [κ]; ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 8), Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
          ring
    by_cases hbaseK : k = -(i : ℤ)-1
    · simp only [ite_eq_right hk0, ite_eq_left hbaseK] at hs ht
      have hr' : r i / r 0 = (8 : ℝ) ^ i := by
        rw [scale_ratio hr₀ 0 i, Int.ofNat_zero, sub_zero, zpow_natCast]
      have hs' : -1 ≤ r i / r 0 * s := by
        rw [hr']
        have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) i)
        rwa [zpow_neg, zpow_natCast, mul_neg, mul_inv_cancel₀ (by positivity : (8 : ℝ)^i ≠ 0)] at hmul
      have ht' : r i / r 0 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
      have hT := hsmall 0 (by omega)
      simp only [Nat.dist_zero_right, Nat.cast_add, Nat.cast_one] at hT
      have hT' : U 0 ≤ V * (8 : ℝ) ^ (κ * ((i : ℝ) - (0 : ℕ)) + κ) := by
        simpa only [κ, Nat.cast_zero, sub_zero, mul_add, mul_one] using hT
      have h := negBound 0 (Nat.zero_le i) (-1) 0 (by norm_num) hs' ht' (U 0)
        (zero_le_one.trans (hU 0)) hT' hbase
      refine h.trans ?_
      -- The last block is indexed by `-i-1` but uses units `r₀`.
      have he : -(δ * ((i : ℝ) - (0 : ℕ)) / 2) = δ * (k : ℝ) / 2 + δ / 2 := by
        rw [hbaseK]
        push_cast
        ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
      change D * V * ((8 : ℝ) ^ (δ * (k : ℝ) / 2) * W) * w ≤ _
      rw [hD]
      calc
        _ = (D * W) * V * (8 : ℝ) ^ (δ * (k : ℝ) / 2) * w := by ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _))
            (hD ▸ hDV)) hw
    · simp only [ite_eq_right hk0, ite_eq_right hbaseK] at hs ht
      let j : ℕ := ((i : ℤ) + k).toNat
      have hj : (j : ℤ) = i + k := Int.toNat_of_nonneg (by omega)
      have hr' : r i / r j = (8 : ℝ) ^ (-k) := by rw [scale_ratio hr₀ j i, hj]; congr 1; omega
      have hr'' : r j / r i = (8 : ℝ) ^ k := by rw [scale_ratio hr₀ i j, hj]; congr 1; omega
      have hRk : r i / r j * (8 : ℝ) ^ k = 1 := by
        rw [hr', ← zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
      have hs' : -8 ≤ r i / r j * s := by
        have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ r i / r j)
        rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one] at h
        nlinarith only [h, hRk]
      have ht' : r i / r j * t ≤ -1 := by
        have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r i / r j)
        rwa [mul_neg, hRk] at h
      have hUj := hsmall (j+1) (by omega)
      by_cases hkn : k < 0
      · have hji : j ≤ i := by omega
        have hd : (Nat.dist (i+1) (j+1) : ℝ) = (i : ℝ) - j := by
          rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hd] at hUj
        have hT : U (j+1) ≤ V * (8 : ℝ) ^ (κ * ((i : ℝ)-j) + κ) := by
          refine hUj.trans ?_
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (le_add_of_nonneg_right hκ0)) (zero_le_one.trans hV)
        have h := negBound j hji (-8) (-1) (by norm_num) hs' ht' _ (zero_le_one.trans (hU _)) hT (hwin j)
        have he : -(δ * ((i : ℝ) - j) / 2) = δ * (k : ℝ) / 2 := by
          have hh : (j : ℝ) = i + (k : ℝ) := by exact_mod_cast hj
          rw [hh]
          ring
        rw [he] at h
        refine h.trans ?_
        have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
          (le_max_right (3 * (k : ℝ) / 4) (δ * k / 2))
        gcongr
      · have hij : i ≤ j := by omega
        have hk' : (0 : ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
        have hR : r j / r i = (8 : ℝ) ^ (k : ℝ) := by rw [hr'', Real.rpow_intCast]
        obtain ⟨hlo, hhi⟩ := hquot i j hij
        simp only [← scale_ratio hr₀ i j] at hlo hhi
        have hB : 1 ≤ r j / r i := hR ▸ Real.one_le_rpow (by norm_num) hk'
        have hB' := forward_factor (hr i) (hr j) (hq i) (hq j) hC hδ hB hlo
        have h := change_block hδ hα (hr i) (hr j) (hq i) (hq j)
          (zero_le_one.trans (hU (j+1))) Z (hwin j) (by norm_num) hst hs' ht' hC hB' x y
        have hqi : 0 < q i := hq i
        have hqj : 0 < q j := hq j
        change _ ≤ W * U (j+1) * (q j/q i) * C ^ α * w at h
        have hd : (Nat.dist (i+1) (j+1) : ℝ) = (k : ℝ) := by
          rw [Nat.dist_eq_sub_of_le (by omega), Nat.cast_sub (by omega)]
          push_cast
          have hh : (j : ℝ) = i + (k : ℝ) := by exact_mod_cast hj
          linarith only [hh]
        rw [hd] at hUj
        rw [hR, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at hhi
        refine h.trans ?_
        calc
          _ ≤ W * (V * (8 : ℝ) ^ (κ * (k : ℝ))) * (C * (8 : ℝ) ^ ((k : ℝ) * cStar)) *
              C ^ α * w := by gcongr
          _ = W * C * C ^ α * V * (8 : ℝ) ^ ((k : ℝ) * (cStar + κ)) * w := by
            rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
            rw [mul_comm (k : ℝ) κ]
            ring
          _ ≤ D * V * (8 : ℝ) ^ (3 * (k : ℝ) / 4) * w := by
            have he : (k : ℝ) * (cStar + κ) ≤ 3 * (k : ℝ) / 4 := by
              have ha : cStar + κ ≤ 3 / 4 := by dsimp [κ]; linarith
              nlinarith only [mul_le_mul_of_nonneg_left ha hk']
            have hWC : W * C * C ^ α ≤ D := le_mul_of_one_le_right (by positivity) hκ
            have he' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) he
            gcongr
          _ ≤ _ := by
            have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
              (le_max_left (3 * (k : ℝ) / 4) (δ * k / 2))
            gcongr

end KPZ.GoodScalesProof
