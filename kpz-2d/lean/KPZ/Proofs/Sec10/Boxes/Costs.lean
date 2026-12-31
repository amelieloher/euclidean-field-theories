module

public import KPZ.Proofs.Sec10.Boxes.Mesh
import KPZ.Proofs.Sec10.Boxes.Join
import KPZ.Proofs.Sec10.Boxes.Pieces
import Mathlib.Analysis.Real.Pi.Bounds

/-! The free energy cost of the mesh and the logarithmic costs of the cuts. -/

namespace KPZ.Boxes

public theorem cut_spacing {t : ℝ} {J : ℕ} (hJ : 1 ≤ J) (ht : 4 * (2 : ℝ)^(J+1) ≤ t)
    {j : ℕ} (hj : j ≤ 2*J) :
    2 ≤ cutTime t J (j+1) - cutTime t J j := by
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ 4 * (2 : ℝ)^(J+1)).trans ht
  refine le_trans ?_ (duration_bounds ht₀ hJ hj).1
  apply (le_div_iff₀ (by positivity)).2
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show pieceLevel J j + 2 ≤ J + 2 from Nat.add_le_add_right (pieceLevel_le hj) 2)
  rw [pow_succ (2 : ℝ) (J+1)] at h
  linarith only [h, ht]

private theorem sum_dyadic (J : ℕ) :
    (∑ j : Fin (2*J+1), (2 : ℝ)⁻¹ ^ pieceLevel J j.val) ≤ 3 := by
  rw [sum_pieceLevel (fun j => (2 : ℝ)⁻¹ ^ j)]
  simp_rw [pow_succ (2 : ℝ)⁻¹]
  rw [← Finset.sum_mul, pow_zero, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have h : 0 ≤ (2 : ℝ)⁻¹ ^ J := by positivity
  norm_num
  linarith only [h]

/-- The summed displacement cost is on the scale (R^2/t). -/
public theorem mesh_energy {t R : ℝ} (ht : 0 < t) (hR : 0 < R) {J : ℕ} (hJ : 1 ≤ J)
    (x y : Plane) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ R) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ R)
    (hcut : ∀ j : Fin (2*J+1), 2 ≤ cutTime t J (j.val+1) - cutTime t J j.val) :
    let r : Fin (2*J+2) → ℝ := fun i => cutTime t J i.val
    let xs : Fin (2*J) → Plane := fun i => meshPosition R J x y (i.val+1)
    (∑ j : Fin (2*J+1), ‖cutPositions x y xs j.succ - cutPositions x y xs j.castSucc‖^2 /
        (2 * (r j.succ - r j.castSucc))) ≤ 96 * R^2 / t := by
  dsimp only
  have hp (j : Fin (2*J+1)) :
      ‖cutPositions x y (fun i => meshPosition R J x y (i.val+1)) j.succ -
            cutPositions x y (fun i => meshPosition R J x y (i.val+1)) j.castSucc‖ ^ 2 /
          (2 * (cutTime t J j.succ.val - cutTime t J j.castSucc.val)) ≤
        (32 * R^2 / t) * (2 : ℝ)⁻¹ ^ pieceLevel J j.val := by
    have hj : j.val ≤ 2*J := by have := j.isLt; omega
    rw [meshPosition_eq_cutPositions R hJ x y, meshPosition_eq_cutPositions R hJ x y]
    let m := pieceLevel J j.val
    let b := (2 : ℝ)^m
    let Δ := cutTime t J (j.val+1) - cutTime t J j.val
    have hb : 0 < b := by dsimp [b]; positivity
    have hΔ : 0 < Δ := by have := hcut j; dsimp [Δ]; linarith
    have hlow : t / (4*b) ≤ Δ := by
      have hh := (duration_bounds ht.le hJ hj).1
      rw [pow_add, show (2 : ℝ)^2 = 4 from by norm_num, mul_comm ((2 : ℝ)^_)] at hh
      exact hh
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (mesh_displacement hR hJ hj x y hx hy) 2
    change ‖meshPosition R J x y (j.val+1) - meshPosition R J x y j.val‖^2 / (2*Δ) ≤ _
    calc
      _ ≤ (4*(R/b))^2 / (2 * Δ) := div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ (4*(R/b))^2 / (2 * (t/(4*b))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hlow (by norm_num))
      _ = _ := by rw [inv_pow]; change _ = _ * b⁻¹; field_simp; ring
  refine (Finset.sum_le_sum fun j _ => hp j).trans ?_
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_dyadic J) (by positivity : 0 ≤ 32*R^2/t)
  exact h.trans_eq (by ring)

/-- The logarithmic cardinal, normalizing and removal costs are quadratic in
(1+log t) when the endpoint grid has polynomial cardinality. -/
public theorem log_costs (D C K : ℝ) (hD : 1 ≤ D) (hC : 1 ≤ C) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {t : ℝ} {n J : ℕ}, 16 ≤ t → 1 ≤ n → 1 ≤ J →
      (n : ℝ) ≤ D*t → 4*(2 : ℝ)^(J+1) ≤ t →
      let k := (2*J : ℕ)
      (K + Real.log ((n : ℝ)^4*C*k))*k +
          ((k : ℝ)+1)*Real.log (2*Real.pi*t) + k/6 ≤
        B * (1+Real.log t)^2 := by
  let a := 2 / Real.log 2
  have ha : 0 < a := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let b := 4 * Real.log D + Real.log C + Real.log a + 5
  let e := Real.log (2 * Real.pi) + 1
  have ha₁ : 1 ≤ a := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hsum : 0 ≤ 4*Real.log D + Real.log C + Real.log a :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hD)) (Real.log_nonneg hC))
      (Real.log_nonneg ha₁)
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hsum]
  have he : 0 ≤ e := by
    dsimp [e]
    have h := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith only [h]
  refine ⟨(K+b)*a+(a+1)*e+a/6, by positivity, ?_⟩
  intro t n J ht hn hJ hnmax hdepth
  let k := (2*J : ℕ)
  let L := 1 + Real.log t
  have ht₀ : 0 < t := by linarith
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  have hk' : (k : ℝ) ≤ a * Real.log t := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^J)
      (show (2 : ℝ)^J ≤ t by rw [pow_succ] at hdepth; linarith only [hdepth, show 0 ≤ (2 : ℝ)^J by positivity])
    rw [Real.log_pow] at hh
    dsimp [a, k]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith only [hh]
  have hkL : (k : ℝ) ≤ a*L := hk'.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) ha.le)
  have hnlog : Real.log n ≤ Real.log D + Real.log t := by
    have hh := Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hn : (0 : ℝ) < n) hnmax
    rwa [Real.log_mul (by positivity) ht₀.ne'] at hh
  have hklog : Real.log k ≤ Real.log a + Real.log t := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hk)
      (hk'.trans (mul_le_mul_of_nonneg_left (Real.log_le_self ht₀.le) ha.le))
    rwa [Real.log_mul ha.ne' ht₀.ne'] at hh
  have hblog : Real.log ((n : ℝ)^4*C*k) ≤ b * L := by
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hk).ne',
      Real.log_mul (by positivity) (zero_lt_one.trans_le hC).ne', Real.log_pow]
    dsimp [b, L]
    nlinarith only [hnlog, hklog, mul_nonneg hsum (Real.log_nonneg (show 1 ≤ t by linarith))]
  have helog : Real.log (2*Real.pi*t) ≤ e * L := by
    rw [Real.log_mul (by positivity) ht₀.ne']
    have hh := mul_nonneg (Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
      (Real.log_nonneg (show 1 ≤ t by linarith))
    dsimp [e, L]
    nlinarith only [hh]
  change (K + Real.log ((n : ℝ)^4*C*k))*k + (k+1)*Real.log (2*Real.pi*t) + k/6 ≤ _
  have h₁ : (K + Real.log ((n : ℝ)^4*C*k))*k ≤ (K+b)*a*L^2 := by
    have h := mul_le_mul (show K + Real.log ((n : ℝ)^4*C*k) ≤ (K+b)*L by
      nlinarith only [hblog, mul_nonneg hK (sub_nonneg.mpr hL)])
      hkL (zero_le_one.trans hk) (by positivity)
    linarith only [h]
  have hnormal : 1 ≤ 2 * Real.pi * t := by
    have hprod := mul_nonneg Real.pi_pos.le (show 0 ≤ t-16 by linarith)
    nlinarith only [Real.pi_gt_three, hprod]
  have h₂ : (k+1 : ℝ)*Real.log (2*Real.pi*t) ≤ (a+1)*e*L^2 := by
    have h := mul_le_mul (show (k : ℝ) + 1 ≤ (a+1)*L by
      linarith only [hkL, hL]) helog
      (Real.log_nonneg hnormal) (by positivity)
    linarith only [h]
  have h₃ : (k : ℝ)/6 ≤ (a/6)*L^2 := by
    nlinarith only [hkL, mul_nonneg ha.le (mul_nonneg hL₀ (sub_nonneg.mpr hL))]
  linarith only [h₁, h₂, h₃]

end KPZ.Boxes
