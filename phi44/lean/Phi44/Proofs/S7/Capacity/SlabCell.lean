module

public import Phi44.Proofs.S7.Capacity.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local slab estimate

Paper lines 1143–1150. On a rectangular cell an affine approximation
bounds the local oscillation away from a thin slab. On the slab use
the uniform bound and the lattice count.
-/

open Finset

namespace Phi44.Proofs

/-- Off the slab the weighted quantity `N` is paid by `u`, the affine error and the deviation of
`z` from the rectangle mean; on the slab (a fraction `(4A+1)/R`) it is bounded by `K₁`. -/
public theorem capacity_slab_cell {lo hi : Fin 4 → ℕ} {R : ℕ} (hR : 0 < R) (hlt : ∀ α, lo α < hi α)
    (hlen : ∀ α, R ≤ hi α - lo α) {A CP : ℝ} (hA : 0 < A)
    (hP : ∀ Z : (Fin 4 → ℕ) → ℝ,
      ∑ p ∈ capacityRectangle lo hi, (Z p - (∑ y ∈ capacityRectangle lo hi, Z y) / (capacityRectangle lo hi).card) ^ 2 ≤
        CP * (R : ℝ) ^ 2 * ∑ p ∈ capacityRectangle lo hi, ∑ α, (Z (p + Pi.single α 1) - Z p) ^ 2)
    (Fh Zh Wh Nh : (Fin 4 → ℕ) → ℝ) (a : Fin 4 → ℝ) {K₁ K₂ K₃ E₂ : ℝ}
    (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hW : ∀ p ∈ capacityRectangle lo hi, 0 ≤ Wh p ∧ Wh p ≤ 1)
    (hN₀ : ∀ p ∈ capacityRectangle lo hi, 0 ≤ Nh p)
    (hN₁ : ∀ p ∈ capacityRectangle lo hi, Nh p ≤ K₁)
    (hN₂ : ∀ p ∈ capacityRectangle lo hi, Nh p ≤ K₂ * ∑ α, a α ^ 2 + K₃)
    (herr : ∀ p ∈ capacityRectangle lo hi,
      (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 ≤ E₂) :
    ∑ p ∈ capacityRectangle lo hi, Wh p * Nh p ≤
      3 * K₂ / A ^ 2 * ∑ p ∈ capacityRectangle lo hi, Wh p * (Fh p + Zh p) ^ 2 +
      3 * K₂ / A ^ 2 * (E₂ * (capacityRectangle lo hi).card) +
      3 * K₂ / A ^ 2 * (CP * (R : ℝ) ^ 2 *
        ∑ p ∈ capacityRectangle lo hi, ∑ α, (Zh (p + Pi.single α 1) - Zh p) ^ 2) +
      K₁ * (4 * A + 1) / R * (capacityRectangle lo hi).card + K₃ * (capacityRectangle lo hi).card := by
  set U := capacityRectangle lo hi with hU
  set c : ℝ := (U.card : ℝ) with hc
  set mZ : ℝ := (∑ y ∈ U, Zh y) / c with hmZ
  set S : ℝ := ∑ α, a α ^ 2 with hS
  set β : ℝ := Fh lo - ∑ α, a α * (lo α : ℝ) + mZ with hβ
  set bad := U.filter fun p => |β + ∑ α, a α * (p α : ℝ)| < A * Real.sqrt S with hbad
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hlo : lo ∈ U := capacity_mem_rectangle.mpr fun α => ⟨le_rfl, hlt α⟩
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hslab := capacity_slab_card_le hR hlen hA.le a β
  have hS0 : 0 ≤ S := sum_nonneg fun α _ => sq_nonneg _
  have hK₁ : 0 ≤ K₁ := (hN₀ lo hlo).trans (hN₁ lo hlo)
  set q : ℝ := 3 * K₂ / A ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  -- the pointwise estimate
  have hpt : ∀ p ∈ U, Wh p * Nh p ≤ (if p ∈ bad then K₁ else 0) +
      (q * (Wh p * (Fh p + Zh p) ^ 2) + q * (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 +
        q * (Zh p - mZ) ^ 2) + K₃ := by
    intro p hp
    obtain ⟨hW0, hW1⟩ := hW p hp
    have hn0 := hN₀ p hp
    have herr0 := sq_nonneg (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α))
    have hz0 := sq_nonneg (Zh p - mZ)
    have hu0 : 0 ≤ Wh p * (Fh p + Zh p) ^ 2 := mul_nonneg hW0 (sq_nonneg _)
    by_cases hb : p ∈ bad
    · simp only [hb, ↓reduceIte]
      have h1 : Wh p * Nh p ≤ K₁ := by
        calc Wh p * Nh p ≤ 1 * Nh p := by gcongr
          _ ≤ K₁ := by rw [one_mul]; exact hN₁ p hp
      have : 0 ≤ q * (Wh p * (Fh p + Zh p) ^ 2) + q * (Fh p - Fh lo -
          ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + q * (Zh p - mZ) ^ 2 := by positivity
      linarith only [h1, this, hK₃]
    · simp only [hb, ↓reduceIte, zero_add]
      have hnb : A * Real.sqrt S ≤ |β + ∑ α, a α * (p α : ℝ)| := by
        by_contra hcon
        exact hb (mem_filter.mpr ⟨hp, not_le.mp hcon⟩)
      set φ : ℝ := β + ∑ α, a α * (p α : ℝ) with hφ
      have hS_le : S ≤ φ ^ 2 / A ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by positivity) hnb 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hS0] at this
        linarith only [this]
      have hφeq : φ = (Fh p + Zh p) - (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) -
          (Zh p - mZ) := by
        simp only [hφ, hβ]
        have : ∑ α, a α * ((p α : ℝ) - lo α) =
            ∑ α, a α * (p α : ℝ) - ∑ α, a α * (lo α : ℝ) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun α _ => by ring
        rw [this]
        ring
      have hφ2 : φ ^ 2 ≤ 3 * ((Fh p + Zh p) ^ 2 +
          (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + (Zh p - mZ) ^ 2) := by
        rw [hφeq]
        nlinarith only [sq_nonneg ((Fh p + Zh p) - (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α))),
          sq_nonneg ((Fh p + Zh p) + (Zh p - mZ)), sq_nonneg
          ((Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) - (Zh p - mZ)),
          sq_nonneg ((Fh p + Zh p) - (Zh p - mZ)), sq_nonneg
          ((Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) + (Zh p - mZ)),
          sq_nonneg ((Fh p + Zh p) + (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)))]
      have h1 : Wh p * Nh p ≤ Wh p * (K₂ * S) + K₃ := by
        have := mul_le_mul_of_nonneg_left (hN₂ p hp) hW0
        nlinarith only [this, hW1, hK₃]
      have h2 : Wh p * (K₂ * S) ≤ q * (Wh p * (Fh p + Zh p) ^ 2) +
          q * (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + q * (Zh p - mZ) ^ 2 := by
        have h3 : K₂ * S ≤ q * ((Fh p + Zh p) ^ 2 +
            (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + (Zh p - mZ) ^ 2) := by
          calc K₂ * S ≤ K₂ * (φ ^ 2 / A ^ 2) := by gcongr
            _ = K₂ / A ^ 2 * φ ^ 2 := by ring
            _ ≤ K₂ / A ^ 2 * (3 * ((Fh p + Zh p) ^ 2 +
                (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + (Zh p - mZ) ^ 2)) := by
                gcongr
            _ = _ := by simp only [hq]; ring
        have h4 := mul_le_mul_of_nonneg_left h3 hW0
        have hfin : Wh p * (q * ((Fh p + Zh p) ^ 2 +
            (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + (Zh p - mZ) ^ 2)) ≤
            q * (Wh p * (Fh p + Zh p) ^ 2) +
              q * (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 + q * (Zh p - mZ) ^ 2 := by
          have hqe := mul_nonneg hq0 herr0
          have hqz := mul_nonneg hq0 hz0
          nlinarith only [hqe, hqz, hW1, hW0, mul_nonneg hq0 hu0]
        exact h4.trans hfin
      linarith only [h1, h2]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  -- the four sums
  have hs1 : ∑ p ∈ U, (if p ∈ bad then K₁ else 0) = K₁ * bad.card := by
    rw [sum_ite_mem, inter_eq_right.mpr (filter_subset _ _), sum_const, nsmul_eq_mul, mul_comm]
  have hs2 : ∑ p ∈ U, q * (Wh p * (Fh p + Zh p) ^ 2) = q * ∑ p ∈ U, Wh p * (Fh p + Zh p) ^ 2 :=
    (mul_sum _ _ _).symm
  have hs3 : ∑ p ∈ U, q * (Fh p - Fh lo - ∑ α, a α * ((p α : ℝ) - lo α)) ^ 2 ≤
      q * (E₂ * c) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hq0
    calc _ ≤ ∑ _p ∈ U, E₂ := sum_le_sum herr
      _ = _ := by simp [hc, mul_comm]
  have hs4 : ∑ p ∈ U, q * (Zh p - mZ) ^ 2 ≤ q * (CP * (R : ℝ) ^ 2 *
      ∑ p ∈ U, ∑ α, (Zh (p + Pi.single α 1) - Zh p) ^ 2) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hP Zh) hq0
  have hs5 : ∑ _p ∈ U, K₃ = K₃ * c := by simp [hc, mul_comm]
  have hbc : (bad.card : ℝ) ≤ (4 * A + 1) * c / R := by
    rw [le_div_iff₀ hR']
    exact hslab
  have hs1' : K₁ * (bad.card : ℝ) ≤ K₁ * (4 * A + 1) / R * c := by
    calc K₁ * (bad.card : ℝ) ≤ K₁ * ((4 * A + 1) * c / R) := by gcongr
      _ = _ := by ring
  rw [hs1, hs2, hs5]
  have := hs3
  have := hs4
  linarith only [hs1', hs3, hs4]

end Phi44.Proofs
