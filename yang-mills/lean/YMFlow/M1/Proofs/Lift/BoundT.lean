module

public import YMFlow.M1.Proofs.Lift.Mn
public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lift: the bound on `T̂_j(k)` for `k ∈ [-π,π]⁴` from the alias estimate (helper of Lift)

With `z = round(ℓk/2π)` the point `k' = ℓk - 2πz` lies in the cube and `k = (k' + 2πz)/ℓ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

/-- The weight `(1 + ℓ|u|)^{-m}`. -/
def wt (ℓ : ℝ) (m : ℕ) (u : ℝ) : ℝ := ((1 + ℓ * |u|)⁻¹) ^ m

theorem wt_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (m : ℕ) (u : ℝ) : 0 ≤ wt ℓ m u := by
  unfold wt; have : 0 ≤ ℓ * |u| := mul_nonneg hℓ (abs_nonneg _); positivity

theorem wt_anti {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {m m' : ℕ} (h : m ≤ m') (u : ℝ) : wt ℓ m' u ≤ wt ℓ m u := by
  unfold wt
  have : 0 ≤ ℓ * |u| := mul_nonneg hℓ (abs_nonneg _)
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) h

theorem round_bound {ℓ x : ℝ} (hℓ : 1 ≤ ℓ) (z : ℤ) (hz : z = round (ℓ * x / (2 * Real.pi))) :
    (1 + |(z : ℝ)|)⁻¹ ≤ 2 * Real.pi * wt ℓ 1 x := by
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : |ℓ * x / (2 * Real.pi) - z| ≤ 1 / 2 := by rw [hz]; exact abs_sub_round _
  have h2 : ℓ * |x| ≤ 2 * Real.pi * |(z : ℝ)| + Real.pi := by
    have h3 : |ℓ * x / (2 * Real.pi)| ≤ |(z : ℝ)| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (ℓ * x / (2 * Real.pi)) (z : ℝ)
      linarith
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < ℓ), abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_le_iff₀ (by positivity)] at h3
    nlinarith
  unfold wt
  rw [pow_one]
  have hx : 0 < 1 + ℓ * |x| := by have : 0 ≤ ℓ * |x| := mul_nonneg (by linarith) (abs_nonneg _); linarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hx]
  nlinarith [abs_nonneg (z : ℝ)]

theorem mnorm_That_le {b r j : ℕ} (hb : 1 ≤ b) (hr : 3 ≤ r) (hA : Symbols.Alias b r j)
    (k : Dir → ℝ) (hk : k ∈ kbox) :
    mnorm (That b r j (realK k)) ≤ (4 * Real.pi) ^ (4 * r) * (b : ℝ) ^ j *
      ∏ α, wt ((b : ℝ) ^ j) 3 (k α) := by
  have hpi := Real.pi_pos
  have hℓ : (1 : ℝ) ≤ (b : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hb)
  set ℓ : ℝ := (b : ℝ) ^ j with hℓdef
  let z : Pt ℤ := fun α => round (ℓ * k α / (2 * Real.pi))
  let k' : Dir → ℝ := fun α => ℓ * k α - 2 * Real.pi * (z α : ℝ)
  have hk' : k' ∈ kbox := by
    refine ⟨fun α => ?_, fun α => ?_⟩ <;>
    · have h1 : |ℓ * k α / (2 * Real.pi) - (z α : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have h2 : ℓ * k α / (2 * Real.pi) - (z α : ℝ) = k' α / (2 * Real.pi) := by
        simp only [k']; field_simp
      rw [h2, abs_le] at h1
      have h3 := h1.1
      have h4 := h1.2
      rw [le_div_iff₀ (by positivity)] at h3
      rw [div_le_iff₀ (by positivity)] at h4
      linarith
  have hfm : fineMom b j k' z = k := by
    funext α
    simp only [fineMom, k']
    have : ((b ^ j : ℕ) : ℝ) = ℓ := by push_cast; rfl
    rw [this]
    field_simp
    ring
  obtain ⟨h1, -, -⟩ := hA k' hk'
  have h2 := h1 z (by rw [hfm]; exact hk)
  rw [hfm] at h2
  refine h2.trans ?_
  have hprod : ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r ≤ ∏ α, ((2 * Real.pi) ^ r * wt ℓ 3 (k α)) := by
    refine Finset.prod_le_prod (fun α _ => by positivity) fun α _ => ?_
    have h5 := round_bound hℓ (z α) rfl (x := k α)
    have h6 : ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r ≤ (2 * Real.pi * wt ℓ 1 (k α)) ^ r :=
      pow_le_pow_left₀ (by positivity) h5 r
    refine h6.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : wt ℓ 1 (k α) ^ r = wt ℓ r (k α) := by unfold wt; rw [pow_one]
    rw [this]
    exact wt_anti (by linarith) hr _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, show Fintype.card Dir = 4 from rfl,
    ← pow_mul] at hprod
  calc 2 ^ (4 * r) * ℓ * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r
      ≤ 2 ^ (4 * r) * ℓ * ((2 * Real.pi) ^ (r * 4) * ∏ α, wt ℓ 3 (k α)) := by
        gcongr
    _ = (4 * Real.pi) ^ (4 * r) * ℓ * ∏ α, wt ℓ 3 (k α) := by
        have e : (2 : ℝ) ^ (4 * r) * (2 * Real.pi) ^ (4 * r) = (4 * Real.pi) ^ (4 * r) := by
          rw [← mul_pow]; ring_nf
        rw [mul_comm r 4, ← e]; ring

end YMFlow.M1.Lift

end
