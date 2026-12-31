module

public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Radial summation and square counting for the susceptibility (L7850–L7854). -/

public section

namespace SigmaModel.PointSusceptibilityTools

open Real

/-- A weighted geometric radial majorant has mass bounded by the square of its length. -/
theorem radial_geometric {r k D : ℝ} (hr : 1 ≤ r) (hk : 0 < k) (hD : 0 ≤ D)
    {R : ℕ} (f : Site R R → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hb : ∀ y, ((siteDist 0 y : ℝ) + 1) * f y ≤
      D * r * exp (-k * siteDist 0 y / r)) :
    Summable f ∧ ∑' y, f y ≤ (4 * D * (1 + 1 / k)) * r ^ 2 := by
  let q := exp (-k / r)
  have hrp : 0 < r := by linarith
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := by
    dsimp [q]
    rw [exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hk) hrp
  let φ (u : ℕ) := D * r * q ^ u / ((u : ℝ) + 1)
  have he (u : ℕ) : exp (-k * u / r) = q ^ u := by
    dsimp [q]
    rw [← exp_nat_mul]
    congr 1
    ring
  have hweight (u : ℕ) : ((u : ℝ) + 1) * φ u = D * r * q ^ u := by
    dsimp [φ]
    field_simp
  have hsum : Summable (fun u : ℕ => ((u : ℝ) + 1) * φ u) := by
    simpa only [hweight] using (summable_geometric_of_lt_one hq.le hq').mul_left (D * r)
  obtain ⟨hs, hbound⟩ := Bg.TorusShellSum.proof R R 0 φ (fun u => by
    dsimp [φ]; positivity) hsum
  have hle (y : Site R R) : f y ≤ φ (siteDist 0 y) := by
    apply (le_div_iff₀ (by positivity : 0 < (siteDist 0 y : ℝ) + 1)).2
    rw [mul_comm, ← he]
    exact hb y
  have hsf := hs.of_nonneg_of_le hf hle
  refine ⟨hsf, (hsf.tsum_le_tsum hle hs).trans (hbound.trans ?_)⟩
  simp only [hweight, tsum_mul_left, tsum_geometric_of_lt_one hq.le hq']
  have hqle : q ≤ (1 + k / r)⁻¹ := by
    have h := add_one_le_exp (k / r)
    dsimp [q]
    rw [neg_div, exp_neg]
    exact inv_anti₀ (by positivity) (by simpa [add_comm] using h)
  have hinv : (1 - q)⁻¹ ≤ (1 + 1 / k) * r := by
    have hden : 0 < 1 - q := sub_pos.mpr hq'
    have h₁ : (1 - q)⁻¹ ≤ (1 - (1 + k / r)⁻¹)⁻¹ := by
      apply inv_anti₀
      · rw [sub_pos]
        exact inv_lt_one_of_one_lt₀ (by linarith [div_pos hk hrp])
      · linarith
    have h₂ : (1 - (1 + k / r)⁻¹)⁻¹ = 1 + r / k := by
      field_simp [hk.ne', hrp.ne']
      ring
    rw [h₂] at h₁
    exact h₁.trans (by nlinarith [show r / k = (1 / k) * r by ring])
  calc
    _ ≤ 4 * (D * r * ((1 + 1 / k) * r)) := by gcongr
    _ = _ := by ring

/-- A pointwise inverse-length bound controls the shell-weighted amplitude. -/
theorem weighted_near_bound {p K b r : ℝ} (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    {u : ℕ} {B f : ℝ} (hf : f ≤ 2 * B ^ p * b)
    (hB : B ^ p ≤ K * (r / max 1 (u : ℝ))) :
    ((u : ℝ) + 1) * f ≤ 4 * K * b * r := by
  let v := max (1 : ℝ) (u : ℝ)
  have hv : 0 < v := zero_lt_one.trans_le (le_max_left _ _)
  have hu : (u : ℝ) + 1 ≤ 2 * v := by
    linarith [le_max_left (1 : ℝ) (u : ℝ), le_max_right (1 : ℝ) (u : ℝ)]
  have hf' : f ≤ 2 * (K * (r / v)) * b := by
    exact hf.trans (by gcongr)
  calc
    _ ≤ ((u : ℝ) + 1) * (2 * (K * (r / v)) * b) :=
      mul_le_mul_of_nonneg_left hf' (by positivity)
    _ ≤ (2 * v) * (2 * (K * (r / v)) * b) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by field_simp; norm_num

private theorem tail_bound {k r b C : ℝ} (hk : 0 < k) (hr : 1 ≤ r)
    (hb : 0 < b) (hC : 0 < C) (u : ℕ) {f : ℝ}
    (hf : f ≤ C * b * exp (-(2 * k * u / r))) :
    ((u : ℝ) + 1) * f ≤ (C * (1 + 1 / k) * b) * r * exp (-k * u / r) := by
  have hrp : 0 < r := by linarith
  let x := k * (u : ℝ) / r
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : x ≤ exp x := by linarith [add_one_le_exp x]
  have h1 : 1 ≤ exp x := one_le_exp hx
  have h2 : (u : ℝ) / r ≤ (1 / k) * exp x := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk]
    simpa only [x, mul_div_assoc, mul_comm] using he
  have h3 : (u : ℝ) + 1 ≤ r * ((1 + 1 / k) * exp x) := by
    have hh : ((u : ℝ) + 1) / r ≤ (1 + 1 / k) * exp x := by
      rw [add_div, add_mul, one_mul]
      have : 1 / r ≤ 1 := (div_le_one hrp).mpr hr
      linarith
    rw [div_le_iff₀ hrp, mul_comm] at hh
    exact hh
  calc
    _ ≤ ((u : ℝ) + 1) * (C * b * exp (-(2 * k * u / r))) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ (r * ((1 + 1 / k) * exp x)) * (C * b * exp (-(2 * k * u / r))) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by
      rw [show -(2 * k * (u : ℝ) / r) = -2 * x by dsimp [x]; ring]
      rw [show r * ((1 + 1 / k) * exp x) * (C * b * exp (-2 * x)) =
        (C * (1 + 1 / k) * b) * r * (exp x * exp (-2 * x)) by ring,
        ← exp_add]
      rw [show x + -2 * x = -k * (u : ℝ) / r by dsimp [x]; ring]

/-- Combine the near-field weighted bound and an exponential tail at a fixed fraction
of the radial length. -/
theorem combine_radial_bounds {R : ℕ} {r ε b k K C : ℝ}
    (hr : 1 ≤ r) (hε : ε ≤ 1) (hb : 0 < b) (hk : 0 < k)
    (hK : 0 < K) (hC : 0 < C)
    (f : Site R R → ℝ) (hpos : ∀ y, 0 ≤ f y)
    (hnear : ∀ y, (siteDist 0 y : ℝ) ≤ ε * r →
      ((siteDist 0 y : ℝ) + 1) * f y ≤ 4 * K * b * r)
    (htail : ∀ y, ε * r ≤ siteDist 0 y → f y ≤ C * b * exp (-(2 * k * siteDist 0 y / r))) :
    Summable f ∧ ∑' y, f y ≤
      (4 * (4 * K * exp k + C * (1 + 1 / k)) * (1 + 1 / k)) * (r ^ 2 * b) := by
  let D := (4 * K * exp k + C * (1 + 1 / k)) * b
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound (y : Site R R) : ((siteDist 0 y : ℝ) + 1) * f y ≤
      D * r * exp (-k * siteDist 0 y / r) := by
    let u := siteDist 0 y
    have hrp : 0 < r := by linarith
    by_cases hy : (u : ℝ) ≤ ε * r
    · have hεr : ε * r ≤ r := by
        simpa using mul_le_mul_of_nonneg_right hε hrp.le
      have hu : (u : ℝ) ≤ r := hy.trans hεr
      have he : 1 ≤ exp k * exp (-k * u / r) := by
        rw [← exp_add, one_le_exp_iff, neg_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
        exact (div_le_iff₀ hrp).mpr (mul_le_mul_of_nonneg_left hu hk.le)
      calc
        _ ≤ 4 * K * b * r := hnear y hy
        _ ≤ (4 * K * b * r) * (exp k * exp (-k * u / r)) := by
          exact le_mul_of_one_le_right (by positivity) he
        _ ≤ _ := by
          dsimp [D]
          rw [show 4 * K * b * r * (exp k * exp (-k * u / r)) =
            4 * K * exp k * b * r * exp (-k * u / r) by ring]
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    · have ht := tail_bound hk hr hb hC u (htail y (le_of_not_ge hy))
      refine ht.trans ?_
      dsimp [D]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
  obtain ⟨hs, hsum⟩ := radial_geometric hr hk hD f hpos hbound
  refine ⟨hs, hsum.trans_eq ?_⟩
  dsimp [D]
  ring

end SigmaModel.PointSusceptibilityTools
