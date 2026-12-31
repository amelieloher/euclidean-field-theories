module

public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame
public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# Differences of two spins under a law of the coordinates, for TiltGrowthMeans, P2:L5480–5491

Two spins are read from coordinates `Z`, `Z'` in frames at unit vectors `T`, `T'` with the
truncation of the chart. The second moment of their difference is the squared distance of the
centres plus the covariance of the coordinates up to cubic errors, and the fourth moment is of
the fourth order. The only inputs are the sixth moments, the means and the covariances.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Finset Compact Stiff
open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

/-- The trace of the product of two tangent projections, P2:L5483–5485. -/
theorem sum_inner_spinProj {T T' : Amb (d+1)} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) :
    ∑ j : Fin (d+1), ⟪EuclideanSpace.single j (1 : ℝ),
      Bg.spinProj T (Bg.spinProj T' (EuclideanSpace.single j 1))⟫ = d - 1 + ⟪T, T'⟫^2 := by
  have hp (S v : Amb (d+1)) : Bg.spinProj S v = v - ⟪S, v⟫ • S := by simp [Bg.spinProj]
  have hterm (j : Fin (d+1)) : ⟪EuclideanSpace.single j (1 : ℝ),
      Bg.spinProj T (Bg.spinProj T' (EuclideanSpace.single j 1))⟫ =
      1 - T j * T j - T' j * T' j + ⟪T, T'⟫ * (T j * T' j) := by
    simp only [hp, inner_sub_right, real_inner_smul_right, sub_smul,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
      PiLp.single_apply, ite_true, RCLike.conj_to_real, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsum (S S' : Amb (d+1)) : ∑ j, S j * S' j = ⟪S, S'⟫ := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun j _ => by simp [mul_comm]
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, real_inner_self_eq_norm_sq, hT, hT']
  push_cast
  ring

/-- Lower moments from the sixth one, in a form without roots. -/
theorem integral_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : Ω → ℝ} (hσ : MemLp σ 6 μ) (h0 : ∀ a, 0 ≤ σ a) {m : ℝ} (hm : 0 < m)
    (h6 : ∫ a, σ a^6 ∂μ ≤ m^6) (k : ℕ) (hk : k ≤ 6) :
    Integrable (fun a => σ a^k) μ ∧ ∫ a, σ a^k ∂μ ≤ 2 * m^k := by
  have hi6 : Integrable (fun a => σ a^6) μ := by
    have h := hσ.integrable_norm_pow (p := 6) (by norm_num)
    refine h.congr (ae_of_all _ fun a => ?_)
    simp only [Real.norm_of_nonneg (h0 a)]
  have hpt (a : Ω) : σ a^k * m^(6-k) ≤ σ a^6 + m^6 := by
    have h1 : σ a^6 = σ a^k * σ a^(6-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    have h2 : m^6 = m^k * m^(6-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    rcases le_total (σ a) m with h | h
    · have h3 : σ a^k * m^(6-k) ≤ m^k * m^(6-k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 a) h k) (pow_nonneg hm.le _)
      have h4 := pow_nonneg (h0 a) 6
      linarith
    · have h3 : σ a^k * m^(6-k) ≤ σ a^k * σ a^(6-k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le h _) (pow_nonneg (h0 a) _)
      have h4 := pow_nonneg hm.le 6
      linarith
  have hik : Integrable (fun a => σ a^k) μ := by
    refine ((hi6.add (integrable_const (m^6))).div_const (m^(6-k))).mono'
      (hσ.aestronglyMeasurable.pow k) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (h0 a) _), Pi.add_apply,
      le_div_iff₀ (pow_pos hm _)]
    exact hpt a
  refine ⟨hik, ?_⟩
  have h := integral_mono (hik.mul_const (m^(6-k))) (hi6.add (integrable_const (m^6))) hpt
  rw [integral_mul_const] at h
  have h' : ∫ a, (σ a^6 + m^6) ∂μ = (∫ a, σ a^6 ∂μ) + m^6 := by
    rw [integral_add hi6 (integrable_const _), integral_const, probReal_univ, one_smul]
  simp only [Pi.add_apply] at h
  rw [h'] at h
  have h2 : (2 * m^k) * m^(6-k) = 2 * m^6 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  refine le_of_mul_le_mul_right ?_ (pow_pos hm (6-k))
  rw [h2]
  linarith

/-- The truncated coordinate: it is shorter than the coordinate and differs from it by a term
of the fifth order. -/
theorem cut_bounds (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (z : Amb d) :
    ‖cutCoord χ τ z‖ ≤ ‖z‖ ∧ ‖cutCoord χ τ z‖ ≤ τ/16 ∧
      ‖cutCoord χ τ z - z‖ ≤ (32/τ)^4 * ‖z‖^5 := by
  have h1 : ‖cutCoord χ τ z‖ ≤ ‖z‖ := by
    unfold cutCoord
    rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2
  refine ⟨h1, RegularSizeEstimate.norm_cutCoord_le_upper χ hτ z, ?_⟩
  by_cases h : ‖z‖/τ ≤ 1/32
  · have h0 : cutCoord χ τ z = z := by
      unfold cutCoord
      rw [χ.one _ h, one_smul]
    rw [h0, sub_self, norm_zero]
    positivity
  · have h2 : ‖cutCoord χ τ z - z‖ ≤ ‖z‖ := by
      have he : cutCoord χ τ z - z = (χ.f (‖z‖/τ) - 1) • z := by
        unfold cutCoord
        rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ?_)
      have := χ.bounds (‖z‖/τ)
      constructor <;> linarith
    refine h2.trans ?_
    have h3 : 1 ≤ 32/τ * ‖z‖ := by
      rw [not_le, lt_div_iff₀ hτ] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith
    have h4 : 1 ≤ (32/τ * ‖z‖)^4 := one_le_pow₀ h3
    rw [mul_pow] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
    rw [one_mul] at h5
    exact h5.trans_eq (by ring)

private theorem abs_sqrt_one_sub_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.sqrt (1-u^2) - 1| ≤ u^2 := by
  have h0 : 0 ≤ 1 - u^2 := by nlinarith
  have h1 : Real.sqrt (1-u^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
  have h2 : 1 - u^2 ≤ Real.sqrt (1-u^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : 1 - u^2 ≤ 1 := by nlinarith [sq_nonneg u]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u]

/-- The pointwise expansion of the difference of two truncated spins. -/
theorem spin_diff_pointwise (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {T T' : Amb (d+1)} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (z z' : Amb d) :
    ‖spinAt T e (cutCoord χ τ z) - spinAt T' e' (cutCoord χ τ z')‖^2 ≤
        ‖T-T'‖^2 + ‖e z - e' z'‖^2 + 2 * ⟪T-T', e z - e' z'⟫ + 3 * (‖z‖+‖z'‖)^3 +
          2 * ‖T-T'‖ * (‖z‖+‖z'‖)^2 + 2 * ‖T-T'‖ * (32/τ)^4 * (‖z‖+‖z'‖)^5 +
          2 * (32/τ)^4 * (‖z‖+‖z'‖)^6 ∧
      ‖spinAt T e (cutCoord χ τ z) - spinAt T' e' (cutCoord χ τ z')‖ ≤
        ‖T-T'‖ + 2 * (‖z‖+‖z'‖) := by
  obtain ⟨h1, h2, h3⟩ := cut_bounds χ hτ z
  obtain ⟨h1', h2', h3'⟩ := cut_bounds χ hτ z'
  set u := cutCoord χ τ z with hu
  set u' := cutCoord χ τ z' with hu'
  set δ := T - T' with hδ
  set η := e u - e' u' with hη
  set r := (Real.sqrt (1-‖u‖^2) - 1) • T - (Real.sqrt (1-‖u'‖^2) - 1) • T' with hr
  set σ := ‖z‖ + ‖z'‖ with hσ
  have hz := norm_nonneg z
  have hz' := norm_nonneg z'
  have hu0 := norm_nonneg u
  have hu0' := norm_nonneg u'
  have hu1 : ‖u‖ ≤ 1/16 := h2.trans (by linarith)
  have hu1' : ‖u'‖ ≤ 1/16 := h2'.trans (by linarith)
  have hsplit : spinAt T e u - spinAt T' e' u' = δ + η + r := by
    simp only [spinAt, hδ, hη, hr, sub_smul, one_smul]
    abel
  set ρ := ‖u‖ + ‖u'‖ with hρ
  have hρ1 : ρ ≤ 1 := by linarith
  have hρ0 : 0 ≤ ρ := add_nonneg hu0 hu0'
  have hρσ : ρ ≤ σ := add_le_add h1 h1'
  have hηρ : ‖η‖ ≤ ρ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [e.norm_map, e'.norm_map]
  have hrρ : ‖r‖ ≤ ρ^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hT, hT', mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have a := abs_sqrt_one_sub_le hu0 (hu1.trans (by norm_num))
    have b := abs_sqrt_one_sub_le hu0' (hu1'.trans (by norm_num))
    have c : 0 ≤ ‖u‖ * ‖u'‖ := mul_nonneg hu0 hu0'
    have e1 : ρ^2 = ‖u‖^2 + ‖u'‖^2 + 2 * (‖u‖ * ‖u'‖) := by rw [hρ]; ring
    linarith
  have hρ2 : ρ^2 ≤ ρ := by
    rw [sq]
    exact mul_le_of_le_one_left hρ0 hρ1
  refine ⟨?_, ?_⟩
  swap
  · rw [hsplit]
    refine (norm_add₃_le).trans ?_
    linarith
  rw [hsplit]
  have hexp : ‖δ + η + r‖^2 =
      ‖δ‖^2 + ‖η‖^2 + 2 * ⟪δ, η⟫ + 2 * ⟪δ, r⟫ + (‖r‖^2 + 2 * ⟪η, r⟫) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  -- the terms of the radius
  have hA : ‖r‖^2 + 2 * ⟪η, r⟫ ≤ 3 * σ^3 := by
    have a : ‖r‖^2 ≤ ρ^3 := by
      have := pow_le_pow_left₀ (norm_nonneg r) hrρ 2
      refine this.trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
    have b : ⟪η, r⟫ ≤ ρ^3 := by
      refine (real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul hηρ hrρ (norm_nonneg _) hρ0).trans_eq ?_
      ring
    have c := pow_le_pow_left₀ hρ0 hρσ 3
    linarith
  have hB : 2 * ⟪δ, r⟫ ≤ 2 * ‖δ‖ * σ^2 := by
    have a : ⟪δ, r⟫ ≤ ‖δ‖ * σ^2 :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hrρ.trans (pow_le_pow_left₀ hρ0 hρσ 2)) (norm_nonneg _))
    linarith
  set κ := (32/τ)^4 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h5 : ‖z‖^5 + ‖z'‖^5 ≤ σ^5 := by
    have a : ‖z‖^5 + ‖z'‖^5 ≤ σ^5 := pow_add_pow_le hz hz' (by norm_num)
    exact a
  have hdu : ‖u - z‖ + ‖u' - z'‖ ≤ κ * σ^5 := by
    have := mul_le_mul_of_nonneg_left h5 hκ0
    linarith
  have hC : 2 * ⟪δ, η⟫ ≤ 2 * ⟪δ, e z - e' z'⟫ + 2 * ‖δ‖ * κ * σ^5 := by
    have a : η = (e z - e' z') + (e (u - z) - e' (u' - z')) := by
      rw [hη, map_sub, map_sub]
      abel
    have b : ⟪δ, e (u - z) - e' (u' - z')⟫ ≤ ‖δ‖ * (κ * σ^5) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_sub_le _ _).trans ?_
      rw [e.norm_map, e'.norm_map]
      exact hdu
    rw [a, inner_add_right]
    linarith
  have hD : ‖η‖^2 ≤ ‖e z - e' z'‖^2 + 2 * κ * σ^6 := by
    have a : ‖η‖^2 = ‖u‖^2 - 2 * ⟪e u, e' u'⟫ + ‖u'‖^2 := by
      rw [hη, norm_sub_sq_real, e.norm_map, e'.norm_map]
    have b : ‖e z - e' z'‖^2 = ‖z‖^2 - 2 * ⟪e z, e' z'⟫ + ‖z'‖^2 := by
      rw [norm_sub_sq_real, e.norm_map, e'.norm_map]
    have c : ⟪e z, e' z'⟫ - ⟪e u, e' u'⟫ ≤ κ * σ^6 := by
      have c1 : ⟪e z, e' z'⟫ - ⟪e u, e' u'⟫ =
          -(⟪e (u - z), e' u'⟫ + ⟪e z, e' (u' - z')⟫) := by
        rw [map_sub, map_sub, inner_sub_left, inner_sub_right]
        ring
      have c2 : |⟪e (u - z), e' u'⟫| ≤ κ * ‖z‖^5 * ‖z'‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [e.norm_map, e'.norm_map]
        exact mul_le_mul h3 h1' hu0' (by positivity)
      have c3 : |⟪e z, e' (u' - z')⟫| ≤ ‖z‖ * (κ * ‖z'‖^5) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [e.norm_map, e'.norm_map]
        exact mul_le_mul_of_nonneg_left h3' hz
      have c4 : ‖z‖^5 * ‖z'‖ + ‖z‖ * ‖z'‖^5 ≤ σ^6 := by
        have : σ^6 = ‖z‖^6 + 6 * (‖z‖^5 * ‖z'‖) + 15 * (‖z‖^4 * ‖z'‖^2) +
            20 * (‖z‖^3 * ‖z'‖^3) + 15 * (‖z‖^2 * ‖z'‖^4) + 6 * (‖z‖ * ‖z'‖^5) +
            ‖z'‖^6 := by rw [hσ]; ring
        have p1 : 0 ≤ ‖z‖^5 * ‖z'‖ := by positivity
        have p2 : 0 ≤ ‖z‖ * ‖z'‖^5 := by positivity
        have p3 : 0 ≤ ‖z‖^4 * ‖z'‖^2 := by positivity
        have p4 : 0 ≤ ‖z‖^3 * ‖z'‖^3 := by positivity
        have p5 : 0 ≤ ‖z‖^2 * ‖z'‖^4 := by positivity
        have p6 : 0 ≤ ‖z‖^6 := by positivity
        have p7 : 0 ≤ ‖z'‖^6 := by positivity
        linarith
      have c5 := mul_le_mul_of_nonneg_left c4 hκ0
      rw [c1]
      have := neg_le_abs ⟪e (u - z), e' u'⟫
      have := neg_le_abs ⟪e z, e' (u' - z')⟫
      linarith
    have d1 : ‖u‖^2 ≤ ‖z‖^2 := pow_le_pow_left₀ hu0 h1 2
    have d2 : ‖u'‖^2 ≤ ‖z'‖^2 := pow_le_pow_left₀ hu0' h1' 2
    linarith
  rw [hexp]
  linarith

/-- The second moment of the difference of two coordinate vectors, from the covariances,
P2:L5483–5489. -/
theorem integral_frame_diff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T T' : Amb (d+1)} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {Z Z' : Ω → Amb d} (hZ : MemLp Z 2 μ) (hZ' : MemLp Z' 2 μ)
    {A c₁ c₂ c₁₂ E₁ E₂ E₁₂ : ℝ} (hA : 0 ≤ A)
    (h₁ : ∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e (Z a)⟫ ∂μ) -
        A * c₁ * ⟪u, Bg.spinProj T (Bg.spinProj T v)⟫| ≤ E₁)
    (h₂ : ∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |(∫ a, ⟪u, e' (Z' a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
        A * c₂ * ⟪u, Bg.spinProj T' (Bg.spinProj T' v)⟫| ≤ E₂)
    (h₁₂ : ∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
        A * c₁₂ * ⟪u, Bg.spinProj T (Bg.spinProj T' v)⟫| ≤ E₁₂) :
    ∫ a, ‖e (Z a) - e' (Z' a)‖^2 ∂μ ≤
      A * d * (c₁ + c₂ - 2 * c₁₂) + 2 * A * |c₁₂| * ‖T - T'‖^2 +
        (d+1) * (E₁ + E₂ + 2 * E₁₂) := by
  let b : Fin (d+1) → Amb (d+1) := fun j => EuclideanSpace.single j 1
  have hb (j : Fin (d+1)) : ‖b j‖ ≤ 1 := by simp [b, PiLp.norm_single]
  have hmem (j : Fin (d+1)) (f : Amb d →ₗᵢ[ℝ] Amb (d+1)) {Y : Ω → Amb d} (hY : MemLp Y 2 μ) :
      MemLp (fun a => ⟪b j, f (Y a)⟫) 2 μ :=
    (f.toContinuousLinearMap.comp_memLp' hY).const_inner (b j)
  have hnorm (v : Amb (d+1)) : ‖v‖^2 = ∑ j, ⟪b j, v⟫^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun j _ => by simp [b, EuclideanSpace.inner_single_left]
  have hi (j : Fin (d+1)) : Integrable (fun a => ⟪b j, e (Z a)⟫ * ⟪b j, e (Z a)⟫) μ :=
    (hmem j e hZ).integrable_mul (hmem j e hZ)
  have hi' (j : Fin (d+1)) : Integrable (fun a => ⟪b j, e' (Z' a)⟫ * ⟪b j, e' (Z' a)⟫) μ :=
    (hmem j e' hZ').integrable_mul (hmem j e' hZ')
  have hi'' (j : Fin (d+1)) : Integrable (fun a => ⟪b j, e (Z a)⟫ * ⟪b j, e' (Z' a)⟫) μ :=
    (hmem j e hZ).integrable_mul (hmem j e' hZ')
  have hsplit (j : Fin (d+1)) : ∫ a, ⟪b j, e (Z a) - e' (Z' a)⟫^2 ∂μ =
      (∫ a, ⟪b j, e (Z a)⟫ * ⟪b j, e (Z a)⟫ ∂μ) +
        (∫ a, ⟪b j, e' (Z' a)⟫ * ⟪b j, e' (Z' a)⟫ ∂μ) -
        2 * ∫ a, ⟪b j, e (Z a)⟫ * ⟪b j, e' (Z' a)⟫ ∂μ := by
    have s1 : Integrable (fun a => ⟪b j, e (Z a)⟫ * ⟪b j, e (Z a)⟫ +
        ⟪b j, e' (Z' a)⟫ * ⟪b j, e' (Z' a)⟫) μ := (hi j).add (hi' j)
    have s2 : Integrable (fun a => 2 * (⟪b j, e (Z a)⟫ * ⟪b j, e' (Z' a)⟫)) μ :=
      (hi'' j).const_mul 2
    rw [← integral_const_mul, ← integral_add (hi j) (hi' j), ← integral_sub s1 s2]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [inner_sub_right]
    ring
  have htot : ∫ a, ‖e (Z a) - e' (Z' a)‖^2 ∂μ = ∑ j, ∫ a, ⟪b j, e (Z a) - e' (Z' a)⟫^2 ∂μ := by
    rw [← integral_finsetSum]
    · exact integral_congr_ae (ae_of_all _ fun a => hnorm _)
    · intro j _
      have := (hmem j e hZ).sub (hmem j e' hZ')
      refine this.integrable_sq.congr (ae_of_all _ fun a => ?_)
      dsimp only [Pi.sub_apply]
      rw [inner_sub_right]
  have hbound (j : Fin (d+1)) : ∫ a, ⟪b j, e (Z a) - e' (Z' a)⟫^2 ∂μ ≤
      A * c₁ * ⟪b j, Bg.spinProj T (Bg.spinProj T (b j))⟫ +
      A * c₂ * ⟪b j, Bg.spinProj T' (Bg.spinProj T' (b j))⟫ -
      2 * (A * c₁₂ * ⟪b j, Bg.spinProj T (Bg.spinProj T' (b j))⟫) + (E₁ + E₂ + 2 * E₁₂) := by
    have a1 := (abs_le.mp (h₁ (b j) (b j) (hb j) (hb j))).2
    have a2 := (abs_le.mp (h₂ (b j) (b j) (hb j) (hb j))).2
    have a3 := (abs_le.mp (h₁₂ (b j) (b j) (hb j) (hb j))).1
    rw [hsplit]
    linarith
  rw [htot]
  refine (sum_le_sum fun j _ => hbound j).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, b, sum_inner_spinProj hT hT,
    sum_inner_spinProj hT' hT', sum_inner_spinProj hT hT', sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, real_inner_self_eq_norm_sq, hT, hT']
  push_cast
  have hc : ⟪T, T'⟫ = 1 - ‖T - T'‖^2 / 2 := by
    rw [norm_sub_sq_real, hT, hT']
    ring
  have hc1 : |⟪T, T'⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [hT, hT', one_mul])
  have h0 : 0 ≤ 1 - ⟪T, T'⟫^2 := by
    have := (sq_le_one_iff_abs_le_one _).mpr hc1
    linarith
  have h1 : 1 - ⟪T, T'⟫^2 ≤ ‖T - T'‖^2 := by
    have h2 : ‖T - T'‖^2 = 2 - 2 * ⟪T, T'⟫ := by rw [hc]; ring
    have h3 := (abs_le.mp hc1).2
    nlinarith
  have h4 : A * c₁₂ * (1 - ⟪T, T'⟫^2) ≤ A * |c₁₂| * ‖T - T'‖^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self c₁₂) hA)
      h0).trans ?_
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (abs_nonneg _))
  nlinarith

/-- The second and fourth moments of the difference of two spins of the regular law,
P2:L5480–5491. `V` bounds the second moment of the difference of the coordinate vectors. -/
theorem integral_spin_diff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {T T' : Amb (d+1)} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {Z Z' : Ω → Amb d} (hZ : MemLp Z 6 μ) (hZ' : MemLp Z' 6 μ)
    {m V μ₁ : ℝ} (hm : 0 < m) (h6 : ∫ a, (‖Z a‖ + ‖Z' a‖)^6 ∂μ ≤ m^6)
    (hV : ∫ a, ‖e (Z a) - e' (Z' a)‖^2 ∂μ ≤ V)
    (h1 : ‖∫ a, Z a ∂μ‖ + ‖∫ a, Z' a ∂μ‖ ≤ μ₁) :
    (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^2 ∂μ) ≤
        ‖T-T'‖^2 + V + 2 * ‖T-T'‖ * μ₁ + 6 * m^3 + 4 * ‖T-T'‖ * m^2 +
          4 * ‖T-T'‖ * (32/τ)^4 * m^5 + 4 * (32/τ)^4 * m^6 ∧
      (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^4 ∂μ) ≤
        8 * ‖T-T'‖^4 + 256 * m^4 := by
  set σ : Ω → ℝ := fun a => ‖Z a‖ + ‖Z' a‖ with hσ
  have hσ6 : MemLp σ 6 μ := hZ.norm.add hZ'.norm
  have hσ0 (a : Ω) : 0 ≤ σ a := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow := integral_pow_le hσ6 hσ0 hm h6
  set X : Ω → ℝ := fun a =>
    ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖ with hX
  have hcut : Continuous (cutCoord (d := d) χ τ) := by
    unfold cutCoord
    exact (χ.smooth.continuous.comp (continuous_norm.div_const _)).smul continuous_id
  have hspin (S : Amb (d+1)) (f : Amb d →ₗᵢ[ℝ] Amb (d+1)) :
      Continuous fun z : Amb d => spinAt S f (cutCoord χ τ z) := by
    unfold spinAt
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (hcut.norm.pow 2))).smul
      continuous_const).add (f.continuous.comp hcut)
  have hXm : AEStronglyMeasurable X μ :=
    (((hspin T e).comp_aestronglyMeasurable hZ.aestronglyMeasurable).sub
      ((hspin T' e').comp_aestronglyMeasurable hZ'.aestronglyMeasurable)).norm
  have hpt (a : Ω) := spin_diff_pointwise χ hτ hτ1 hT hT' e e' (Z a) (Z' a)
  have h4 (a : Ω) : X a^4 ≤ 8 * ‖T-T'‖^4 + 128 * σ a^4 := by
    have h : X a ≤ ‖T-T'‖ + 2 * σ a := (hpt a).2
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 4
    refine h'.trans ?_
    have := add_pow_le (norm_nonneg (T-T')) (mul_nonneg two_pos.le (hσ0 a)) 4
    refine this.trans_eq ?_
    ring
  have hX4 : Integrable (fun a => X a^4) μ := by
    refine ((integrable_const (8 * ‖T-T'‖^4)).add ((hpow 4 (by norm_num)).1.const_mul 128)).mono'
      (hXm.pow 4) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact h4 a
  have hX2 : Integrable (fun a => X a^2) μ := by
    have hXb (a : Ω) : ‖X a^2‖ ≤ 1 + X a^4 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (X a^2 - 1)]
    exact ((integrable_const 1).add hX4).mono' (hXm.pow 2) (ae_of_all _ hXb)
  constructor
  swap
  · have h := integral_mono hX4 ((integrable_const (8 * ‖T-T'‖^4)).add
      ((hpow 4 (by norm_num)).1.const_mul 128)) h4
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) ((hpow 4 (by norm_num)).1.const_mul 128),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h
    have := (hpow 4 (by norm_num)).2
    change ∫ a, X a^4 ∂μ ≤ _
    linarith
  -- the second moment
  have hZ2 : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hZ2' : MemLp Z' 2 μ := hZ'.mono_exponent (by norm_num)
  have hD : MemLp (fun a => e (Z a) - e' (Z' a)) 2 μ :=
    (e.toContinuousLinearMap.comp_memLp' hZ2).sub (e'.toContinuousLinearMap.comp_memLp' hZ2')
  have i1 : Integrable (fun a => ‖e (Z a) - e' (Z' a)‖^2) μ :=
    hD.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun a => ⟪T-T', e (Z a) - e' (Z' a)⟫) μ :=
    (hD.integrable one_le_two).const_inner (T-T')
  set δ := ‖T-T'‖ with hδ
  set κ := (32/τ)^4 with hκ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hκ0 : 0 ≤ κ := by positivity
  set R : Ω → ℝ := fun a => 3 * σ a^3 + 2 * δ * σ a^2 + 2 * δ * κ * σ a^5 + 2 * κ * σ a^6 with hR
  have j3 : Integrable (fun a => 3 * σ a^3) μ := (hpow 3 (by norm_num)).1.const_mul _
  have j2 : Integrable (fun a => 2 * δ * σ a^2) μ := (hpow 2 (by norm_num)).1.const_mul _
  have j5 : Integrable (fun a => 2 * δ * κ * σ a^5) μ := (hpow 5 (by norm_num)).1.const_mul _
  have j6 : Integrable (fun a => 2 * κ * σ a^6) μ := (hpow 6 le_rfl).1.const_mul _
  have j32 : Integrable (fun a => 3 * σ a^3 + 2 * δ * σ a^2) μ := j3.add j2
  have j325 : Integrable (fun a => 3 * σ a^3 + 2 * δ * σ a^2 + 2 * δ * κ * σ a^5) μ := j32.add j5
  have iR : Integrable R μ := j325.add j6
  have hRb : ∫ a, R a ∂μ ≤ 6 * m^3 + 4 * δ * m^2 + 4 * δ * κ * m^5 + 4 * κ * m^6 := by
    have e1 : ∫ a, R a ∂μ = 3 * (∫ a, σ a^3 ∂μ) + 2 * δ * (∫ a, σ a^2 ∂μ) +
        2 * δ * κ * (∫ a, σ a^5 ∂μ) + 2 * κ * (∫ a, σ a^6 ∂μ) := by
      change ∫ a, (3 * σ a^3 + 2 * δ * σ a^2 + 2 * δ * κ * σ a^5 + 2 * κ * σ a^6) ∂μ = _
      rw [integral_add j325 j6, integral_add j32 j5, integral_add j3 j2]
      simp only [integral_const_mul]
    have a3 := mul_le_mul_of_nonneg_left (hpow 3 (by norm_num)).2 (by norm_num : (0 : ℝ) ≤ 3)
    have a2 := mul_le_mul_of_nonneg_left (hpow 2 (by norm_num)).2
      (mul_nonneg two_pos.le hδ0)
    have a5 := mul_le_mul_of_nonneg_left (hpow 5 (by norm_num)).2
      (mul_nonneg (mul_nonneg two_pos.le hδ0) hκ0)
    have a6 := mul_le_mul_of_nonneg_left (hpow 6 le_rfl).2 (mul_nonneg two_pos.le hκ0)
    rw [e1]
    linarith
  have hx (a : Ω) : X a^2 ≤
      δ^2 + ‖e (Z a) - e' (Z' a)‖^2 + 2 * ⟪T-T', e (Z a) - e' (Z' a)⟫ + R a := by
    have h := (hpt a).1
    refine h.trans_eq ?_
    simp only [hR, hσ, hδ, hκ]
    ring
  have k1 : Integrable (fun a => δ^2 + ‖e (Z a) - e' (Z' a)‖^2) μ := (integrable_const _).add i1
  have k2 : Integrable (fun a => 2 * ⟪T-T', e (Z a) - e' (Z' a)⟫) μ := i2.const_mul 2
  have k12 : Integrable (fun a => δ^2 + ‖e (Z a) - e' (Z' a)‖^2 +
      2 * ⟪T-T', e (Z a) - e' (Z' a)⟫) μ := k1.add k2
  have k : Integrable (fun a => δ^2 + ‖e (Z a) - e' (Z' a)‖^2 +
      2 * ⟪T-T', e (Z a) - e' (Z' a)⟫ + R a) μ := k12.add iR
  have h := integral_mono hX2 k hx
  rw [integral_add k12 iR, integral_add k1 k2, integral_add (integrable_const _) i1,
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  have hinner : ∫ a, ⟪T-T', e (Z a) - e' (Z' a)⟫ ∂μ ≤ δ * μ₁ := by
    have hz : Integrable Z μ := hZ2.integrable one_le_two
    have hz' : Integrable Z' μ := hZ2'.integrable one_le_two
    have ez : Integrable (fun a => e (Z a)) μ := e.toContinuousLinearMap.integrable_comp hz
    have ez' : Integrable (fun a => e' (Z' a)) μ := e'.toContinuousLinearMap.integrable_comp hz'
    rw [integral_inner (hD.integrable one_le_two), integral_sub ez ez']
    have c1 : ∫ a, e (Z a) ∂μ = e (∫ a, Z a ∂μ) :=
      e.toContinuousLinearMap.integral_comp_comm hz
    have c2 : ∫ a, e' (Z' a) ∂μ = e' (∫ a, Z' a ∂μ) :=
      e'.toContinuousLinearMap.integral_comp_comm hz'
    rw [c1, c2]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hδ0)
    refine (norm_sub_le _ _).trans ?_
    rw [e.norm_map, e'.norm_map]
    exact h1
  change ∫ a, X a^2 ∂μ ≤ _
  linarith

end SigmaModel.TiltGrowthMeans
