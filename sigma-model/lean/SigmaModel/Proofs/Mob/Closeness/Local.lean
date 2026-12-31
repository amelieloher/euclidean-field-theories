module

public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mass.MeanChord.Geometry
public import Mathlib.Analysis.Calculus.MeanValue
public import SigmaModel.Proofs.Mob.Closeness.PowerMoment

/-! Local normalization and finite averaging estimates for L5297–L5307. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobClose

theorem normalize_lipschitz {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b : ℝ} (hc : 0 < c) (hb : 1 < b) (hs : 3 * c * mobEpsilon b < 1 / 2)
    (x y : Amb n) :
    ‖mobNormalize ρ c b x - mobNormalize ρ c b y‖ ≤
      (1 - 3 * c * mobEpsilon b)⁻¹ * ‖x - y‖ := by
  obtain ⟨hsm, hn⟩ := MobNormalizer.proof.2 n ρ hρ c b hc hb hs
  let K : ℝ≥0 := ⟨(1 - 3 * c * mobEpsilon b)⁻¹, inv_nonneg.mpr (by linarith)⟩
  have h := lipschitzWith_of_nnnorm_fderiv_le (C := K) (hsm.differentiable (by simp))
    (fun z => by exact_mod_cast (hn z).2.1)
  have hk : (K : ℝ) = (1 - 3 * c * mobEpsilon b)⁻¹ := rfl
  simpa only [dist_eq_norm, hk] using h.dist_le_mul x y

/-- The local normalization is exact when the direction test has a small length defect.
The bound holds at a zero vector as well. -/
theorem normalize_radial_error {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b v r : ℝ} (hc : 0 < c) (hb : 1 < b) (hs : 3 * c * mobEpsilon b < 1 / 2)
    (hv : 1 - c * mobEpsilon b ≤ v) (hr : 0 < r) (x : Amb n) :
    ‖mobNormalize ρ c b (v • x) - ‖x‖⁻¹ • x‖ ≤
      2 * (‖x - ‖x‖⁻¹ • x‖ / (c * mobEpsilon b)) ^ r := by
  let a := c * mobEpsilon b
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have ha' : a < 1 / 6 := by dsimp [a]; linarith
  have hvp : 0 < v := by change 1 - a ≤ v at hv; linarith
  obtain ⟨_, hn⟩ := MobNormalizer.proof.2 n ρ hρ c b hc hb hs
  by_cases hx : x = 0
  · simp [hx, mobNormalize, Real.zero_rpow hr.ne']
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hgood : ‖x - ‖x‖⁻¹ • x‖ ≤ a
  · have hnorm : 1 - a ≤ ‖x‖ := by
      have h := norm_sub_norm_le (‖x‖⁻¹ • x) x
      rw [he, norm_sub_rev] at h
      linarith
    have hprod : 1 - 2 * a ≤ ‖v • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hvp.le]
      have h := mul_le_mul hv hnorm (by linarith : 0 ≤ 1 - a) hvp.le
      nlinarith only [h, sq_nonneg a]
    rw [(hn (v • x)).2.2 (by simpa [a, mul_assoc] using hprod),
      normalized_pos_smul x hvp, sub_self, norm_zero]
    positivity
  · have hbig : 1 ≤ ‖x - ‖x‖⁻¹ • x‖ / a :=
      (le_div_iff₀ ha).2 (by linarith)
    calc
      _ ≤ ‖mobNormalize ρ c b (v • x)‖ + ‖‖x‖⁻¹ • x‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [he]; linarith [(hn (v • x)).1]
      _ ≤ _ := by
        have h := Real.one_le_rpow hbig hr.le
        change 1 ≤ (‖x - ‖x‖⁻¹ • x‖ / (c * mobEpsilon b)) ^ r at h
        linarith

/-- A high moment of the length defect controls the normalization error at any lower moment. -/
theorem normalize_radial_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b v r p C : ℝ} (hc : 0 < c) (hb : 1 < b) (hs : 3 * c * mobEpsilon b < 1 / 2)
    (hv : 1 - c * mobEpsilon b ≤ v) (hr : 0 < r) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (x : Ω → Amb n) (hx : Measurable x)
    (h : eLpNorm (fun q => x q - ‖x q‖⁻¹ • x q) (ENNReal.ofReal (p * r)) μ ≤
      ENNReal.ofReal C) :
    eLpNorm (fun q => mobNormalize ρ c b (v • x q) - ‖x q‖⁻¹ • x q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * (C / (c * mobEpsilon b)) ^ r) := by
  let a := c * mobEpsilon b
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  let f := fun q => x q - ‖x q‖⁻¹ • x q
  let g := fun q => mobNormalize ρ c b (v • x q) - ‖x q‖⁻¹ • x q
  have hf : Measurable f := hx.sub (hx.norm.inv.smul hx)
  have hg : Measurable g := by
    have hm : Measurable (fun q => v • x q) := (measurable_const (a := v)).smul hx
    have hn := (MobNormalizer.proof.2 n ρ hρ c b hc hb hs).1.continuous.measurable
    exact (hn.comp hm).sub (hx.norm.inv.smul hx)
  have hpt (q : Ω) : ‖g q‖ ≤ (2 * a⁻¹ ^ r) * ‖f q‖ ^ r := by
    have hk := normalize_radial_error hρ hc hb hs hv hr (x q)
    change ‖g q‖ ≤ 2 * (‖f q‖ / a) ^ r at hk
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr ha.le)] at hk
    linarith only [hk, show (2 * a⁻¹ ^ r) * ‖f q‖ ^ r = 2 * (‖f q‖ ^ r * a⁻¹ ^ r) by ring]
  have hmain := power_majorant hf.aestronglyMeasurable hg.aestronglyMeasurable hp hr
    (show 0 ≤ 2 * a⁻¹ ^ r by positivity) hC hpt h
  refine hmain.trans_eq ?_
  congr 1
  rw [div_eq_mul_inv, Real.mul_rpow hC (inv_nonneg.mpr ha.le)]
  ring

end SigmaModel.MobClose


