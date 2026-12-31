module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Radial scaling bounds used in `MobNormalizer.Stmt` at L5301. -/

public section

namespace SigmaModel.MobNormalizer

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem radial_ordered {D : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ r ≥ 0, δ ≤ D r)
    (hr : ∀ r ≥ 0, r ≤ D r)
    (hinc : ∀ r s, 0 ≤ r → r ≤ s → D r ≤ D s ∧ D s ≤ D r + (s - r))
    {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    ‖(D ‖x‖)⁻¹ • x - (D ‖y‖)⁻¹ • y‖ ≤ δ⁻¹ * ‖x - y‖ := by
  have hx := hD ‖x‖ (norm_nonneg x)
  have hy := hD ‖y‖ (norm_nonneg y)
  have hxp : 0 < D ‖x‖ := hδ.trans_le hx
  have hyp : 0 < D ‖y‖ := hδ.trans_le hy
  have hi := hinc ‖x‖ ‖y‖ (norm_nonneg x) hxy
  have hratio : ‖x‖ / D ‖x‖ ≤ ‖y‖ / D ‖y‖ := by
    apply (div_le_div_iff₀ hxp hyp).2
    have h₁ := mul_le_mul_of_nonneg_left hi.2 (norm_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_right (hr ‖x‖ (norm_nonneg x)) (sub_nonneg.mpr hxy)
    nlinarith only [h₁, h₂]
  let a := (D ‖x‖)⁻¹
  let b := (D ‖y‖)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hxp.le
  have hb : 0 ≤ b := inv_nonneg.mpr hyp.le
  have hab : b ≤ a := inv_anti₀ hxp hi.1
  have haδ : a ≤ δ⁻¹ := inv_anti₀ hδ hx
  have hbδ : b ≤ δ⁻¹ := inv_anti₀ hδ hy
  have hrad : a * ‖x‖ ≤ b * ‖y‖ := by
    simpa [a, b, div_eq_mul_inv, mul_comm] using hratio
  have hrad' : a * ‖x‖ ^ 2 ≤ b * ‖y‖ ^ 2 := by
    have h := mul_le_mul hrad hxy (norm_nonneg x) (mul_nonneg hb (norm_nonneg y))
    nlinarith only [h]
  have hcross := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
    (sub_nonpos.mpr hrad')
  have hcoef : a * b ≤ (δ⁻¹) ^ 2 := by
    simpa [pow_two] using mul_le_mul haδ hbδ hb (inv_nonneg.mpr hδ.le)
  change ‖a • x - b • y‖ ≤ δ⁻¹ * ‖x - y‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _))).1
  calc
    ‖a • x - b • y‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 + (a - b) * (a * ‖x‖ ^ 2 - b * ‖y‖ ^ 2) := by
      simp only [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      ring
    _ ≤ a * b * ‖x - y‖ ^ 2 := by linarith
    _ ≤ (δ⁻¹ * ‖x - y‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- A radial normalization is Lipschitz with constant `δ⁻¹` when its denominator
dominates both `δ` and the radius, and has increasing increments at most one. -/
theorem radial_norm_sub_le {D : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ r ≥ 0, δ ≤ D r)
    (hr : ∀ r ≥ 0, r ≤ D r)
    (hinc : ∀ r s, 0 ≤ r → r ≤ s → D r ≤ D s ∧ D s ≤ D r + (s - r))
    (x y : E) :
    ‖(D ‖x‖)⁻¹ • x - (D ‖y‖)⁻¹ • y‖ ≤ δ⁻¹ * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact radial_ordered hδ hD hr hinc h
  · rw [norm_sub_rev ((D ‖x‖)⁻¹ • x), norm_sub_rev x]
    exact radial_ordered hδ hD hr hinc h

/-- A smooth nonzero scalar denominator that is constant near zero gives a smooth
radial rescaling on the whole inner product space. -/
theorem radial_contDiff {D : ℝ → ℝ} {m : WithTop ℕ∞}
    (hD : ContDiff ℝ m D) (hpos : ∀ r ≥ 0, D r ≠ 0)
    {u δ : ℝ} (hu : 0 < u) (hconst : ∀ r, 0 ≤ r → r < u → D r = δ) :
    ContDiff ℝ m (fun x : E => (D ‖x‖)⁻¹ • x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hs : ContDiffAt ℝ m (fun x : E => δ⁻¹ • x) 0 :=
      contDiffAt_const.smul contDiffAt_id
    apply hs.congr_of_eventuallyEq
    have he : ∀ᶠ x : E in 𝓝 0, ‖x‖ < u :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hu)
    filter_upwards [he] with x hx
    rw [hconst ‖x‖ (norm_nonneg _) hx]
  · exact ((hD.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)).inv
      (hpos ‖x‖ (norm_nonneg _))).smul contDiffAt_id


end SigmaModel.MobNormalizer
