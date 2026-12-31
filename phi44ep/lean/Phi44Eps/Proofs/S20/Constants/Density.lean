module

public import Phi44Eps.Proofs.S20.Constants.Riemann
public import Phi44Eps.Proofs.S20.Constants.Symbols
public import Phi44Eps.Proofs.S20.Constants.TimeKernel
public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Constants.Profiles
import Phi44Eps.Proofs.S20.Constants.Region
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The densities of the two integrals (Lemma 20.12, e.lower.density)

Paper `paper/phi44eps.tex`, lines 9142–9166. `density B = 6 α g_*² Ξ^{2ε} I(1)`. The integrand of `𝓘₁`, with integrals in place of the sums over the momenta, is `density B` up to the relative error `levelErr`; that of `𝓘₂` at `(t,t')`, `t ≤ t'`,
is `density B · timeKer ε (t'-t)`, with an error that decays in `t' - t`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

/-- `6 α g_*² Ξ^{2ε}`. -/
@[expose] noncomputable def coef (B : LowerBlock) : ℝ := 6 * B.α * B.gStar ^ 2 * B.Ξ ^ (2 * B.ε)

/-- The number (e.lower.density). -/
@[expose] noncomputable def density (B : LowerBlock) : ℝ := coef B * diagramIntegral B.α 1

theorem coef_nonneg {B : LowerBlock} (hB : Valid B) : 0 ≤ coef B := by
  have := (alpha_bounds hB.ε_pos hB.ε_le).1
  have := hB.two_le
  unfold coef; positivity

section

variable {B : LowerBlock} (hB : Valid B)
include hB

/-- `σ_{t'} = σ_t e^{(ε-α)(t'-t)}`. -/
theorem sigma_eq (t t' : ℝ) : B.σ t' = B.σ t * Real.exp ((B.ε - B.α) * (t' - t)) := by
  have hl := B.len_pos hB.r_pos t
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  have h1 : B.len t' = B.len t * Real.exp (-(t' - t)) := by rw [len_eq_mul B t' t, neg_sub]
  rw [LowerBlock.σ, LowerBlock.σ, h1, ← mul_assoc B.Ξ, Real.mul_rpow hl.le (Real.exp_pos _).le, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul,
    show (B.ε - B.α) * (t' - t) = -(t' - t) * -B.ε + -(t' - t) * B.α by ring, Real.exp_add]
  ring

private theorem power_identity (t : ℝ) : (B.len t ^ (-B.ε)) ^ 2 * (((B.Ξ * B.len t) ^ B.α) ^ 4 * ((B.Ξ * B.len t) ^ 6)⁻¹) = B.Ξ ^ (2 * B.ε) := by
  have hl := B.len_pos hB.r_pos t
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  have hM : 0 < B.Ξ * B.len t := by positivity
  have h1 : ((B.Ξ * B.len t) ^ B.α) ^ 4 * ((B.Ξ * B.len t) ^ 6)⁻¹ = B.Ξ ^ (2 * B.ε) * B.len t ^ (2 * B.ε) := by
    rw [← Real.mul_rpow hΞ.le hl.le, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_natCast (B.Ξ * B.len t) 6, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
    congr 1
    unfold LowerBlock.α alphaExp; push_cast; ring
  have h2 : (B.len t ^ (-B.ε)) ^ 2 * B.len t ^ (2 * B.ε) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl, show -B.ε * ((2 : ℕ) : ℝ) + 2 * B.ε = 0 by push_cast; ring, Real.rpow_zero]
  rw [h1]
  linear_combination B.Ξ ^ (2 * B.ε) * h2

private theorem two_sigma_one (t : ℝ) : 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * (((B.Ξ * B.len t) ^ B.α) ^ 3 * ((B.Ξ * B.len t) ^ 6)⁻¹) = coef B := by
  rw [coef, ← power_identity hB t, LowerBlock.σ]; ring

private theorem two_sigma_two (t t' : ℝ) : 2 * (B.σ t * B.σ t') * (((B.Ξ * B.len t) ^ B.α) ^ 2 * ((B.Ξ * B.len t) ^ 6)⁻¹) =
    3 * B.α * coef B * Real.exp ((B.ε - B.α) * (t' - t)) := by
  rw [sigma_eq hB t t', coef, ← power_identity hB t, LowerBlock.σ]; ring

private theorem zone_psi (hΞ4 : 4 ≤ B.Ξ) {t : ℝ} (hr : B.Ξ ≤ B.len t) :
    let M := B.Ξ * B.len t
    let a := lift M (M ^ B.α)⁻¹ (B.symPsi t t)
    zoneInt (B.symPsi t t) (B.symPsi t t) (B.symPsi t t) = (2 * Real.pi)⁻¹ ^ 6 * ((M ^ B.α) ^ 3 * (M ^ 6)⁻¹) * ∫ q : Space × Space, a q.1 * a q.2 * a (q.1 + q.2) := by
  intro M a
  have hM : 0 < M := mul_pos (by linarith) (B.len_pos hB.r_pos t)
  have hm : M ^ B.α ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have h0 (X : ℝ) (h : B.symF t X = 0) : B.symPsi t t X = 0 := by simp [LowerBlock.symPsi, h]
  have h := zone_integral hB hΞ4 hr (M ^ B.α)⁻¹ (M ^ B.α)⁻¹ (M ^ B.α)⁻¹ _ _ (B.symPsi t t) h0 h0
  rw [zoneInt, mul_assoc, mul_assoc ((M ^ B.α) ^ 3), ← h]
  field_simp

private theorem zone_cov (hΞ4 : 4 ≤ B.Ξ) {t t' : ℝ} (htt : t ≤ t') (hr : B.Ξ ≤ B.len t) :
    let M := B.Ξ * B.len t
    let a := lift M (M ^ B.α)⁻¹ (B.symCovU t t')
    let b := lift M 1 (B.symk t * B.symk t')
    zoneInt (B.symCovU t t') (B.symCovU t t') (B.symk t * B.symk t') =
      (2 * Real.pi)⁻¹ ^ 6 * ((M ^ B.α) ^ 2 * (M ^ 6)⁻¹) * ∫ q : Space × Space, a q.1 * a q.2 * b (q.1 + q.2) := by
  intro M a b
  have hM : 0 < M := mul_pos (by linarith) (B.len_pos hB.r_pos t)
  have hm : M ^ B.α ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have h0 (X : ℝ) (h : B.symF t X = 0) : B.symCovU t t' X = 0 := by simp [LowerBlock.symCovU, min_eq_left htt, h]
  have h := zone_integral hB hΞ4 hr (M ^ B.α)⁻¹ (M ^ B.α)⁻¹ 1 _ _ (B.symk t * B.symk t') h0 h0
  rw [zoneInt, mul_assoc, mul_assoc ((M ^ B.α) ^ 2), ← h]
  field_simp

end

private theorem pi_factor : 0 ≤ (2 * Real.pi)⁻¹ ^ 6 ∧ (2 * Real.pi)⁻¹ ^ 6 ≤ 1 := by
  have h : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)⟩

/-- The integrand of `𝓘₁` (line 9158) and that of `𝓘₂` (line 9166). -/
theorem exists_density : ∃ K : ℝ, 0 < K ∧ ∀ B : LowerBlock, Valid B → 4 ≤ B.Ξ → ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → B.Ξ ≤ B.len t →
    |2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * zoneInt (B.symPsi t t) (B.symPsi t t) (B.symPsi t t) - density B| ≤ coef B * (K * levelErr B t) ∧
    |2 * (B.σ t * B.σ t') * zoneInt (B.symCovU t t') (B.symCovU t t') (B.symk t * B.symk t') - density B * timeKer B.ε (t' - t)| ≤
      coef B * (K * (Real.exp ((B.ε - B.α) * (t' - t)) * (levelErr B t + B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)))) := by
  obtain ⟨c, hc, hclose⟩ := exists_closeTo
  obtain ⟨K, hK, hcomp⟩ := exists_triple_compare (max c 16) (hc.trans (le_max_left _ _))
  have hc16 : c ≤ max c 16 := le_max_left _ _
  refine ⟨5 * K * (c + 4), by positivity, fun B hB hΞ4 t t' ht htt hr => ?_⟩
  have hΞ : 0 < B.Ξ := by linarith
  obtain ⟨a1, a2⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hL := levelErr_nonneg hB t
  have hA := coef_nonneg hB
  obtain ⟨p0, p1⟩ := pi_factor
  have hη0 : 0 < B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have hηL : B.Ξ ^ (-(1 / 2) : ℝ) ≤ levelErr B t := by
    have : 0 ≤ B.Ξ ^ 3 * Real.exp (-t) := by positivity
    unfold levelErr; linarith
  have hT : 1 / B.Ξ ^ (1 / 2 : ℝ) = B.Ξ ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_neg hΞ.le, one_div]
  obtain ⟨h1, h2, h3⟩ := hclose B hB t t' ht htt hr (continuousOn_symPsi hB.ε_pos hB.ε_le hB.r_pos t) (continuousOn_symCovU hB.ε_pos hB.ε_le hB.r_pos t t')
    ((continuousOn_symk hB.ε_pos hB.ε_le hB.r_pos t).mul (continuousOn_symk hB.ε_pos hB.ε_le hB.r_pos t'))
  have up {δ β T : ℝ} {a b : Space → ℝ} (hb : ∀ q, 0 ≤ b q) (h : CloseTo c δ β T a b) : CloseTo (max c 16) δ β T a b :=
    ⟨h.measurable_left, h.measurable_right, h.nonneg, fun q hq => (h.le q hq).trans (mul_le_mul_of_nonneg_right hc16 (hb q)), fun q hq =>
      (h.sub_le q hq).trans (mul_le_mul_of_nonneg_right (by unfold relErr; split_ifs <;> linarith) (hb q))⟩
  have hu : 1 ≤ Real.exp (t' - t) := Real.one_le_exp (by linarith)
  have hv : 0 < Real.exp (-(B.α * (t' - t))) := Real.exp_pos _
  have hdom (p : Space × Space) : 16 * dom (alphaExp B.ε) p ≤ max c 16 * dom (alphaExp B.ε) p := mul_le_mul_of_nonneg_right (le_max_right _ _) (dom_nonneg _ p)
  have hI : diagramIntegral B.α 1 = (2 * Real.pi)⁻¹ ^ 6 * ∫ p, diagramIntegrand (alphaExp B.ε) 1 p := by
    rw [diagramIntegral, inv_pow, div_eq_inv_mul]; rfl
  constructor
  · have h4 := hcomp B.ε hB.ε_pos hB.ε_le _ _ _ (by positivity) (by positivity) (by positivity) _ _ _ _ _ _ (up (profOne_nonneg _ _) h1) (up (profOne_nonneg _ _) h1)
      (up (profOne_nonneg _ _) h1) (profOne_nonneg _ _) (profOne_nonneg _ _) (profOne_nonneg _ _) fun p _ _ _ => (profOne_three_le (by linarith) le_rfl p).trans (hdom p)
    simp only [profOne_three] at h4
    have hz := zone_psi hB hΞ4 hr
    dsimp only at hz
    rw [hz, density, hI]
    set a := lift (B.Ξ * B.len t) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symPsi t t)
    set I₁ := ∫ q : Space × Space, a q.1 * a q.2 * a (q.1 + q.2)
    set I₀ := ∫ p, diagramIntegrand (alphaExp B.ε) 1 p
    have h5 : 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * ((2 * Real.pi)⁻¹ ^ 6 * (((B.Ξ * B.len t) ^ B.α) ^ 3 * ((B.Ξ * B.len t) ^ 6)⁻¹) * I₁) -
        coef B * ((2 * Real.pi)⁻¹ ^ 6 * I₀) = coef B * ((2 * Real.pi)⁻¹ ^ 6 * (I₁ - I₀)) := by
      linear_combination ((2 * Real.pi)⁻¹ ^ 6 * I₁) * two_sigma_one hB t
    rw [h5, abs_mul, abs_of_nonneg hA, abs_mul, abs_of_nonneg p0]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) p1).trans (h4.trans ?_)) hA
    rw [hT, mul_assoc, mul_assoc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    nlinarith
  · have h4 := hcomp B.ε hB.ε_pos hB.ε_le _ _ _ (by positivity) (by positivity) (by positivity) _ _ _ _ _ _ (up (profOne_nonneg _ _) h2) (up (profOne_nonneg _ _) h2)
      (up (profZero_nonneg _ _) h3) (profOne_nonneg _ _) (profOne_nonneg _ _) (profZero_nonneg _ _) fun p _ _ hp =>
        (profOne_two_le (by linarith) (by linarith) hp).trans (hdom p)
    have h6 := integral_two hB.ε_pos hB.ε_le (show 0 < 1 + Real.exp (-(B.α * (t' - t))) by positivity)
    change ∫ p : Space × Space, profOne B.α _ p.1 * profOne B.α _ p.2 * profZero B.α _ (p.1 + p.2) = _ at h6
    rw [h6] at h4
    have hz := zone_cov hB hΞ4 htt hr
    dsimp only at hz
    rw [hz, density, hI, timeKer]
    set a := lift (B.Ξ * B.len t) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symCovU t t')
    set b := lift (B.Ξ * B.len t) 1 (B.symk t * B.symk t')
    set I₁ := ∫ q : Space × Space, a q.1 * a q.2 * b (q.1 + q.2)
    set I₀ := ∫ p, diagramIntegrand (alphaExp B.ε) 1 p
    change |_ - (6 / B.α - 3) / 3 * (1 + Real.exp (-(B.α * (t' - t)))) ^ (2 - 6 / B.α) * I₀| ≤ _ at h4
    change |_ - _ * ((6 - 3 * B.α) * Real.exp ((B.ε - B.α) * (t' - t)) * (1 + Real.exp (-(B.α * (t' - t)))) ^ (2 - 6 / B.α))| ≤ _
    set V := (1 + Real.exp (-(B.α * (t' - t)))) ^ (2 - 6 / B.α)
    set w := Real.exp ((B.ε - B.α) * (t' - t)) with hw
    have hα3 : 3 * B.α * ((6 / B.α - 3) / 3) = 6 - 3 * B.α := by field_simp
    have h5 : 2 * (B.σ t * B.σ t') * ((2 * Real.pi)⁻¹ ^ 6 * (((B.Ξ * B.len t) ^ B.α) ^ 2 * ((B.Ξ * B.len t) ^ 6)⁻¹) * I₁) -
        coef B * ((2 * Real.pi)⁻¹ ^ 6 * I₀) * ((6 - 3 * B.α) * w * V) = coef B * ((2 * Real.pi)⁻¹ ^ 6 * (3 * B.α * w * (I₁ - (6 / B.α - 3) / 3 * V * I₀))) := by
      linear_combination ((2 * Real.pi)⁻¹ ^ 6 * I₁) * two_sigma_two hB t t' + (coef B * (2 * Real.pi)⁻¹ ^ 6 * w * V * I₀) * hα3
    have hw0 : 0 < w := Real.exp_pos _
    rw [h5, abs_mul, abs_of_nonneg hA, abs_mul, abs_of_nonneg p0, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) p1).trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_)) hA
    rw [hT]
    have h7 : B.Ξ ^ (-(1 / 2) : ℝ) ≤ B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) := le_mul_of_one_le_right hη0.le hu
    set y := B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) with hy
    have h8 : c * levelErr B t + 3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) + B.Ξ ^ (-(1 / 2) : ℝ) ≤ (c + 4) * (levelErr B t + y) := by
      have h9 : 3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) = 3 * y := by rw [hy]; ring
      have h10 : 0 ≤ c * y := mul_nonneg (by linarith) (hη0.le.trans h7)
      rw [h9]
      linarith
    calc _ ≤ 5 * w * (K * ((c + 4) * (levelErr B t + y))) := by gcongr; linarith
      _ = _ := by ring

end Phi44Eps.Proofs.LowerConst
