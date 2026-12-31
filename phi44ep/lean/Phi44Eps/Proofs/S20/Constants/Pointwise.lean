module

public import Phi44Eps.Proofs.S20.Constants.Density
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S20.Constants.Numbers
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The integrands on a large torus (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9142–9180. `Regime K B` collects the pointwise bounds of the integrands of `𝓘₁` and `𝓘₂` and the value of the density. `exists_regime`: they hold in the setting of Lemma 20.12, with an absolute `K`. The sums
over the torus differ from the integrals by at most `ε²/K²`, `K = last + 1`, if the side is large depending on `ε`, `g` and `R`.
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

/-- The pointwise bounds. -/
structure Regime (K : ℝ) (B : LowerBlock) : Prop where
  valid : Valid B
  last_nonneg : 0 ≤ B.last
  eps_le : B.ε ≤ B.Ξ ^ (-(1 / 2) : ℝ)
  psi : ∀ t ∈ Icc 0 B.last, |2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * ∑ x, B.op (B.symPsi t t) x ^ 3 - density B| ≤
    K * B.ε ^ 2 * levelErr B t + B.ε ^ 2 / (B.last + 1) ^ 2
  cov : ∀ t ∈ Icc 0 B.last, ∀ t' ∈ Icc 0 B.last,
    |2 * (B.σ t * B.σ t') * ∑ x, B.op (B.symCovU t t') x ^ 2 * B.op (B.symk t * B.symk t') x - density B * timeKer B.ε (t' - t)| ≤
      K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * |t' - t|)) + K * B.ε ^ 2 * B.Ξ ^ 3 * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))) +
        B.ε ^ 2 / (B.last + 1) ^ 2
  density_nonneg : 0 ≤ density B
  density_le : density B ≤ K * B.ε ^ 2
  density_near : |density B - gammaTwo * B.ε ^ 2| ≤ K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2

/-- The lengths are at least `1/ε`. -/
private theorem inv_le_lateLength {Rstar ε : ℝ} (g : ℝ≥0∞) (hR : 1 ≤ Rstar) (hε : 0 < ε) (hε1 : ε ≤ 1) : ε⁻¹ ≤ lateLength Rstar ε g := by
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε]; exact hε1)
  have h2 : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  have h3 : 1 ≤ 3 / ε := by rw [one_le_div hε]; linarith
  have h4 : ε⁻¹ = Real.exp (Real.log (1 / ε)) := by rw [Real.exp_log (by positivity), one_div]
  have h5 : Real.exp (Real.log (1 / ε)) ≤ Real.exp (3 / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal))) := Real.exp_le_exp.2 (by nlinarith)
  rw [lateLength, lateLengthWith, h4]
  exact h5.trans (le_mul_of_one_le_left (Real.exp_pos _).le hR)

/-- The error of a sum, times a coefficient. -/
private theorem scaled_error {c s z D e m Λ E : ℝ} (hc : 0 ≤ c) (hcD : c ≤ D) (hD : 0 < D) (hm : 0 < m) (h : |s - z| ≤ e / (D * m)) (h' : |c * z - Λ| ≤ E) :
    |c * s - Λ| ≤ E + e / m := by
  have h1 : |c * s - c * z| ≤ e / m := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    calc c * |s - z| ≤ D * (e / (D * m)) := mul_le_mul hcD h (abs_nonneg _) hD.le
      _ = e / m := by field_simp
  have := abs_sub_le (c * s) (c * z) Λ
  linarith

/-- The error of the density of `𝓘₂` decays in the difference of the levels. -/
private theorem cov_error {B : LowerBlock} (hB : Valid B) {t t' : ℝ} (htt : t ≤ t') :
    Real.exp ((B.ε - B.α) * (t' - t)) * (levelErr B t + B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)) ≤
      2 * (B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * |t' - t|))) + B.Ξ ^ 3 * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))) := by
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  obtain ⟨a1, a2⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hε1 := hB.ε_le
  have hu : 0 ≤ t' - t := by linarith
  have e1 : Real.exp ((B.ε - B.α) * (t' - t)) ≤ Real.exp (-(1 / 4 * |t' - t|)) := by
    rw [abs_of_nonneg hu]; exact Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp ((B.ε - B.α) * (t' - t)) * Real.exp (t' - t) ≤ Real.exp (-(1 / 4 * |t' - t|)) := by
    rw [abs_of_nonneg hu, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have e3 : Real.exp ((B.ε - B.α) * (t' - t)) * Real.exp (-t) ≤ Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t')) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h0 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have f1 := mul_le_mul_of_nonneg_left e1 h0
  have f2 := mul_le_mul_of_nonneg_left e2 h0
  have f3 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ B.Ξ ^ 3 by positivity)
  unfold levelErr
  linarith

theorem exists_regime (h : Phi44Eps.FixedPointData.Stmt) : ∃ K : ℝ, 0 < K ∧ ∀ cΞ ∈ Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (Rstar ε : ℝ) (g : ℝ≥0∞) (R : ℝ), 1 ≤ Rstar →
    0 < ε → ε < εstar → ∃ n₀ : ℕ, ∀ B : LowerBlock, B.ε = ε → B.g = g → B.cΞ = cΞ → n₀ ≤ B.N → lateLength Rstar ε g ≤ B.len B.last → B.len (-1) ≤ R → Regime K B := by
  obtain ⟨K₁, hK₁, hdens⟩ := exists_density
  obtain ⟨K₂, ε₀, hK₂, hε₀, hval⟩ := exists_density_value h
  refine ⟨2 * (K₁ * K₂) + K₂ + |gammaTwo|, by positivity, fun cΞ hc => ⟨min (min ε₀ (1 / 5)) (4 ^ (-cΞ⁻¹)), by positivity, fun Rstar ε g R hRs hε hεs => ?_⟩⟩
  have ⟨⟨i1, i2⟩, i3⟩ : (ε < ε₀ ∧ ε < 1 / 5) ∧ ε < 4 ^ (-cΞ⁻¹) := by simpa only [lt_min_iff] using hεs
  have hΞ4' : 4 ≤ ε ^ (-cΞ) := by
    have he : ((4 : ℝ) ^ (-cΞ⁻¹)) ^ (-cΞ) = 4 := by rw [← Real.rpow_mul (by norm_num), neg_mul_neg, inv_mul_cancel₀ hc.1.ne', Real.rpow_one]
    exact he.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε i3.le (by linarith [hc.1]))
  have hΞε' : ε ^ (-cΞ) ≤ ε⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (by linarith [hc.2])
  have hlate := inv_le_lateLength g hRs hε (by linarith)
  have hlate0 : 0 < lateLength Rstar ε g := (inv_pos.2 hε).trans_le hlate
  set S : ℝ := 3 * alphaExp ε * |fixedCoupling ε| * (ε ^ (-cΞ) * R) ^ 2 with hS
  set L : ℝ := (⌈ε ^ (-(1 / 2) : ℝ)⌉₊ : ℝ) - 1 with hL
  have hS0 : 0 ≤ S := by have : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
                         positivity
  have hL0 : 0 ≤ L := by
    have h1 : 0 < ⌈ε ^ (-(1 / 2) : ℝ)⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hε _)
    have h2 : (1 : ℝ) ≤ (⌈ε ^ (-(1 / 2) : ℝ)⌉₊ : ℝ) := by exact_mod_cast h1
    linarith
  set D : ℝ := 2 * |fixedCoupling ε| * S + 2 * (S * S) + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨n₀, hn⟩ := exists_riemann (ε := ε) (c := cΞ) (a := lateLength Rstar ε g) (b := R) (L := L) (η := ε ^ 2 / (D * (L + 1) ^ 2)) hε i2.le hlate0 (by positivity)
  refine ⟨n₀, fun B e1 e2 e3 hN hr hR => ?_⟩
  subst e1 e2 e3
  have hlast : B.last = L := rfl
  have hr0 : 0 < B.r₀ := pos_of_mul_pos_left (hlate0.trans_le hr) (Real.exp_pos _).le
  have hB : Valid B := ⟨hε, i2.le, le_trans (by norm_num) hΞ4', hr0⟩
  have hΞ0 : 0 < B.Ξ := by linarith [hB.two_le]
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  have hlen (t : ℝ) (ht : t ∈ Icc 0 B.last) : B.Ξ ≤ B.len t := (hΞε'.trans hlate).trans (hr.trans (len_anti hr0 ht.2))
  have hr0R : B.r₀ ≤ R := by
    refine le_trans ?_ hR
    rw [LowerBlock.len, neg_neg]
    exact le_mul_of_one_le_right hr0.le (Real.one_le_exp zero_le_one)
  have hlenR (t : ℝ) (ht : t ∈ Icc 0 B.last) : B.len t ≤ R := (len_anti hr0 ht.1).trans (B.len_zero.trans_le hr0R)
  have hra : lateLength Rstar B.ε B.g ≤ B.r₀ := hr.trans ((len_anti hr0 (hlast ▸ hL0)).trans_eq B.len_zero)
  obtain ⟨hg0, v1, v2, v3⟩ := hval B hε i1 i2.le hΞ1 hΞε'
  obtain ⟨a1, a2⟩ := alpha_bounds hε i2.le
  have hsum := hn B rfl rfl hN hra hr0R
  have hσ (t : ℝ) (ht : t ∈ Icc 0 B.last) : 0 ≤ B.σ t ∧ B.σ t ≤ S ∧ 0 ≤ B.σ t * B.len t ^ (-B.ε) ∧ B.σ t * B.len t ^ (-B.ε) ≤ S := by
    have hl := B.len_pos hr0 t
    have hl1 : 1 ≤ B.len t := hΞ1.trans (hlen t ht)
    have q1 : B.len t ^ (-B.ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
    have q0 : 0 ≤ B.len t ^ (-B.ε) := by positivity
    have q2 : (B.Ξ * B.len t) ^ B.α ≤ (B.Ξ * R) ^ 2 := by
      calc (B.Ξ * B.len t) ^ B.α ≤ (B.Ξ * B.len t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hΞ1 hl1) (by linarith)
        _ = (B.Ξ * B.len t) ^ 2 := Real.rpow_two _
        _ ≤ _ := by gcongr; exact hlenR t ht
    have hgs : 0 ≤ 3 * B.α * B.gStar := by positivity
    have s0 : 0 ≤ B.σ t := by unfold LowerBlock.σ; positivity
    have s1 : B.σ t ≤ S := by
      have hgg : |fixedCoupling B.ε| = B.gStar := abs_of_pos hg0
      rw [hS, hgg, LowerBlock.σ]
      change _ ≤ 3 * B.α * B.gStar * (B.Ξ * R) ^ 2
      exact mul_le_mul (mul_le_of_le_one_right hgs q1) q2 (by positivity) hgs
    exact ⟨s0, s1, mul_nonneg s0 q0, (mul_le_of_le_one_right s0 q1).trans s1⟩
  have hgg : |fixedCoupling B.ε| = B.gStar := abs_of_pos hg0
  have hL1 : 0 < (L + 1) ^ 2 := by positivity
  set s := B.Ξ ^ (-(1 / 2) : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΞ1 (by norm_num)
  have hγ := abs_nonneg gammaTwo
  have hε2 : 0 ≤ B.ε ^ 2 := sq_nonneg _
  have hKK : 0 ≤ K₁ * K₂ := by positivity
  have hcoef := coef_nonneg hB
  -- the density of the second integral for ordered levels
  have hcov (t : ℝ) (ht : t ∈ Icc 0 B.last) (t' : ℝ) (ht' : t' ∈ Icc 0 B.last) (htt : t ≤ t') :
      |2 * (B.σ t * B.σ t') * ∑ x, B.op (B.symCovU t t') x ^ 2 * B.op (B.symk t * B.symk t') x - density B * timeKer B.ε (t' - t)| ≤
        (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * B.ε ^ 2 * s * Real.exp (-(1 / 4 * |t' - t|)) +
          (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * B.ε ^ 2 * B.Ξ ^ 3 * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))) + B.ε ^ 2 / (B.last + 1) ^ 2 := by
    obtain ⟨s0, s1, -, -⟩ := hσ t ht
    obtain ⟨s0', s1', -, -⟩ := hσ t' ht'
    refine scaled_error (D := D) (by positivity) ?_ hD0 hL1 ((hsum t ht).2 t' ht') (((hdens B hB hΞ4' t t' ht.1 htt (hlen t ht)).2).trans ?_)
    · have := mul_le_mul s1 s1' s0' hS0
      have : 0 ≤ 2 * |fixedCoupling B.ε| * S := by positivity
      linarith
    · have h1 := cov_error hB htt
      set x₁ := Real.exp (-(1 / 4 * |t' - t|))
      set x₂ := Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))
      have y1 : 0 ≤ s * x₁ := by positivity
      have y2 : 0 ≤ B.Ξ ^ 3 * x₂ := by positivity
      have y3 := mul_le_mul_of_nonneg_left h1 hK₁.le
      have y4 : 0 ≤ K₁ * (2 * (s * x₁) + B.Ξ ^ 3 * x₂) := by positivity
      calc _ ≤ K₂ * B.ε ^ 2 * (K₁ * (2 * (s * x₁) + B.Ξ ^ 3 * x₂)) := (mul_le_mul_of_nonneg_left y3 hcoef).trans (mul_le_mul_of_nonneg_right v1 y4)
        _ = 2 * (K₁ * K₂) * (B.ε ^ 2 * (s * x₁)) + K₁ * K₂ * (B.ε ^ 2 * (B.Ξ ^ 3 * x₂)) := by ring
        _ ≤ (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * (B.ε ^ 2 * (s * x₁)) + (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * (B.ε ^ 2 * (B.Ξ ^ 3 * x₂)) := by gcongr <;> linarith
        _ = _ := by ring
  refine ⟨hB, hL0, ?_, fun t ht => ?_, fun t ht t' ht' => ?_, v2, ?_, ?_⟩
  · have h1 : B.ε ≤ B.Ξ⁻¹ := by rw [le_inv_comm₀ hε hΞ0]; exact hΞε'
    refine h1.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hΞ1 (by norm_num)
  · obtain ⟨-, -, s0, s1⟩ := hσ t ht
    refine scaled_error (D := D) (mul_nonneg (by linarith) s0) ?_ hD0 hL1 (hsum t ht).1 (((hdens B hB hΞ4' t t ht.1 le_rfl (hlen t ht)).1).trans ?_)
    · have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 2 * |fixedCoupling B.ε| by positivity)
      rw [hgg] at this
      rw [hD, hgg]
      have : 0 ≤ S * S := by positivity
      linarith
    · have hE := levelErr_nonneg hB t
      calc _ ≤ K₂ * B.ε ^ 2 * (K₁ * levelErr B t) := mul_le_mul_of_nonneg_right v1 (by positivity)
        _ = K₁ * K₂ * (B.ε ^ 2 * levelErr B t) := by ring
        _ ≤ (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * (B.ε ^ 2 * levelErr B t) := by gcongr; linarith
        _ = _ := by ring
  · rcases le_total t t' with htt | htt
    · exact hcov t ht t' ht' htt
    · have h1 := hcov t' ht' t ht htt
      rw [← neg_sub t' t, timeKer_neg hε i2.le, abs_neg, B.symCovU_comm t' t, mul_comm (B.symk t'), mul_comm (B.σ t'), mul_comm (Real.exp (-(1 / 2 * t')))] at h1
      exact h1
  · have h1 := (abs_le.1 v3).2
    have h2 : K₂ * s * B.ε ^ 2 ≤ K₂ * B.ε ^ 2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK₂.le hs1) hε2
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self gammaTwo) hε2
    have h4 := mul_nonneg hKK hε2
    linarith
  · refine v3.trans ?_
    have : 0 ≤ s * B.ε ^ 2 := by positivity
    have h1 : K₂ ≤ 2 * (K₁ * K₂) + K₂ + |gammaTwo| := by linarith
    calc K₂ * s * B.ε ^ 2 = K₂ * (s * B.ε ^ 2) := by ring
      _ ≤ (2 * (K₁ * K₂) + K₂ + |gammaTwo|) * (s * B.ε ^ 2) := mul_le_mul_of_nonneg_right h1 this
      _ = _ := by ring

end Phi44Eps.Proofs.LowerConst
