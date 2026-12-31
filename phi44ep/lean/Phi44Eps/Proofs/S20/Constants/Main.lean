module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S20.Constants.Pointwise
import Phi44Eps.Proofs.S20.Kernels.Key

/-!
# The constants (Lemma 20.12)

Paper `paper/phi44eps.tex`, `l.lower.const`, line 9131. By `exists_regime` the integrand of `𝓘₁` is `density B = γ₂ ε² (1 + O(Ξ^{-1/2}))` up to `C ε² (Ξ^{-1/2} + Ξ³ e^{-t})`, and that of `𝓘₂` is `density B · timeKer ε (t'-t)` up to an
error that decays in `t` and in `t' - t`. Integration over the levels gives both bounds.
-/

open MeasureTheory Filter Set

namespace Phi44Eps.Proofs

namespace LowerConst

open LowerKernel

/-- The bound with one constant. -/
private theorem exists_absorb (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ Ξ : ℝ, 2 ≤ Ξ → A * Ξ ^ (-(1 / 2) : ℝ) ≤ C * Ξ ^ (-C⁻¹) ∧ A * Ξ ^ 3 ≤ Ξ ^ C := by
  obtain ⟨C₁, hC₁, h⟩ := absorb A 3 (by norm_num)
  refine ⟨A + C₁ + 2, by positivity, fun Ξ hΞ => ?_⟩
  have hΞ1 : 1 ≤ Ξ := by linarith
  constructor
  · refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hΞ1 ?_) (by positivity) (by positivity)
    rw [neg_le_neg_iff, one_div]
    exact inv_anti₀ two_pos (by linarith)
  · have h1 := h Ξ hΞ
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hΞ1 (by linarith))

private theorem continuous_len_rpow {B : LowerBlock} (hr : 0 < B.r₀) (a : ℝ) : Continuous fun t => B.len t ^ a :=
  (continuous_const.mul (Real.continuous_exp.comp continuous_neg) : Continuous B.len).rpow_const fun t => Or.inl (B.len_pos hr t).ne'

private theorem continuous_sigma {B : LowerBlock} (hB : Valid B) : Continuous B.σ := by
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  have h : B.σ = fun t => 3 * B.α * B.gStar * B.len t ^ (-B.ε) * (B.Ξ ^ B.α * B.len t ^ B.α) := by
    funext t
    rw [LowerBlock.σ, Real.mul_rpow hΞ.le (B.len_pos hB.r_pos t).le]
  rw [h]
  exact (continuous_const.mul (continuous_len_rpow hB.r_pos _)).mul (continuous_const.mul (continuous_len_rpow hB.r_pos _))

/-- The last step: from the density times `K - 1` to `γ₂ ε² K`. -/
private theorem finish {K : ℝ} (hK : 0 < K) {B : LowerBlock} (hR : Regime K B) {I : ℝ}
    (h : |I - density B * B.last| ≤ 28 * K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K + (1 + 7 * K) * B.Ξ ^ 3 * B.ε ^ 2) :
    |I - gammaTwo * B.ε ^ 2 * B.K| ≤ (29 * K + 1) * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K + (29 * K + 1) * B.Ξ ^ 3 * B.ε ^ 2 := by
  have hN : (B.K : ℝ) = B.last + 1 := by rw [LowerBlock.last]; ring
  have hN0 : 0 ≤ (B.K : ℝ) := Nat.cast_nonneg _
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hR.valid.two_le]
  have h1 := mul_le_mul_of_nonneg_right hR.density_near hN0
  have h2 : |density B * B.last - gammaTwo * B.ε ^ 2 * B.K| ≤ |density B - gammaTwo * B.ε ^ 2| * B.K + density B := by
    rw [show density B * B.last - gammaTwo * B.ε ^ 2 * B.K = (density B - gammaTwo * B.ε ^ 2) * B.K - density B by rw [hN]; ring]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hN0, abs_of_nonneg hR.density_nonneg]
  have h3 := hR.density_le
  have h4 := abs_sub_le I (density B * B.last) (gammaTwo * B.ε ^ 2 * B.K)
  have hε2 : 0 ≤ B.ε ^ 2 := sq_nonneg _
  have h5 : B.ε ^ 2 ≤ B.Ξ ^ 3 * B.ε ^ 2 := le_mul_of_one_le_left hε2 (one_le_pow₀ hΞ1)
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K := by positivity
  have h8 : 0 ≤ K * (B.Ξ ^ 3 * B.ε ^ 2) := by positivity
  linarith

/-- The part of the sums over the torus: `ε²/K²` on `[0,K-1]`. -/
private theorem last_facts {K : ℝ} {B : LowerBlock} (hR : Regime K B) : B.last ≤ B.K ∧ (1 : ℝ) ≤ B.K ∧ B.ε ^ 2 / (B.last + 1) ^ 2 * B.last * B.last ≤ B.ε ^ 2 ∧
    B.ε ^ 2 / (B.last + 1) ^ 2 * B.last ≤ B.ε ^ 2 := by
  have hN : (B.K : ℝ) = B.last + 1 := by rw [LowerBlock.last]; ring
  have h0 := hR.last_nonneg
  have hm : 0 < (B.last + 1) ^ 2 := by positivity
  have hε2 : 0 ≤ B.ε ^ 2 := sq_nonneg _
  have key (x : ℝ) (hx : x ≤ (B.last + 1) ^ 2) : B.ε ^ 2 / (B.last + 1) ^ 2 * x ≤ B.ε ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hx hε2
  refine ⟨by linarith, by linarith, ?_, key _ (by nlinarith)⟩
  rw [mul_assoc]
  exact key _ (by nlinarith)

private theorem first_bound {K : ℝ} (hK : 0 < K) {B : LowerBlock} (hR : Regime K B) :
    |B.I₁ - density B * B.last| ≤ 28 * K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K + (1 + 7 * K) * B.Ξ ^ 3 * B.ε ^ 2 := by
  have hB := hR.valid
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  obtain ⟨l1, l2, -, l4⟩ := last_facts hR
  have hF : Continuous fun t => 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * ∑ x, B.op (B.symPsi t t) x ^ 3 :=
    (continuous_const.mul ((continuous_sigma hB).mul (continuous_len_rpow hB.r_pos _))).mul (continuous_sum_psi hB.ε_pos hB.ε_le hB.r_pos)
  have hI : B.I₁ = ∫ t in (0 : ℝ)..B.last, 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε)) * ∑ x, B.op (B.symPsi t t) x ^ 3 := by
    rw [LowerBlock.I₁, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hs0 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have h := abs_integral_sub_le (Λ := density B) (a := K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ) + B.ε ^ 2 / (B.last + 1) ^ 2) (b := K * B.ε ^ 2 * B.Ξ ^ 3) (c := 0)
    hR.last_nonneg (by positivity) le_rfl (hF.intervalIntegrable _ _) fun t ht => by
      refine (hR.psi t ht).trans ?_
      have h1 : Real.exp (-t) ≤ Real.exp (-(1 / 2 * t)) := Real.exp_le_exp.2 (by linarith [ht.1])
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K * B.ε ^ 2 * B.Ξ ^ 3 by positivity)
      unfold levelErr
      linarith
  rw [← hI] at h
  refine h.trans ?_
  have hε2 : 0 ≤ B.ε ^ 2 := sq_nonneg _
  have h5 : B.ε ^ 2 ≤ B.Ξ ^ 3 * B.ε ^ 2 := le_mul_of_one_le_left hε2 (one_le_pow₀ hΞ1)
  have h6 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ) by positivity)
  have h7 : 0 ≤ K * (B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K) := by positivity
  have h8 : 0 ≤ K * (B.Ξ ^ 3 * B.ε ^ 2) := by positivity
  linarith

private theorem second_bound {K : ℝ} (hK : 0 < K) {B : LowerBlock} (hR : Regime K B) :
    |B.I₂ - density B * B.last| ≤ 28 * K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K + (1 + 7 * K) * B.Ξ ^ 3 * B.ε ^ 2 := by
  have hB := hR.valid
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  obtain ⟨l1, l2, l3, -⟩ := last_facts hR
  have hσ := continuous_sigma hB
  let H : ℝ × ℝ → ℝ := fun p => 2 * (B.σ p.1 * B.σ p.2) * ∑ x, B.op (B.symCovU p.1 p.2) x ^ 2 * B.op (B.symk p.1 * B.symk p.2) x
  have hH : Continuous H := (continuous_const.mul ((hσ.comp continuous_fst).mul (hσ.comp continuous_snd))).mul (continuous_sum_cov hB.ε_pos hB.ε_le hB.r_pos)
  have hI : B.I₂ = ∫ t in (0 : ℝ)..B.last, ∫ t' in (0 : ℝ)..B.last, H (t, t') := by
    rw [LowerBlock.I₂, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [H]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t' _ => by ring
  have hs0 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have h := abs_double_integral_sub_le (Λ := density B) (P := K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ)) (Q := K * B.ε ^ 2 * B.Ξ ^ 3) (η := B.ε ^ 2 / (B.last + 1) ^ 2)
    hB.ε_pos hB.ε_le hR.last_nonneg hR.density_nonneg (by positivity) (by positivity) hH hR.cov
  rw [← hI] at h
  refine h.trans ?_
  have hε2 : 0 ≤ B.ε ^ 2 := sq_nonneg _
  have h5 : B.ε ^ 2 ≤ B.Ξ ^ 3 * B.ε ^ 2 := le_mul_of_one_le_left hε2 (one_le_pow₀ hΞ1)
  have h6 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ) by positivity)
  have h8 := mul_le_mul_of_nonneg_left h5 hK.le
  have h9 := hR.density_le
  have h10 : density B * B.ε * B.last ≤ K * B.ε ^ 2 * B.Ξ ^ (-(1 / 2) : ℝ) * B.K :=
    mul_le_mul (mul_le_mul h9 hR.eps_le hB.ε_pos.le (by positivity)) l1 hR.last_nonneg (by positivity)
  linarith

/-- Both parts from a bound in the regime. -/
private theorem conclude (h : Phi44Eps.FixedPointData.Stmt) (I : LowerBlock → ℝ)
    (hI : ∀ K : ℝ, 0 < K → ∀ B : LowerBlock, Regime K B →
      |I B - density B * B.last| ≤ 28 * K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 * B.K + (1 + 7 * K) * B.Ξ ^ 3 * B.ε ^ 2) :
    ∀ᶠ Rstar in atTop, ForLargeLowerLengths Rstar fun C B => |I B - gammaTwo * B.ε ^ 2 * B.K| ≤ C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2 := by
  obtain ⟨K, hK, hreg⟩ := exists_regime h
  obtain ⟨C, hC, habs⟩ := exists_absorb (29 * K + 1) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with Rstar hRs
  refine ⟨C, hC, fun cΞ hc => ?_⟩
  obtain ⟨εstar, hε0, hreg⟩ := hreg cΞ hc
  refine ⟨εstar, hε0, fun ε g R hε hεs _ => ?_⟩
  obtain ⟨n₀, hn⟩ := hreg Rstar ε g R hRs hε hεs
  refine ⟨n₀, fun B e1 e2 e3 hN hr hR => ?_⟩
  have hB := hn B e1 e2 e3 hN hr hR
  obtain ⟨b1, b2⟩ := habs B.Ξ hB.valid.two_le
  refine (finish hK hB (hI K hK B hB)).trans ?_
  gcongr

end LowerConst

/-- **Lemma 20.12, The constants**, the first integral (`Phi44Eps.LowerConstants.partFirst.Stmt`, line 9131). -/
public theorem lowerConstantsFirst_of (h : Phi44Eps.FixedPointData.Stmt) : Phi44Eps.LowerConstants.partFirst.Stmt :=
  LowerConst.conclude h LowerBlock.I₁ fun _ hK _ hB => LowerConst.first_bound hK hB

/-- **Lemma 20.12, The constants**, the second integral (`Phi44Eps.LowerConstants.partSecond.Stmt`, line 9131). -/
public theorem lowerConstantsSecond_of (h : Phi44Eps.FixedPointData.Stmt) : Phi44Eps.LowerConstants.partSecond.Stmt :=
  LowerConst.conclude h LowerBlock.I₂ fun _ hK _ hB => LowerConst.second_bound hK hB

end Phi44Eps.Proofs
