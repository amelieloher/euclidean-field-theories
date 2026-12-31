module

public import Phi44Eps.Proofs.S17.Good.Kernels
public import Phi44Eps.Proofs.S17.Good.Rates
public import Phi44Eps.Proofs.S17.Good.SatInputs
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S17.Good.Mean
import Phi44Eps.Proofs.S17.TestVectors.Functional

/-!
# The near part in the proof of Proposition 17.5

Paper `paper/phi44eps.tex`, lines 7130–7168. For `v = K_R w` with a fixed function `w` the two-scale identity and Lemma 17.4 with `r = s = R` bound the difference of the responses at `R` and `ρ` (`near_le`). `mean_near_le` is the mean over
`h_R` for the indicator `w` of a ball of radius `l R` and `b = K_R(·,0)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.GoodRate

variable {c₁ C₁ C₂ C₃ C₄ A Rmax T κ ρ R : ℝ} {J : JunctionConstants} {M : ObsModel}

/-- The weighted sum in `ℳ(u)²` for a function `u = w` that does not depend on the observation. -/
@[expose] noncomputable def siteForm (M : ObsModel) (ℓ ρ R : ℝ) (w h : M.Fld) : ℝ :=
  ∑ y, w y ^ 2 * (1 + (ρ / ℓ) ^ (6 * M.α) * (ρ / R) ^ ((3 - M.α) / 2) * (M.size R y h + M.size R 0 h))

/-- The factor `C (Λ² + log(R/ℓ))⁷ (ℓ/ρ)^{α/10} ℓ^α`. -/
@[expose] noncomputable def stepFactor (C₁ : ℝ) (J : JunctionConstants) (M : ObsModel) (T κ ρ R : ℝ) : ℝ :=
  M.length (.ofReal T) κ ^ M.α * (C₁ * (J.Λ ^ 2 + Real.log (R / M.length (.ofReal T) κ)) ^ 7 * (M.length (.ofReal T) κ / ρ) ^ (M.α / 10))

section Step

variable (I : SatInputs c₁ C₁ C₂ C₃ C₄ J M Rmax) (B : Basics A J M) (F : Facts J M T κ) (hT : T ≤ Rmax) (hG : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)) (hℓρ : M.length (.ofReal T) κ ≤ ρ)
  (hρR : ρ < R) (hRT : R ≤ T)

include I B F hT hG hℓρ hρR hRT

/-- The two-scale identity and Lemma 17.4 for `v = K_R w`. -/
private theorem near_le (hC₁ : 0 < C₁) {b : M.Fld} (hb0 : 0 ≤ b) (w h : M.Fld) :
    |M.response (.ofReal R) h κ (M.smooth R *ᵥ w) b - ∫ k, M.response (.ofReal ρ) k κ (M.smooth R *ᵥ w) b ∂M.obsLaw ρ (.ofReal R) h| ≤
      stepFactor C₁ J M T κ ρ R * (√(M.rateNormSq c₁ T R h κ 0 b) * √(siteForm M (M.length (.ofReal T) κ) ρ R w h)) := by
  have hM := B.adm
  have h0 := hM.s₀_pos
  have hκ := F.rate_pos
  obtain ⟨hℓ0, ha1, hmul⟩ := invMob_mul hM F.le_T hκ
  have hρ4 : 4 * M.s₀ ≤ ρ := F.le_length.trans hℓρ
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < R := hρ0.trans hρR
  have ha0 : 0 < M.invMob (.ofReal T) κ := by linarith
  have hL : 0 ≤ Real.log (R / M.length (.ofReal T) κ) := Real.log_nonneg ((one_le_div hℓ0).2 (hℓρ.trans hρR.le))
  have h1 := I.err T κ hT hG ρ R R R hℓρ hρR.le le_rfl le_rfl hRT hρR h b 0 hb0 (fun _ => w) measurable_const
  have hv : M.testVector R R ρ R h (fun _ => w) = fun _ => M.smooth R *ᵥ w := funext fun k => M.testVector_self hR0.le R ρ h _ k
  have hm0 : 0 ≤ siteForm M (M.length (.ofReal T) κ) ρ R w h := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) ?_
    have := TestVector.size_nonneg hR0.le y h
    have := TestVector.size_nonneg hR0.le 0 h
    positivity
  have hsq : M.testSq R h 0 (M.length (.ofReal T) κ) ρ R (fun _ => w) = .ofReal (siteForm M (M.length (.ofReal T) κ) ρ R w h) := by
    have e : M.obsLaw R (.ofReal R) h = Measure.dirac h := ObsLaws.obsLaw_self hM.param.1 hR0 h
    rw [ObsModel.testSq, e, lintegral_dirac]
    rfl
  dsimp only at h1
  rw [hv, hsq, ENNReal.ofReal_rpow_of_nonneg hm0 (by norm_num), ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := response_sub_eq hM (FastPart.isLongBase hM (hρ4.trans hρR.le) h) hρ4 ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR) hκ (M.smooth R *ᵥ w) b
  set X := M.response (.ofReal R) h κ (M.smooth R *ᵥ w) b - ∫ k, M.response (.ofReal ρ) k κ (M.smooth R *ᵥ w) b ∂M.obsLaw ρ (.ofReal R) h
  have h3 : κ * |X| ≤ C₁ * (J.Λ ^ 2 + Real.log (R / M.length (.ofReal T) κ)) ^ 7 * (M.length (.ofReal T) κ / ρ) ^ (M.α / 10) * √(M.rateNormSq c₁ T R h κ 0 b) / M.invMob (.ofReal T) κ *
      √(siteForm M (M.length (.ofReal T) κ) ρ R w h) := by
    have e : κ * |X| = |κ * X| := by rw [abs_mul, abs_of_pos hκ]
    rw [e, h2]
    exact (abs_sub _ _).trans h1
  have hℓα : 0 < M.length (.ofReal T) κ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  calc |X| = M.invMob (.ofReal T) κ * M.length (.ofReal T) κ ^ M.α * (κ * |X|) := by linear_combination (-|X|) * hmul
    _ ≤ M.invMob (.ofReal T) κ * M.length (.ofReal T) κ ^ M.α * _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by
      rw [stepFactor]
      field_simp

/-- The mean over `h_R` of the near part. -/
theorem mean_near_le (hc : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hX : (ρ / M.length (.ofReal T) κ) ^ (6 * M.α) * (ρ / R) ^ ((3 - M.α) / 2) ≤ 1) {l : ℝ} (hl : 1 ≤ l) :
    ∫ h, M.response (.ofReal R) h κ (M.smooth R *ᵥ ball M (l * R)) (heatWave M R) ∂M.obsLaw R (.ofReal T) 0 -
        ∫ k, M.response (.ofReal ρ) k κ (M.smooth R *ᵥ ball M (l * R)) (heatWave M R) ∂M.obsLaw ρ (.ofReal T) 0 ≤
      stepFactor C₁ J M T κ ρ R * √(2 * C₂ * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3))) * l ^ 3) := by
  have hM := B.adm
  have h0 := hM.s₀_pos
  have hs2 := B.two_le
  have hκ := F.rate_pos
  obtain ⟨hℓ0, -, -⟩ := invMob_mul hM F.le_T hκ
  have hρ4 : 4 * M.s₀ ≤ ρ := F.le_length.trans hℓρ
  have hρ0 : 0 < ρ := by linarith
  have hR4 : 4 * M.s₀ ≤ R := hρ4.trans hρR.le
  have hR0 : 0 < R := hρ0.trans hρR
  have hRm := hRT.trans hT
  have hL : 0 ≤ Real.log (R / M.length (.ofReal T) κ) := Real.log_nonneg ((one_le_div hℓ0).2 (hℓρ.trans hρR.le))
  have hℓα : 0 < M.length (.ofReal T) κ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  have hP : 0 ≤ stepFactor C₁ J M T κ ρ R := by
    unfold stepFactor
    positivity
  set P := stepFactor C₁ J M T κ ρ R
  set f := M.smooth R *ᵥ ball M (l * R)
  set b := heatWave M R
  set μ := M.obsLaw R (.ofReal T) 0 with hμd
  have hμ : IsProbabilityMeasure μ := NoiseLayer.isProbabilityMeasure_obsLaw hM R _ 0
  set St := starNormSq (c₁ / 8) R 0 b
  obtain ⟨n1, n2⟩ := heatWave_norm_le hc hC₂.le hR0 (I.heat R (by linarith) hRm)
  have hSt : 0 ≤ St := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hB := zeroBase hM hR4 hRT hκ
  have i1 : Integrable (fun h => M.response (.ofReal R) h κ f b) μ := integrable_response hM hB hR4 (ENNReal.ofReal_le_ofReal hRT) hκ f b
  have i2 : Integrable (fun h => M.response (.ofReal R) h κ b b) μ := integrable_response hM hB hR4 (ENNReal.ofReal_le_ofReal hRT) hκ b b
  obtain ⟨i3, e3⟩ := integral_response_tower hM hρ4 (hρR.le.trans hRT) hκ hρR.le hRT f b
  rw [← e3, ← integral_sub i1 i3]
  have hresp (h : M.Fld) : 0 ≤ M.response (.ofReal R) h κ b b := ObsForm.response_nonneg hM (FastPart.isLongBase hM hR4 h).base hκ b
  -- the two quadratic factors
  let N (h : M.Fld) : ℝ := P ^ 2 * (St + M.response (.ofReal R) h κ b b / M.length (.ofReal T) κ ^ M.α)
  let m : M.Fld → ℝ := siteForm M (M.length (.ofReal T) κ) ρ R (ball M (l * R))
  set X := (ρ / M.length (.ofReal T) κ) ^ (6 * M.α) * (ρ / R) ^ ((3 - M.α) / 2) with hXd
  have hX0 : 0 ≤ X := by positivity
  have hN0 (h : M.Fld) : 0 ≤ N h := mul_nonneg (sq_nonneg _) (add_nonneg hSt (div_nonneg (hresp h) hℓα.le))
  have hm0 (h : M.Fld) : 0 ≤ m h := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) ?_
    have := TestVector.size_nonneg hR0.le y h
    have := TestVector.size_nonneg hR0.le 0 h
    positivity
  have iN : Integrable N μ := ((integrable_const St).add (i2.div_const _)).const_mul _
  have iS (y : TorusSite M.N) : Integrable (M.size R y) μ ∧ ∫ h, M.size R y h ∂μ ≤ 2 * C₄ := I.size R T hR4 hRT hT y
  have iX (y : TorusSite M.N) : Integrable (fun h => X * (M.size R y h + M.size R 0 h)) μ := ((iS y).1.add (iS 0).1).const_mul X
  have iT (y : TorusSite M.N) : Integrable (fun h => ball M (l * R) y ^ 2 * (1 + X * (M.size R y h + M.size R 0 h))) μ :=
    ((integrable_const 1).add (iX y)).const_mul _
  have im : Integrable m μ := integrable_finsetSum _ fun y _ => iT y
  have eN : ∫ h, N h ∂μ ≤ P ^ 2 * (2 * C₂ * R ^ (-3 : ℝ)) := by
    have h1 : ∫ h, N h ∂μ = P ^ 2 * (St + (∫ h, M.response (.ofReal R) h κ b b ∂μ) / M.length (.ofReal T) κ ^ M.α) := by
      rw [integral_const_mul, integral_add (integrable_const St) (i2.div_const _), integral_const, integral_div, probReal_univ, one_smul]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : (∫ h, M.response (.ofReal R) h κ b b ∂μ) / M.length (.ofReal T) κ ^ M.α ≤ sqNorm b :=
      (div_le_iff₀' hℓα).2 (integral_response_le hM hR4 hRT hκ b)
    linarith
  have em : ∫ h, m h ∂μ ≤ (1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3)) * (l * R) ^ 3 := by
    have h1 : ∫ h, m h ∂μ = ∑ y, ball M (l * R) y ^ 2 * (1 + X * (∫ h, M.size R y h ∂μ + ∫ h, M.size R 0 h ∂μ)) := by
      change ∫ h, ∑ y, ball M (l * R) y ^ 2 * (1 + X * (M.size R y h + M.size R 0 h)) ∂μ = _
      rw [integral_finsetSum _ fun y _ => iT y]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, integral_add (integrable_const 1) (iX y), integral_const_mul, integral_add (iS y).1 (iS 0).1, integral_const, probReal_univ, one_smul]
    rw [h1]
    calc _ ≤ ∑ y, ball M (l * R) y ^ 2 * (1 + 4 * C₄) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h2 : ∫ h, M.size R y h ∂μ + ∫ h, M.size R 0 h ∂μ ≤ 4 * C₄ := by linarith [(iS y).2, (iS 0).2]
          have h3 := mul_le_mul_of_nonneg_left h2 hX0
          have h4 := mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ 4 * C₄)
          linarith
      _ = (1 + 4 * C₄) * ∑ y, ball M (l * R) y ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3) * (l * R) ^ 3) := mul_le_mul_of_nonneg_left (sum_ball_sq_le (by nlinarith)) (by positivity)
      _ = _ := by ring
  -- the inequality of Cauchy and Schwarz
  have hpt (h : M.Fld) : |M.response (.ofReal R) h κ f b - ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ (.ofReal R) h| ≤ √(N h) * √(m h) := by
    refine (near_le I B F hT hG hℓρ hρR hRT hC₁ heatWave_nonneg _ h).trans ?_
    have h1 : √(N h) = P * √(St + M.response (.ofReal R) h κ b b / M.length (.ofReal T) κ ^ M.α) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP]
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)) hP
    exact max_le (le_add_of_nonneg_right (div_nonneg (hresp h) hℓα.le)) (le_add_of_nonneg_left hSt)
  have hroot {G : M.Fld → ℝ} (h0 : ∀ x, 0 ≤ G x) (hG : Integrable G μ) : MemLp (fun x => √(G x)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hG.aestronglyMeasurable)).2 (hG.congr (.of_forall fun x => (Real.sq_sqrt (h0 x)).symm))
  have hCS := (le_abs_self _).trans (TwoScale.abs_integral_mul_le (hroot hN0 iN) (hroot hm0 im))
  simp only [Real.sq_sqrt (hN0 _), Real.sq_sqrt (hm0 _)] at hCS
  refine (integral_mono (i1.sub i3) ((hroot hN0 iN).integrable_mul (hroot hm0 im)) fun h => (le_abs_self _).trans (hpt h)).trans (hCS.trans ?_)
  rw [← Real.sqrt_mul (integral_nonneg hN0)]
  have hfin : (∫ h, N h ∂μ) * ∫ h, m h ∂μ ≤ P ^ 2 * (2 * C₂ * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3))) * l ^ 3) := by
    refine (mul_le_mul eN em (integral_nonneg hm0) (by positivity)).trans_eq ?_
    have h1 : R ^ (-3 : ℝ) * R ^ 3 = 1 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR0.le, Real.rpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    linear_combination (P ^ 2 * (2 * C₂) * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3))) * l ^ 3) * h1
  refine (Real.sqrt_le_sqrt hfin).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP]

end Step

end Phi44Eps.Proofs.GoodRate
