module

public import Phi44Eps.Statements.S19.BlockStatements
public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S19.Block.First
import Phi44Eps.Proofs.S19.Chaos.Main
import Phi44Eps.Proofs.S19.Gauss.Main
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Martingale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance

/-!
# One block (Proposition 19.4)

Paper `paper/phi44eps.tex`, `p.upper.block` (line 8187), proof lines 8526–8536. The conditional mean `u` of `u'` is the best approximation of `u'` by a vector that is not random (`integral_sub_le`). So Lemma 19.6 and Lemma 19.7 bound
`E|u' - u|²` by `(1+δ) E|Ψ|² + (1+1/δ) C²ε^{21/10} ‖v‖_h²`, and the choice is `δ = ε^{1/20}`. Then `|v̄|²` is compared with `|u|²` (`BlockVar.vbar_le`).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

namespace BlockVar

open GaussReduction

/-! ### What is used of a block -/

/-- The bounds that Proposition 19.4 needs besides Lemmas 19.6 and 19.7. -/
private structure VarBds (C : ℝ) (B : UpperBlock) : Prop where
  contractive : B.IsContractive
  posSemidef : (B.D * B.S⁻¹).PosSemidef
  vbar_le_normSq : ∀ h v : B.Fld, sqNorm (B.vbar v) ≤ C * B.normSq h v
  vbar_le : ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → B.ρ ≤ 1 / 2 → ∀ v : B.Fld, sqNorm (B.vbar v) ≤ sqNorm (B.u h v) + C * B.ρ * B.normSq h v

private theorem varBds : ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B => VarBds C B := by
  refine forUpperConstants_of_bds (P := fun C _ B => VarBds C B) fun C₀ c₀ hC₀ _ => ⟨vbarConst C₀ c₀, ?_, fun B H => ⟨H.contractive, posSemidef_cov H, fun h v => ?_, fun h J hJ hρ v => vbar_le H hJ hρ v⟩⟩
  · have := firstConst_nonneg (c := c₀) hC₀
    unfold vbarConst
    positivity
  · refine (sqNorm_vbar_le H h v).trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg h v))
    have := firstConst_nonneg (c := c₀) hC₀
    rw [vbarConst]
    nlinarith [sq_nonneg (wtConst c₀ * C₀)]

/-! ### The mean is the best approximation -/

theorem memLp_of_integrable_sqNorm {E : Type*} [MeasurableSpace E] {μ : Measure E} {N : ℕ} [NeZero N] {f : E → TorusField N} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun k => sqNorm (f k)) μ) (x : TorusSite N) : MemLp (fun k => f k x) 2 μ := by
  have hm : AEStronglyMeasurable (fun k => f k x) μ := (continuous_apply x).comp_aestronglyMeasurable hf
  refine (memLp_two_iff_integrable_sq hm).2 (hi.mono' (hm.pow 2) (ae_of_all _ fun k => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact single_le_sum (f := fun x => f k x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

/-- `E|X - E X|² ≤ E|X - a|²`, and `E|X|² = |E X|² + E|X - E X|²`. -/
theorem integral_sub_mean {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {N : ℕ} [NeZero N] {X : E → TorusField N} (hX : ∀ x, MemLp (fun k => X k x) 2 μ)
    {m : TorusField N} (hm : ∀ x, ∫ k, X k x ∂μ = m x) (a : TorusField N) :
    Integrable (fun k => sqNorm (X k - a)) μ ∧ ∫ k, sqNorm (X k - a) ∂μ = ∫ k, sqNorm (X k - m) ∂μ + sqNorm (m - a) := by
  have h1 (b : TorusField N) (x : TorusSite N) : MemLp (fun k => (X k - b) x) 2 μ := (hX x).sub (memLp_const (b x))
  refine ⟨integrable_finsetSum _ fun x _ => (h1 a x).integrable_sq, ?_⟩
  simp only [sqNorm]
  rw [integral_finsetSum _ fun x _ => (h1 a x).integrable_sq, integral_finsetSum _ fun x _ => (h1 m x).integrable_sq, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h2 (b : TorusField N) : ∫ k, (X k - b) x ^ 2 ∂μ = ∫ k, X k x ^ 2 ∂μ - 2 * b x * m x + b x ^ 2 := by
    have e : (fun k => (X k - b) x ^ 2) = fun k => (X k x ^ 2 - 2 * b x * X k x) + b x ^ 2 := funext fun k => by simp only [Pi.sub_apply]; ring
    have i1 := (hX x).integrable_sq
    have i2 := ((hX x).integrable one_le_two).const_mul (2 * b x)
    have i3 : Integrable (fun k => X k x ^ 2 - 2 * b x * X k x) μ := i1.sub i2
    rw [e, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, hm, integral_const, probReal_univ, one_smul]
  rw [h2, h2, Pi.sub_apply]
  ring

/-! ### The numbers -/

theorem gammaTwo_nonneg : 0 ≤ gammaTwo := by
  unfold gammaTwo
  have h : 0 ≤ ∫ q, gammaTwoIntegrand q := integral_nonneg GammaTwo.gammaTwoIntegrand_nonneg
  positivity

/-- `K e^{-αK} ≤ 1`, `ρ ≤ 1/2` and `K ε^{1/20} ≤ 2`. -/
theorem scale_bounds {T : GoodTorusConstants} {Rstar : ℝ} {B : UpperBlock} (hB : B.Setting T Rstar) (hC : B.IsContractive) (h0 : 0 < B.ε) :
    B.ρ ≤ 1 / 2 ∧ B.K * B.ρ ≤ 1 ∧ B.K * B.ε ^ (1 / 20 : ℝ) ≤ 2 := by
  have hε := hC.le
  have hΓ : Real.Gamma (1 - alphaExp B.ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)).ne'
  have hK := hB.one_le
  have hα : 1 ≤ B.α := by change 1 ≤ alphaExp B.ε; unfold alphaExp; linarith
  have h2 : B.ρ ≤ Real.exp (-B.K) := by
    rw [UpperBlock.rho_eq hB.pos (hB.pos.trans hB.lt) hΓ]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 := Real.add_one_le_exp B.K
  have h4 : Real.exp (-B.K) * Real.exp B.K = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 := Real.exp_pos (-B.K)
  refine ⟨h2.trans (by nlinarith), (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (by nlinarith), ?_⟩
  have h6 := Real.log_le_rpow_div (x := 1 / B.ε) (one_div_nonneg.2 h0.le) (by norm_num : (0 : ℝ) < 1 / 20)
  have h7 : 0 < B.ε ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h8 : (1 / B.ε) ^ (1 / 20 : ℝ) * B.ε ^ (1 / 20 : ℝ) = 1 := by
    rw [← Real.mul_rpow (one_div_nonneg.2 h0.le) h0.le, one_div_mul_cancel h0.ne', Real.one_rpow]
  calc B.K * B.ε ^ (1 / 20 : ℝ) ≤ 1 / 16 * ((1 / B.ε) ^ (1 / 20 : ℝ) / (1 / 20)) * B.ε ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right (hB.le_log.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))) h7.le
    _ = 5 / 4 * ((1 / B.ε) ^ (1 / 20 : ℝ) * B.ε ^ (1 / 20 : ℝ)) := by ring
    _ ≤ 2 := by rw [h8]; norm_num

/-- The numbers in the proof of Proposition 19.4. -/
private theorem variance_arith {ε K ρ γ C₁ C₂ C₃ N Vb U I E : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hγ : 0 ≤ γ) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hN : 0 ≤ N) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1) (hKε : K * ε ^ (1 / 20 : ℝ) ≤ 2)
    (h1 : I ≤ (C₁ * ε ^ (21 / 20 : ℝ)) ^ 2 * N) (h2 : E ≤ γ * K * ε ^ 2 * Vb + C₂ * ε ^ 2 * N) (h3 : Vb ≤ C₃ * N) (h4 : Vb ≤ U + C₃ * ρ * N) :
    (1 + ε ^ (1 / 20 : ℝ)) * E + (1 + (ε ^ (1 / 20 : ℝ))⁻¹) * I ≤ γ * K * ε ^ 2 * U + (1 + 3 * γ * C₃ + 2 * C₂ + 2 * C₁ ^ 2) * ε ^ 2 * N := by
  set δ := ε ^ (1 / 20 : ℝ) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hε _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hε.le hε1.le (by norm_num)
  have e1 : (ε ^ (21 / 20 : ℝ)) ^ 2 = ε ^ 2 * δ ^ 2 := by
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    norm_num
  have a1 : (1 + δ⁻¹) * I ≤ 2 * C₁ ^ 2 * ε ^ 2 * N := by
    have b1 : (1 + δ⁻¹) * δ ^ 2 ≤ 2 := by
      have : (1 + δ⁻¹) * δ ^ 2 = δ ^ 2 + δ := by field_simp
      nlinarith
    calc _ ≤ (1 + δ⁻¹) * ((C₁ * ε ^ (21 / 20 : ℝ)) ^ 2 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + δ⁻¹) * δ ^ 2 * (C₁ ^ 2 * ε ^ 2 * N) := by rw [mul_pow, e1]; ring
      _ ≤ 2 * (C₁ ^ 2 * ε ^ 2 * N) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = _ := by ring
  have a2 : (1 + δ) * E ≤ γ * K * ε ^ 2 * Vb + γ * (K * δ) * ε ^ 2 * Vb + 2 * C₂ * ε ^ 2 * N := by
    have b1 : (1 + δ) * (C₂ * ε ^ 2 * N) ≤ 2 * (C₂ * ε ^ 2 * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + δ)
    linarith
  have a3 : γ * (K * δ) * ε ^ 2 * Vb ≤ 2 * γ * C₃ * ε ^ 2 * N := by
    calc _ ≤ γ * (K * δ) * ε ^ 2 * (C₃ * N) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = K * δ * (γ * ε ^ 2 * (C₃ * N)) := by ring
      _ ≤ 2 * (γ * ε ^ 2 * (C₃ * N)) := mul_le_mul_of_nonneg_right hKε (by positivity)
      _ = _ := by ring
  have a4 : γ * K * ε ^ 2 * Vb ≤ γ * K * ε ^ 2 * U + γ * C₃ * ε ^ 2 * N := by
    calc _ ≤ γ * K * ε ^ 2 * (U + C₃ * ρ * N) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = γ * K * ε ^ 2 * U + K * ρ * (γ * C₃ * ε ^ 2 * N) := by ring
      _ ≤ γ * K * ε ^ 2 * U + 1 * (γ * C₃ * ε ^ 2 * N) := add_le_add_right (mul_le_mul_of_nonneg_right hKρ (by positivity)) _
      _ = _ := by ring
  have a5 : 0 ≤ ε ^ 2 * N := by positivity
  linarith

/-- `k̃(0)` has the law `B.gauss`. -/
private theorem map_comparison {B : UpperBlock} (hS : (B.D * B.S⁻¹).PosSemidef) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {kt : ℝ≥0 → Ω → B.Fld} (hk : B.IsComparisonField kt P) :
    P.map (kt 0) = B.gauss := by
  have hG : IsGaussianProcess (fun x ω => kt 0 ω x) P := hk.gaussian.comp_right fun x : TorusSite B.N => ((0 : ℝ≥0), x)
  have hL (x : TorusSite B.N) : MemLp (fun ω => kt 0 ω x) 2 P := (hG.hasGaussianLaw_eval x).memLp_two
  have := hG.isProbabilityMeasure
  refine ObsLaws.map_eq_centredGaussian (hk.measurable 0) hG (hk.mean_zero 0) hS fun x y => ?_
  rw [covariance_eq_sub (hL x) (hL y), hk.mean_zero, zero_mul, sub_zero]
  refine (hk.covariance 0 0 x y).trans ?_
  simp

/-- Young's inequality for `|X - Ψ|²`. -/
private theorem sqNorm_sub_le {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (a b : TorusField N) : sqNorm a ≤ (1 + δ) * sqNorm b + (1 + δ⁻¹) * sqNorm (a + b) := by
  simp only [sqNorm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.add_apply]
  have h1 : 0 ≤ δ⁻¹ * (a x + b x + δ * b x) ^ 2 := by positivity
  have h2 : δ⁻¹ * (a x + b x + δ * b x) ^ 2 = δ⁻¹ * (a x + b x) ^ 2 + 2 * (a x + b x) * b x + δ * b x ^ 2 := by field_simp; ring
  linarith [(by ring : (a x + b x) ^ 2 - 2 * (a x + b x) * b x + b x ^ 2 = a x ^ 2)]

end BlockVar

open BlockVar

/-- **Proposition 19.4, One block** (`Phi44Eps.BlockVariance.Stmt`, `p.upper.block`). -/
theorem blockVariance : Phi44Eps.BlockVariance.Stmt := by
  filter_upwards [gaussianReduction, secondOrderVariance, varBds] with Cw h1 h2 h3 T
  obtain ⟨C₁, hC₁, -, -, h1⟩ := h1 T
  obtain ⟨C₂, hC₂, -, -, h2⟩ := h2 T
  obtain ⟨C₃, hC₃, -, -, h3⟩ := h3 T
  have hγ := gammaTwo_nonneg
  refine ⟨1 + 3 * gammaTwo * C₃ + 2 * C₂ + 2 * C₁ ^ 2, by positivity, 1, one_pos, ((h1.and h2).and h3).mono ?_⟩
  rintro A - ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩
  refine ⟨min ε₁ (min ε₂ ε₃), ⟨lt_min hε₁.1 (lt_min hε₂.1 hε₃.1), (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ r R
  simp only [lt_min_iff] at hε
  obtain ⟨n₀, h2⟩ := h2 ε ⟨h0, hε.2.1⟩ r R
  refine ⟨n₀, ?_⟩
  rintro B rfl hB hr hR hn h J hJ v
  have hε1 : B.ε < 1 := hε.1.trans hε₁.2
  obtain ⟨i2, b2⟩ := h2 B rfl hB hr hR hn h v
  have F := h3 B.ε ⟨h0, hε.2.2⟩ B rfl hB
  obtain ⟨Ω, _, P, hr, kt, ubar, hP, hlaw, hk, i1, b1, -⟩ := h1 B.ε ⟨h0, hε.1⟩ B rfl hB h J hJ v
  have hPo := Transport.isProbabilityMeasure_obs F.contractive h
  obtain ⟨m1, -, m3, -⟩ := transportMartingale B F.contractive h J hJ v
  have hcu : Continuous (B.u' J v) := ((Transport.continuous_G F.contractive).matrix_mulVec ((hJ.continuous.matrix_mulVec continuous_const).const_smul B.ρ)).const_smul B.d
  have hL := memLp_of_integrable_sqNorm hcu.aestronglyMeasurable m3
  have hbest := integral_sub_mean hL (fun x => (m1 x).2)
  refine ⟨(hbest (B.u h v)).1, ?_⟩
  obtain ⟨k1, k2, k3⟩ := scale_bounds hB F.contractive h0
  refine le_trans ?_ (variance_arith h0 hε1 hγ hC₂ hC₃ (sum_nonneg fun x _ => mul_nonneg ((by decide : Even 40).pow_nonneg _) (sq_nonneg _)) (zero_le_one.trans hB.one_le) k2 k3 b1 b2 (F.vbar_le_normSq h v) (F.vbar_le h J hJ k1 v))
  -- on the probability space of Lemma 19.6
  have hmap := map_comparison F.posSemidef hk
  have hm0 := (hk.measurable 0).aemeasurable (μ := P)
  have j1 : Integrable (fun ω => sqNorm (B.Ψ h v (kt 0 ω))) P := by
    rw [← hmap] at i2
    exact i2.comp_aemeasurable (g := fun q => sqNorm (B.Ψ h v q)) hm0
  have j2 : ∫ ω, sqNorm (B.Ψ h v (kt 0 ω)) ∂P = ∫ q, sqNorm (B.Ψ h v q) ∂B.gauss := by
    rw [← hmap] at i2 ⊢
    exact (integral_map hm0 i2.aestronglyMeasurable).symm
  have j3 : ∫ ω, sqNorm (B.u' J v (hr ω) - ubar) ∂P = ∫ k, sqNorm (B.u' J v k - ubar) ∂B.obs h := by
    rw [← hlaw.map_eq]
    refine (integral_map hlaw.aemeasurable (f := fun k => sqNorm (B.u' J v k - ubar)) ?_).symm
    rw [hlaw.map_eq]
    exact (hbest ubar).1.aestronglyMeasurable
  have hδ : 0 < B.ε ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos h0 _
  calc ∫ k, sqNorm (B.u' J v k - B.u h v) ∂B.obs h ≤ ∫ k, sqNorm (B.u' J v k - ubar) ∂B.obs h := by
        rw [(hbest ubar).2]
        exact le_add_of_nonneg_right (sqNorm_nonneg _)
    _ = ∫ ω, sqNorm (B.u' J v (hr ω) - ubar) ∂P := j3.symm
    _ ≤ ∫ ω, ((1 + B.ε ^ (1 / 20 : ℝ)) * sqNorm (B.Ψ h v (kt 0 ω)) + (1 + (B.ε ^ (1 / 20 : ℝ))⁻¹) * sqNorm (B.u' J v (hr ω) - ubar + B.Ψ h v (kt 0 ω))) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sqNorm_nonneg _) ((j1.const_mul _).add (i1.const_mul _)) (ae_of_all _ fun ω => sqNorm_sub_le hδ _ _)
    _ = _ := by rw [integral_add (j1.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, j2]

end Phi44Eps.Proofs
