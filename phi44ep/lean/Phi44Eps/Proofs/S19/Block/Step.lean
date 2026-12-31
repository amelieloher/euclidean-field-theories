module

public import Phi44Eps.Defs.S19.Block
public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.S19.Block.First
import Phi44Eps.Proofs.S19.Block.Tower
import Phi44Eps.Proofs.S19.Block.Variance
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Martingale
import Phi44Eps.Proofs.S9.Size.Amplitude
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# One step of the chain of blocks

Paper `paper/phi44eps.tex`, proof of Lemma 19.8, lines 8557–8576. For one block, a source `h_R` and a vector `v` that are functions of the observations at the lengths `≥ R`:
* `weight_next`: the weighted norm of `v'` given `h_R = h` is at most `C|v|² + C e^{-K} ‖v‖_h²` (line 8569);
* `chain_step`: the four inequalities between the second moments at the two ends of the block.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.BlockChain

open BlockVar GaussReduction

/-- The norm of `v'` with the weights at the length `r`: it is `‖v'‖²` for the next block. -/
@[expose] noncomputable def nextSq (B : UpperBlock) (J : B.Fld → B.Mat) (v k : B.Fld) : ℝ := ∑ x, B.wr k x ^ 40 * B.v' J v k x ^ 2

/-- The bounds that the recursion needs besides Proposition 19.4 and e.upper.size. -/
structure StepBds (C : ℝ) (B : UpperBlock) : Prop where
  contractive : B.IsContractive
  weight : ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → ∀ v : B.Fld, ∃ f : B.Fld, (∀ k x, |B.v' J v k x| ≤ f x) ∧ sqNorm f ≤ C * sqNorm v ∧ B.normSq h f ≤ C * B.normSq h v
  u_le : ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → B.ρ ≤ 1 / 2 → ∀ v : B.Fld, sqNorm (B.u h v) ≤ C * B.normSq h v

theorem stepBds : ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B => StepBds C B := by
  refine forUpperConstants_of_bds (P := fun C _ B => StepBds C B) fun C₀ c₀ hC₀ hc₀ => ⟨2 * firstConst C₀ c₀ + 8 * (wtConst c₀ * C₀) ^ 2, ?_, fun B H => ⟨H.contractive, fun h J hJ v => ?_, fun h J hJ hρ v => ?_⟩⟩
  · have h1 := firstConst_nonneg (c := c₀) hC₀
    have h2 := one_le_wtConst hc₀
    positivity
  · have h1 := firstConst_nonneg (c := c₀) hC₀
    have h2 : (wtConst c₀ * C₀) ^ 2 ≤ 2 * firstConst C₀ c₀ + 8 * (wtConst c₀ * C₀) ^ 2 := by nlinarith [sq_nonneg (wtConst c₀ * C₀)]
    exact ⟨vplus B v, abs_v'_le H hJ v, (sqNorm_vplus H v).trans (mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg v)), (normSq_vplus H h v).trans (mul_le_mul_of_nonneg_right h2 (normSq_nonneg h v))⟩
  · have hF := firstConst_nonneg (c := c₀) hC₀
    have hN := normSq_nonneg h v
    have h1 := first_order H hJ v
    have h2 := (lead_le H hρ v).trans (mul_le_mul_of_nonneg_left (sqNorm_vbar_le H h v) (by norm_num))
    have h3 : B.ε ^ 2 / B.ρ ^ 2 ≤ 1 := (div_le_one (pow_pos H.rho_pos 2)).2 (pow_le_pow_left₀ H.eps_pos.le H.eps_le_rho_one 2)
    have h4 : firstConst C₀ c₀ * (B.ε ^ 2 / B.ρ ^ 2) * B.normSq h v ≤ firstConst C₀ c₀ * B.normSq h v := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hF h3) hN
    have h5 : sqNorm (B.u h v) ≤ 2 * sqNorm (B.u h v - lead B v) + 2 * sqNorm (lead B v) := by
      simp only [sqNorm, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (B.u h v x - 2 * lead B v x)]
    linarith

/-- **The weighted norm of `v'`** (line 8569). -/
theorem weight_next {B : UpperBlock} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hα : 1 ≤ 20 * (3 - B.α)) (H : StepBds C₂ B) {h : B.Fld}
    (hs : ∀ x : TorusSite B.N, Integrable (fun k => B.wr k x ^ 40) (B.obs h) ∧ ∫ k, B.wr k x ^ 40 ∂B.obs h ≤ C₁ * (1 + (B.r / B.R) ^ ((3 - B.α) / 2) * torusSourceAmplitude B.N B.ε B.R x h) ^ 40)
    {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) (v : B.Fld) :
    Integrable (nextSq B J v) (B.obs h) ∧ ∫ k, nextSq B J v k ∂B.obs h ≤ 2 ^ 39 * C₁ * C₂ * (sqNorm v + Real.exp (-B.K) * B.normSq h v) := by
  have hB := H.contractive
  have hr := hB.pos
  have hR := hr.trans hB.lt
  obtain ⟨f, h1, h2, h3⟩ := H.weight h J hJ v
  have hq0 : 0 < B.r / B.R := div_pos hr hR
  have hq1 : B.r / B.R ≤ 1 := (div_le_one hR).2 hB.lt.le
  have hK : Real.exp (-B.K) = B.r / B.R := by rw [UpperBlock.K, ← Real.log_inv, inv_div, Real.exp_log hq0]
  set t := (B.r / B.R) ^ ((3 - B.α) / 2) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hq0.le _
  have ht40 : t ^ 40 ≤ B.r / B.R := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by push_cast; linarith)).trans_eq (Real.rpow_one _)
  have hwr (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.wr k x := BlockWeights.amp_nonneg hr k x
  have h4 (k : B.Fld) (x : TorusSite B.N) : B.wr k x ^ 40 * B.v' J v k x ^ 2 ≤ B.wr k x ^ 40 * f x ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hwr k x) 40)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 k x) 2
  have hm (x : TorusSite B.N) : Measurable fun k : B.Fld => B.wr k x ^ 40 * B.v' J v k x ^ 2 :=
    ((ObsSize.measurable_amplitudeFrom.const_add 1).pow_const 40).mul ((((continuous_apply x).comp ((hJ.continuous.matrix_mulVec continuous_const).const_smul B.ρ)).measurable).pow_const 2)
  have i1 (x : TorusSite B.N) : Integrable (fun k => B.wr k x ^ 40 * f x ^ 2) (B.obs h) := (hs x).1.mul_const _
  have i2 (x : TorusSite B.N) : Integrable (fun k => B.wr k x ^ 40 * B.v' J v k x ^ 2) (B.obs h) := (i1 x).mono' (hm x).aestronglyMeasurable (ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hwr k x) 40) (sq_nonneg _))]
    exact h4 k x)
  refine ⟨integrable_finsetSum _ fun x _ => i2 x, ?_⟩
  have h5 (x : TorusSite B.N) : ∫ k, B.wr k x ^ 40 * B.v' J v k x ^ 2 ∂B.obs h ≤ 2 ^ 39 * C₁ * (f x ^ 2 + B.r / B.R * (B.w h x ^ 40 * f x ^ 2)) := by
    have a0 : 0 ≤ torusSourceAmplitude B.N B.ε B.R x h := BlockWeights.amplitude_nonneg hR h x
    have a1 : (1 + t * torusSourceAmplitude B.N B.ε B.R x h) ^ 40 ≤ 2 ^ 39 * (1 + B.r / B.R * B.w h x ^ 40) := by
      refine (add_pow_le zero_le_one (mul_nonneg ht0 a0) 40).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [one_pow, mul_pow]
      exact add_le_add_right (mul_le_mul ht40 (pow_le_pow_left₀ a0 (le_add_of_nonneg_left zero_le_one) 40) (pow_nonneg a0 40) hq0.le) 1
    calc _ ≤ ∫ k, B.wr k x ^ 40 * f x ^ 2 ∂B.obs h := integral_mono (i2 x) (i1 x) fun k => h4 k x
      _ = (∫ k, B.wr k x ^ 40 ∂B.obs h) * f x ^ 2 := integral_mul_const _ _
      _ ≤ C₁ * (2 ^ 39 * (1 + B.r / B.R * B.w h x ^ 40)) * f x ^ 2 := mul_le_mul_of_nonneg_right ((hs x).2.trans (mul_le_mul_of_nonneg_left a1 hC₁.le)) (sq_nonneg _)
      _ = _ := by ring
  simp only [nextSq]
  rw [integral_finsetSum _ fun x _ => i2 x, hK]
  refine (sum_le_sum fun x _ => h5 x).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  calc _ ≤ 2 ^ 39 * C₁ * (C₂ * sqNorm v + B.r / B.R * (C₂ * B.normSq h v)) := mul_le_mul_of_nonneg_left (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hq0.le)) (by positivity)
    _ = _ := by ring

/-- `E|u'|² = |u|² + E|u' - u|²` in one block (e.upper.mart). -/
private theorem integral_u' {B : UpperBlock} (hB : B.IsContractive) {h : B.Fld} {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) (v : B.Fld) :
    ∫ k, sqNorm (B.u' J v k) ∂B.obs h = ∫ k, sqNorm (B.u' J v k - B.u h v) ∂B.obs h + sqNorm (B.u h v) := by
  have hP := Transport.isProbabilityMeasure_obs hB h
  obtain ⟨m1, -, m3, -⟩ := transportMartingale B hB h J hJ v
  have hc : Continuous (B.u' J v) := ((Transport.continuous_G hB).matrix_mulVec ((hJ.continuous.matrix_mulVec continuous_const).const_smul B.ρ)).const_smul B.d
  have h1 := (integral_sub_mean (memLp_of_integrable_sqNorm hc.aestronglyMeasurable m3) (fun x => (m1 x).2) 0).2
  simpa only [sub_zero] using h1

/-- **One step of the chain** (lines 8562–8575). -/
theorem chain_step {B : UpperBlock} (hB : B.IsContractive) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : IsTorusChain B.N B.ε B.g B.lam ⊤ 0 φ H P)
    {J : B.Fld → B.Fld → B.Mat} (hJc : Continuous fun p : B.Fld × B.Fld => J p.1 p.2) (hJ : ∀ h, B.IsTransport h (J h)) {W : Ω → B.Fld} (hW : Measurable[obsSigma H (coarseLengths B.R ⊤)] W) {a b C : ℝ}
    (hvar : ∀ h v : B.Fld, ∫ k, sqNorm (B.u' (J h) v k - B.u h v) ∂B.obs h ≤ a * sqNorm (B.u h v) + b * B.normSq h v)
    (hwt : ∀ h v : B.Fld, Integrable (nextSq B (J h) v) (B.obs h) ∧ ∫ k, nextSq B (J h) v k ∂B.obs h ≤ C * sqNorm v + 1 / 2 * B.normSq h v)
    (iu : Integrable (fun ω => sqNorm (B.u (H B.R ω) (W ω))) P) (iv : Integrable (fun ω => sqNorm (W ω)) P) (iw : Integrable (fun ω => B.normSq (H B.R ω) (W ω)) P) :
    (Integrable (fun ω => sqNorm (B.u' (J (H B.R ω)) (W ω) (H B.r ω))) P ∧ Integrable (fun ω => sqNorm (B.v' (J (H B.R ω)) (W ω) (H B.r ω))) P ∧
      Integrable (fun ω => nextSq B (J (H B.R ω)) (W ω) (H B.r ω)) P) ∧
    ∫ ω, sqNorm (B.u (H B.R ω) (W ω)) ∂P ≤ ∫ ω, sqNorm (B.u' (J (H B.R ω)) (W ω) (H B.r ω)) ∂P ∧
    ∫ ω, sqNorm (B.u' (J (H B.R ω)) (W ω) (H B.r ω)) ∂P ≤ (1 + a) * ∫ ω, sqNorm (B.u (H B.R ω) (W ω)) ∂P + b * ∫ ω, B.normSq (H B.R ω) (W ω) ∂P ∧
    ∫ ω, sqNorm (B.v' (J (H B.R ω)) (W ω) (H B.r ω)) ∂P ≤ B.ρ * ∫ ω, sqNorm (W ω) ∂P + (1 - B.ρ) * ∫ ω, sqNorm (B.u' (J (H B.R ω)) (W ω) (H B.r ω)) ∂P ∧
    ∫ ω, nextSq B (J (H B.R ω)) (W ω) (H B.r ω) ∂P ≤ C * ∫ ω, sqNorm (W ω) ∂P + 1 / 2 * ∫ ω, B.normSq (H B.R ω) (W ω) ∂P := by
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : B.Fld) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hsq : Continuous (sqNorm : B.Fld → ℝ) := continuous_finsetSum _ fun x _ => (continuous_apply x).pow 2
  have hv' : Continuous fun p : B.Fld × B.Fld × B.Fld => B.v' (J p.2.1) p.1 p.2.2 := ((hJc.comp continuous_snd).matrix_mulVec continuous_fst).const_smul B.ρ
  have hu' : Continuous fun p : B.Fld × B.Fld × B.Fld => B.u' (J p.2.1) p.1 p.2.2 := (((Transport.continuous_G hB).comp (continuous_snd.comp continuous_snd)).matrix_mulVec hv').const_smul B.d
  have hnx : Measurable fun p : B.Fld × B.Fld × B.Fld => nextSq B (J p.2.1) p.1 p.2.2 := by
    refine Finset.measurable_fun_sum _ fun x _ => ?_
    have m1 : Measurable fun k : B.Fld => B.wr k x ^ 40 := (ObsSize.measurable_amplitudeFrom.const_add 1).pow_const 40
    exact (m1.comp (measurable_snd.comp measurable_snd)).mul (((continuous_apply x).comp hv').measurable.pow_const 2)
  have hwr (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.wr k x := BlockWeights.amp_nonneg hB.pos k x
  have next {Φ : B.Fld → B.Fld → B.Fld → ℝ} (hΦ : Measurable fun p : B.Fld × B.Fld × B.Fld => Φ p.1 p.2.1 p.2.2) (h0 : ∀ v h k, 0 ≤ Φ v h k) (hi : ∀ v h, Integrable (Φ v h) (B.obs h)) {b : Ω → ℝ}
      (hbi : Integrable b P) (hle : ∀ ω, ∫ k, Φ (W ω) (H B.R ω) k ∂B.obs (H B.R ω) ≤ b ω) :=
    BlockTower.integral_next hB.nonneg hB.le hB.ferroParam hb hch hB.pos hB.lt.le ENNReal.ofReal_lt_top hW hΦ h0 hi hbi hle
  have hmart (h v : B.Fld) := transportMartingale B hB h (J h) (hJ h) v
  have hρ := Transport.one_sub_rho_nonneg hB
  have b1 (ω : Ω) : ∫ k, sqNorm (B.u' (J (H B.R ω)) (W ω) k) ∂B.obs (H B.R ω) ≤ (1 + a) * sqNorm (B.u (H B.R ω) (W ω)) + b * B.normSq (H B.R ω) (W ω) := by
    rw [integral_u' hB (hJ _)]
    linarith [hvar (H B.R ω) (W ω)]
  have jb1 := (iu.const_mul (1 + a)).add (iw.const_mul b)
  obtain ⟨u1, u2, u3⟩ := next (Φ := fun v h k => sqNorm (B.u' (J h) v k)) (hsq.comp hu').measurable (fun _ _ _ => sqNorm_nonneg _) (fun v h => (hmart h v).2.2.1) jb1 b1
  have jb2 := (iv.const_mul B.ρ).add (u2.const_mul (1 - B.ρ))
  obtain ⟨v1, v2, v3⟩ := next (Φ := fun v h k => sqNorm (B.v' (J h) v k)) (hsq.comp hv').measurable (fun _ _ _ => sqNorm_nonneg _) (fun v h => (hmart h v).2.1) jb2 fun ω => (hmart (H B.R ω) (W ω)).2.2.2
  have jb3 := (iv.const_mul C).add (iw.const_mul (1 / 2))
  obtain ⟨w1, w2, w3⟩ := next (Φ := fun v h k => nextSq B (J h) v k) hnx (fun _ _ k => sum_nonneg fun x _ => mul_nonneg (pow_nonneg (hwr k x) 40) (sq_nonneg _)) (fun v h => (hwt h v).1) jb3 fun ω => (hwt (H B.R ω) (W ω)).2
  refine ⟨⟨u1, v1, w1⟩, ?_, ?_, ?_, ?_⟩
  · rw [u3]
    refine integral_mono iu u2 fun ω => ?_
    change _ ≤ ∫ k, sqNorm (B.u' (J (H B.R ω)) (W ω) k) ∂B.obs (H B.R ω)
    rw [integral_u' hB (hJ _)]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sqNorm_nonneg _)
  · rw [u3, ← integral_const_mul, ← integral_const_mul, ← integral_add (iu.const_mul _) (iw.const_mul _)]
    exact integral_mono u2 jb1 b1
  · rw [v3, u3, ← integral_const_mul, ← integral_const_mul, ← integral_add (iv.const_mul _) (u2.const_mul _)]
    exact integral_mono v2 jb2 fun ω => (hmart (H B.R ω) (W ω)).2.2.2
  · rw [w3, ← integral_const_mul, ← integral_const_mul, ← integral_add (iv.const_mul _) (iw.const_mul _)]
    exact integral_mono w2 jb3 fun ω => (hwt (H B.R ω) (W ω)).2

end Phi44Eps.Proofs.BlockChain
