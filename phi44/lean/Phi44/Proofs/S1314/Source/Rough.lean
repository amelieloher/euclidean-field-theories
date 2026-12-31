module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S8b.Exports
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The rough prediction bounds of Lemma 13.4, Step 1, for tuned tori. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Source

private theorem perpPart_congr {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F F' : TorusField N → ℂ} (h : F =ᵐ[μ] F') :
    perpPart μ Y F =ᵐ[μ] perpPart μ Y F' := by
  have hInner : l2Inner μ Y F = l2Inner μ Y F' :=
    integral_congr_ae (h.mono fun _ hx => congrArg (_ * ·) hx)
  filter_upwards [h] with φ hφ
  simp only [perpPart, hInner, hφ]

private theorem nat_le_rpow_eventually {κ K : ℝ} (hκ : 0 < κ) (hK : 0 < K) :
    ∀ᶠ b : ℕ in atTop, K ≤ (b : ℝ) ^ κ := by
  obtain ⟨B, hB⟩ := exists_nat_ge (K ^ κ⁻¹)
  filter_upwards [eventually_ge_atTop B] with b hb
  calc
    K = (K ^ κ⁻¹) ^ κ := by rw [← Real.rpow_mul hK.le, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
    _ ≤ (b : ℝ) ^ κ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) (hB.trans (Nat.cast_le.mpr hb)) hκ.le

private theorem rough_rate {b K κ : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hKb : K ≤ b ^ κ) (d : ℕ) :
    (K / b) ^ d ≤ b ^ (-((1 - κ) * (d : ℝ))) := by
  calc
    (K / b) ^ d ≤ (b ^ κ / b) ^ d :=
      pow_le_pow_left₀ (div_nonneg hK hb.le) (div_le_div_of_nonneg_right hKb hb.le) _
    _ = _ := by
      have h : b ^ κ / b = b ^ (κ - 1) := by rw [Real.rpow_sub hb, Real.rpow_one]
      rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      congr 1
      ring

/-- Step 1 at the tuned masses and in the encoding of the target. The last two
estimates use the smooth representative of the conditional prediction from (S5). -/
public theorem roughPrediction (hExports : FlowExports.Stmt) (hPredict : PredictEqSpinsTo.Stmt) :
    TunedSetup.Eventually fun D => ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M, 1 ≤ M → ∀ n (hn : n ≤ M),
      ∀ k : TorusSite (D.side M), k ≠ 0 →
      let i := momentumLevel D.b (momNorm k)
      i ≤ n →
      let a := C * |T.coup M i| * (D.b : ℝ) ^ (-((1 - D.kap) * ((n : ℝ) - i))) *
        Real.sqrt (sqNorm (T.gibbs M) (wave k)).toReal
      let U := predictionPerp D.b D.Q M (T.lam M) g n k
      let V := perpPart (T.law M n) (wave (foldMomentum k))
          ((depthChain D.b D.Q M (T.lam M) g).spinsTo n hn (wave k))
      U =ᵐ[T.law M n] V ∧ ContDiff ℝ 3 U ∧
        sqNorm (T.law M n) V ≤ ENNReal.ofReal (a ^ 2) ∧
        sqNormField (T.law M n) (classicalGrad U) ≤ ENNReal.ofReal (a ^ 2) ∧
        ∀ φ xs, ‖derivEntryC 3 U φ xs‖ ≤
          a * ((D.levSide M n : ℝ) ^ 2)⁻¹ * envGrowth (ρ / 2) 1 xs φ := by
  obtain ⟨K, hK, hExports⟩ := hExports
  obtain ⟨ρ, hExports, hρ⟩ := (hExports.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  unfold TunedSetup.Eventually
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  filter_upwards [hExports, nat_le_rpow_eventually hκ hK, eventually_ge_atTop 3] with b hB hKb hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hB hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hOut
  obtain ⟨C, hC, hOut⟩ := hOut
  refine ⟨ρ, hρ, C, hC, ?_⟩
  filter_upwards [hOut, self_mem_nhdsWithin] with g hOut (hg : 0 < g)
  intro T M hM n hn k hk i hi a U V
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hData := hOut M s (T.lam M) (T.isTunedMass M hM) _ r _ hr n hn
  obtain ⟨_, hSmooth, _, hEst⟩ := hData.2.2.2.2.2 k
  obtain ⟨hUNorm, hGrad, hThird⟩ := hEst hk hi
  have hAE : U =ᵐ[T.law M n] V :=
    perpPart_congr (hPredict b Q M (T.lam M) g hg (wave k) (hData.2.2.2.2.1 k).1 n hn)
  have hRate : (K / (b : ℝ)) ^ (n - i) ≤ (b : ℝ) ^ (-((1 - κ) * ((n : ℝ) - i))) := by
    rw [← Nat.cast_sub hi]
    exact rough_rate (by exact_mod_cast bpos) hK.le hKb _
  let normX := Real.sqrt (sqNorm (T.gibbs M) (wave k)).toReal
  let a₀ := C * T.coup M i * (K / (b : ℝ)) ^ (n - i) * normX
  have hk0 : 0 ≤ (K / (b : ℝ)) ^ (n - i) := by positivity
  have hAbs : |a₀| ≤ a := by
    dsimp [a₀, a]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hC.le, abs_of_nonneg hk0,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRate (mul_nonneg hC.le (abs_nonneg _))) (Real.sqrt_nonneg _)
  have hSq : ENNReal.ofReal (a₀ ^ 2) ≤ ENNReal.ofReal (a ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a₀) hAbs 2
  have hNormEq : sqNorm (T.law M n) U = sqNorm (T.law M n) V :=
    lintegral_congr_ae (hAE.mono fun _ he => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) he)
  refine ⟨hAE, hSmooth, hNormEq ▸ hUNorm.trans hSq, hGrad.trans hSq, fun φ xs => ?_⟩
  have hEnv : 0 ≤ envGrowth (ρ / 2) 1 xs φ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    positivity
  have hBound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self a₀).trans hAbs) (by positivity :
      0 ≤ ((levelSide Q b M n : ℝ) ^ 2)⁻¹)) hEnv
  exact (hThird φ xs).trans hBound

/-- The desired decay for the entry level and its immediate successor.
One factor depending only on the setup absorbs the difference between
the two exponents on these levels. -/
public theorem prediction_entry_levels (hExports : FlowExports.Stmt) (hPredict : PredictEqSpinsTo.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M, 1 ≤ M → ∀ j (hj : j ≤ M),
      ∀ k : TorusSite (D.side M), k ≠ 0 →
      let i := momentumLevel D.b (momNorm k)
      i ≤ j → j ≤ i + 1 →
      sqNorm (T.law M j) (perpPart (T.law M j) (wave (foldMomentum k))
          ((depthChain D.b D.Q M (T.lam M) g).spinsTo j hj (wave k))) ≤
        ENNReal.ofReal ((C * T.coup M i * (D.b : ℝ) ^ (-((1 + D.kap / 2) * ((j : ℝ) - i)))) ^ 2 *
          (sqNorm (T.gibbs M) (wave k)).toReal) := by
  have hh := roughPrediction hExports hPredict
  unfold TunedSetup.Eventually at hh ⊢
  filter_upwards [hh, self_mem_nhdsWithin] with κ hh (hκ : 0 < κ)
  filter_upwards [hh] with b hh
  intro hb ho
  filter_upwards [hh hb ho] with θ hh
  intro Q hQ hRatio
  filter_upwards [hh Q hQ hRatio] with Cbar hh
  filter_upwards [hh] with K' hh
  obtain ⟨_, _, C, hC, hP⟩ := hh
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let c := (b : ℝ) ^ (3 * κ / 2)
  refine ⟨C * c, by dsimp [c]; positivity, hP.mono ?_⟩
  intro g hP T M hM j hj k hk i hi hj'
  have h := (hP T M hM j hj k hk hi).2.2.1
  let d : ℝ := (j : ℝ) - i
  have hd : d ≤ 1 := by
    have hh : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj'
    dsimp [d]
    linarith only [hh]
  have hRate : (b : ℝ) ^ (-((1 - κ) * d)) ≤ c * (b : ℝ) ^ (-((1 + κ / 2) * d)) := by
    dsimp only [c]
    rw [← Real.rpow_add hb₀]
    exact Real.rpow_le_rpow_of_exponent_le hb₁ (by nlinarith only [mul_le_mul_of_nonneg_left hd hκ.le])
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let X := (sqNorm (T.gibbs M) (wave k)).toReal
  change (C * |T.coup M i| * (b : ℝ) ^ (-((1 - κ) * d)) * Real.sqrt X) ^ 2 ≤
    ((C * c) * T.coup M i * (b : ℝ) ^ (-((1 + κ / 2) * d))) ^ 2 * X
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRate (mul_nonneg hC.le (abs_nonneg (T.coup M i))))
    (Real.sqrt_nonneg X)
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  simp only [mul_pow, sq_abs, Real.sq_sqrt hX]
  ring

end Phi44.Proofs.Source
