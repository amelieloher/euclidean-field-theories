module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.CBound.Norm
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Phi44.Proofs.S1314.Short.Momentum

/-! # The short-wave source in (e.source), paper lines 4645–4647 -/

open Filter MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology

namespace Phi44.Proofs.Short

open CBound

private theorem pair_integrable {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {Y F : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x => conj (Y x) * F x) μ := by
  have hc : MemLp (fun x => conj (Y x)) 2 μ :=
    hY.of_le ((Complex.continuous_conj).comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ fun x => (Complex.norm_conj (Y x)).le)
  exact hc.integrable_mul hF

private theorem perp_add {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F G : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    perpPart μ Y (F + G) = perpPart μ Y F + perpPart μ Y G := by
  have hi : l2Inner μ Y (F + G) = l2Inner μ Y F + l2Inner μ Y G := by
    simpa only [l2Inner, Pi.add_apply, mul_add] using
      (integral_add (pair_integrable hY hF) (pair_integrable hY hG))
  funext x
  simp only [perpPart, Pi.add_apply, hi]
  ring

private theorem perp_smul {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (Y F : TorusField N → ℂ) (a : ℂ) :
    perpPart μ Y (a • F) = a • perpPart μ Y F := by
  have hi : l2Inner μ Y (a • F) = a * l2Inner μ Y F := by
    unfold l2Inner
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, integral_const_mul]
  funext x
  simp only [perpPart, Pi.smul_apply, smul_eq_mul, hi]
  ring

private theorem perp_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    MemLp (perpPart μ Y F) 2 μ :=
  hF.sub (hY.const_mul _)

private theorem memLp_of_perp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : MemLp (perpPart μ Y F) 2 μ) :
    MemLp F 2 μ := by
  have he : F = perpPart μ Y F + (l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)) • Y := by
    funext x
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel]
  rw [he]
  exact hF.add (hY.const_smul _)

private theorem perp_memLp_of_bound {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : Continuous F)
    {A : ℝ} (h : sqNorm μ (perpPart μ Y F) ≤ ENNReal.ofReal (A ^ 2)) :
    MemLp (perpPart μ Y F) 2 μ := by
  apply memLp_of_sqNorm _ (h.trans_lt ENNReal.ofReal_lt_top)
  exact hF.aestronglyMeasurable.sub (hY.const_mul _).aestronglyMeasurable

private theorem generator_continuous {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 1 H) (p : TorusSite N) : Continuous (generator H (wave p)) := by
  rw [show generator H (wave p) = (fun φ => -∑ x, (sitePartial x H φ : ℂ) * waveCoeff p x) from
    funext (exports_generator_wave H p)]
  apply Continuous.neg
  apply continuous_finsetSum _ fun x _ => ?_
  exact (Complex.continuous_ofReal.comp ((hH.continuous_fderiv (by simp)).clm_apply continuous_const)).mul continuous_const

private theorem projected_generator {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (Y L W : TorusField N → ℂ) (hY : MemLp Y 2 μ) (hL : Continuous L) (hW : Continuous W)
    {C v gj : ℝ} (hC : 0 < C) (hgj : 0 < gj) (hgj1 : gj ≤ 1) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2)
    (h1 : sqNorm μ (perpPart μ Y (L + ((v ^ 2 * gj : ℝ) : ℂ) • W)) ≤ ENNReal.ofReal ((C * gj ^ 2) ^ 2))
    (h2 : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2)) :
    MemLp L 2 μ ∧ lpNorm (perpPart μ Y L) 2 μ ≤ 5 * C * gj := by
  let a : ℂ := ↑(v ^ 2 * gj : ℝ)
  have hLW : Continuous (L + a • W) := hL.add (hW.const_smul a)
  have hP₁ := perp_memLp_of_bound hY hLW h1
  have hP₂ := perp_memLp_of_bound hY hW h2
  have hWL := memLp_of_perp hY hP₂
  have hLL : MemLp L 2 μ := by
    simpa only [add_sub_cancel_right] using (memLp_of_perp hY hP₁).sub (hWL.const_smul a)
  have hsplit : perpPart μ Y L = perpPart μ Y (L + a • W) - a • perpPart μ Y W := by
    rw [perp_add hY hLL (hWL.const_smul _), perp_smul, add_sub_cancel_right]
  refine ⟨hLL, ?_⟩
  rw [hsplit, sub_eq_add_neg]
  refine (lpNorm_add_le hP₁ (g := -(a • perpPart μ Y W)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [lpNorm_neg, lpNorm_const_smul, coe_nnnorm]
  have ha : ‖a‖ ≤ 4 * gj := by
    rw [show ‖a‖ = v ^ 2 * gj by
      dsimp [a]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_right
      (show v ^ 2 ≤ 4 by
        have hh := pow_le_pow_left₀ (by linarith only [hv.1]) hv.2 2
        norm_num at hh
        exact hh) hgj.le
  calc
    _ ≤ C * gj ^ 2 + (4 * gj) * C := add_le_add
      (lpNorm_le_of_sqNorm hP₁ (by positivity) h1)
      (mul_le_mul ha (lpNorm_le_of_sqNorm hP₂ hC.le h2) lpNorm_nonneg (by positivity))
    _ ≤ 5 * C * gj := by
      have hh := mul_le_mul_of_nonneg_left hgj1 (show 0 ≤ C * gj by positivity)
      nlinarith only [hh]

/-- At each retained scale the tuned energy is smooth by the coordinate data. -/
public theorem tunedEnergySmooth {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M) :
    ContDiff ℝ 8 (flowEnergy D.b D.Q M (T.lam M) g j) := by
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  exact (hr j hj _ rfl).1.2.2.1

private theorem source_split {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (Y L P : TorusField N → ℂ) (hY : MemLp Y 2 μ) (hL : MemLp L 2 μ)
    (a B : ℝ) (hB : 0 < B)
    (hS : MemLp (perpPart μ Y ((a : ℂ) • L + (B : ℂ) • P)) 2 μ) :
    MemLp (perpPart μ Y P) 2 μ ∧
      lpNorm (perpPart μ Y ((a : ℂ) • L + (B : ℂ) • P)) 2 μ ≤
        |a| * lpNorm (perpPart μ Y L) 2 μ + B * lpNorm (perpPart μ Y P) 2 μ := by
  have hBP : MemLp ((B : ℂ) • P) 2 μ := by
    simpa only [add_sub_cancel_left] using (memLp_of_perp hY hS).sub (hL.const_smul (a : ℂ))
  have hP : MemLp P 2 μ := by
    simpa only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hB.ne'), one_smul] using
      hBP.const_smul (B : ℂ)⁻¹
  refine ⟨perp_memLp hY hP, ?_⟩
  rw [perp_add hY (hL.const_smul _) hBP, perp_smul, perp_smul]
  refine (lpNorm_add_le ((perp_memLp hY hL).const_smul (a : ℂ)) (by norm_num)).trans_eq ?_
  simp only [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]

private theorem pred_size {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {P : TorusField N → ℂ} (hP : MemLp P 2 μ) {A S : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (h : sqNorm μ P ≤ ENNReal.ofReal (A ^ 2 * S)) :
    lpNorm P 2 μ ≤ A * Real.sqrt S := by
  apply lpNorm_le_of_sqNorm hP (by positivity)
  rwa [mul_pow, Real.sq_sqrt hS]

/-- Extract (S4) at the tuned masses and combine it with the short-wave prediction. -/
public theorem force_bound (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) M, 1 ≤ M → ∀ j (hj : j ≤ M),
      ∀ p : TorusSite (D.side M), p ≠ 0 →
      let i := momentumLevel D.b (momNorm p)
      i ≤ j →
      let μ := T.law M j
      let S := (sqNorm (T.gibbs M) (wave p)).toReal
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let P := perpPart μ (wave (foldMomentum p)) (Ch.spinsTo j hj (wave p))
      let F := Ch.source p j hj
      0 < T.coup M j → T.coup M j ≤ 1 → MemLp F 2 μ →
      ∀ Cp : ℝ, 0 ≤ Cp → 0 ≤ T.coup M i →
      sqNorm μ P ≤ ENNReal.ofReal ((Cp * T.coup M i * (D.b : ℝ) ^
        (-((1 + D.kap / 2) * ((j : ℝ) - i)))) ^ 2 * S) →
      lpNorm F 2 μ ≤
        C * (T.coup M j * (D.b : ℝ) ^ (-((j : ℝ) - i)) +
          Cp * T.coup M i * (D.b : ℝ) ^ (-(D.kap * ((j : ℝ) - i) / 2))) := by
  obtain ⟨K₀, _, hr⟩ := h
  obtain ⟨r, hr⟩ := hr.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hr, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr bpos
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hθ₁ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hb hodd, hθ₁] with θ hθ hθle
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  let B₀ := 5 * C * (2 * Real.pi * b)
  let B₁ := Real.sqrt (17 * C)
  refine ⟨B₀ + B₁, by dsimp [B₀, B₁]; positivity, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM j hj p hp i hi μ S Ch P F hgj hgj1 hF Cp hCp hgi hP
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨rr, hcoords⟩ := T.isFlowCoords M hM
  have hexp := hg M s (T.lam M) (T.isTunedMass M hM) _ rr _ hcoords j hj
  let q : TorusSite (levelSide Q b M j) := foldMomentum p
  let Y := wave q
  let L := generator (flowEnergy b Q M (T.lam M) g j) Y
  let W := wickCube b j (levelSide Q b M j) (T.nu M j) (s.sched j) q
  have hw := hexp.2.2.2.1 q
  have hspin := hexp.2.2.2.2.1 p
  have hS : 0 < S := ENNReal.toReal_pos hspin.2.1.ne' (by
    change sqNorm (spinLaw b Q M (T.lam M) g) (wave p) ≠ ∞
    rw [sqNorm_eq hspin.1]
    exact ENNReal.ofReal_ne_top)
  have hH := tunedEnergySmooth T hM hj
  have hW : Continuous W := by unfold W wickCube Matrix.mulVec dotProduct; fun_prop
  have hY : MemLp Y 2 μ := hw.1
  have hgen : MemLp L 2 μ ∧ lpNorm (perpPart μ Y L) 2 μ ≤ 5 * C * T.coup M j :=
    projected_generator Y L W hY (generator_continuous (hH.of_le (by norm_num)) q) hW
      hC hgj hgj1 (hcoords j hj _ rfl).2.1 hw.2.2.1 hw.2.2.2.2
  let a := blockSymbol ((b : ℝ) ^ j) p
  let B : ℝ := (b : ℝ) ^ j / S
  have hB : 0 < B := div_pos (pow_pos hb₀ _) hS
  have hFdef : F = perpPart μ Y ((a : ℂ) • L + (B : ℂ) • (show TorusField (levelSide Q b M j) → ℂ from Ch.spinsTo j hj (wave p))) := rfl
  obtain ⟨hPred, hsplit⟩ := source_split Y L (Ch.spinsTo j hj (wave p)) hY hgen.1 a B hB (hFdef ▸ hF)
  have hW₀ := omega_at_index (show 2 ≤ b by omega) hp
  have hσ : θ / ((b : ℝ) ^ M) ^ 2 ≤ (((b : ℝ) ^ i) ^ 2)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right hθle (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb₁ (hi.trans hj)) 2))
  have hInv : S⁻¹ ≤ 17 * C * (((b : ℝ) ^ i) ^ 2)⁻¹ := by
    refine hspin.2.2.2.trans ?_
    change C * (omegaSymbol (torusMomentum p) + θ / ((b : ℝ) ^ M) ^ 2) ≤ _
    exact (mul_le_mul_of_nonneg_left (add_le_add hW₀ hσ) hC.le).trans_eq (by ring)
  have hSqrt : (Real.sqrt S)⁻¹ ≤ B₁ / (b : ℝ) ^ i := by
    apply le_of_sq_le_sq _ (by dsimp [B₁]; positivity)
    rw [inv_pow, Real.sq_sqrt hS.le, div_pow]
    dsimp [B₁]
    rw [Real.sq_sqrt (by positivity), div_eq_mul_inv]
    exact hInv
  have hBlock : |a| ≤ (2 * Real.pi * b) * (b : ℝ) ^ (-((j : ℝ) - i)) := by
    rw [← Nat.cast_sub hi, Real.rpow_neg hb₀.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact block_decay (by omega) hp hi
  have hPnorm := pred_size hPred (mul_nonneg (mul_nonneg hCp hgi) (Real.rpow_nonneg hb₀.le _)) hS.le hP
  have hRate : B * (Cp * T.coup M i * (b : ℝ) ^
        (-((1 + kap / 2) * ((j : ℝ) - i))) * Real.sqrt S) ≤
        B₁ * (Cp * T.coup M i * (b : ℝ) ^ (-(kap * ((j : ℝ) - i) / 2))) := by
    have hS0 : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hS).ne'
    have hSR : B * Real.sqrt S = (b : ℝ) ^ j * (Real.sqrt S)⁻¹ := by
      dsimp [B]
      calc
        _ = (b : ℝ) ^ j / (Real.sqrt S) ^ 2 * Real.sqrt S := by rw [Real.sq_sqrt hS.le]
        _ = _ := by field_simp [hS0]
    calc
      _ = ((b : ℝ) ^ j * (Real.sqrt S)⁻¹) *
          (Cp * T.coup M i * (b : ℝ) ^ (-((1 + kap / 2) * ((j : ℝ) - i)))) := by rw [← hSR]; ring
      _ ≤ ((b : ℝ) ^ j * (B₁ / (b : ℝ) ^ i)) *
          (Cp * T.coup M i * (b : ℝ) ^ (-((1 + kap / 2) * ((j : ℝ) - i)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt (by positivity)) (by positivity)
      _ = _ := by
        have hpow : (b : ℝ) ^ j / (b : ℝ) ^ i * (b : ℝ) ^
            (-((1 + kap / 2) * ((j : ℝ) - i))) =
            (b : ℝ) ^ (-(kap * ((j : ℝ) - i) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hb₀, ← Real.rpow_add hb₀]
          congr 1
          ring
        rw [← hpow]
        ring
  rw [hFdef]
  refine hsplit.trans ((add_le_add
    (mul_le_mul hBlock hgen.2 lpNorm_nonneg (by positivity))
    ((mul_le_mul_of_nonneg_left hPnorm hB.le).trans hRate)).trans ?_)
  dsimp only [B₀, B₁]
  nlinarith only [show 0 ≤ 5 * C * (2 * Real.pi * b) *
    (Cp * T.coup M i * (b : ℝ) ^ (-(kap * ((j : ℝ) - i) / 2))) by positivity,
    show 0 ≤ Real.sqrt (17 * C) * (T.coup M j * (b : ℝ) ^ (-((j : ℝ) - i))) by positivity]

end Phi44.Proofs.Short
