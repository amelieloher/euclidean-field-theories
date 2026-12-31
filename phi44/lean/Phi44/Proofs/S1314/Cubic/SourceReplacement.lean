module

public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S12.SourceResolvent
import Phi44.Proofs.S1314.Mobility.TunedExtract
import Phi44.Proofs.S1314.Mobility.Eventually
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Replacing the source by the projected Wick cube

The zero-momentum source uses the reverse chain, while (S5) bounds the
prediction defined by the flow. Their one-step formulas agree.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology

namespace Phi44.Proofs

private theorem integral_map_castField {N N' : ℕ} (h : N = N')
    (μ : Measure (TorusField N)) (f : TorusField N' → ℂ) :
    (∫ x, f x ∂μ.map (castField h)) = ∫ x, f (castField h x) ∂μ := by
  subst N'
  exact MeasurableEmbedding.id.integral_map _

private theorem transportFun_apply_cast {N N' : ℕ} (h : N = N')
    (f : TorusField N → ℂ) (x : TorusField N') :
    transportFun h f x = f (castField h.symm x) := by
  subst N'
  rfl

private theorem transportEnergy_eq_castField {N N' : ℕ} (h : N = N')
    (H : TorusField N → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst N'
  rfl

private theorem condExpUp_spins_succ (C : ObservationChain)
    (j e : ℕ) (he : 0 + (j + 1) = e) (h : e ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.extSide (e + 1))) :
    C.condExpUp 0 (j + 2) (by omega) F
        (castField (congrArg (fun k => C.extSide (k + 1)) he.symm) x) =
      ∫ y, C.condExpUp 0 (j + 1) (by omega) F
        (castField (congrArg C.extSide he.symm) y) ∂C.stepLaw e h x := by
  subst e
  rfl

private theorem spinsTo_succ (C : ObservationChain) (j : ℕ) (h : j + 1 ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.side (j + 1))) :
    C.spinsTo (j + 1) h F x =
      ∫ y, C.spinsTo j (by omega) F y ∂C.stepLaw (j + 1) h x := by
  unfold ObservationChain.spinsTo
  exact condExpUp_spins_succ C j (j + 1) (Nat.zero_add _) h F x

/-- The recursive prediction and the reverse-chain conditional expectation agree at each level. -/
public theorem cubic_predict_eq_spinsTo (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (F : TorusField (levelSide Q b M 0) → ℂ)
    (j : ℕ) (hj : j ≤ M) :
    predict b Q M mass g F j = (depthChain b Q M mass g).spinsTo j hj F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [predict, dite_eq_left hj]
    let C := depthChain b Q M mass g
    have hc : j + 1 ≤ C.M := hj
    refine Eq.trans ?_ (spinsTo_succ C j hc F x).symm
    unfold condExpStep
    change _ = ∫ y, C.spinsTo j (by omega) F y ∂
      (conditionalLaw C.b (C.stepEnergy j (Nat.lt_of_succ_le hc)) x).map
        (castField (C.side_step j (Nat.lt_of_succ_le hc)).symm)
    rw [integral_map_castField]
    have henergy : C.stepEnergy j (Nat.lt_of_succ_le hc) = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq b Q M mass g j hj]
      exact (transportEnergy_eq_castField (levelSide_succ Q b M j hj)
        (flowEnergy b Q M mass g j)).symm
    rw [henergy]
    simp_rw [transportFun_apply_cast, ih (by omega : j ≤ M)]
    rfl

private theorem blockSymbol_zero {N : ℕ} [NeZero N] (ℓ : ℝ) :
    blockSymbol ℓ (0 : TorusSite N) = 1 := by
  simp [blockSymbol, torusMomentum, omegaSymbol]

private theorem cubic_memLp_of_sqNorm {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {F : TorusField N → ℂ}
    (hF : AEStronglyMeasurable F μ) (hfinite : sqNorm μ F < ∞) :
    MemLp F 2 μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfinite.ne

private theorem cubic_lpNorm_eq {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {F : TorusField N → ℂ}
    (hF : AEStronglyMeasurable F μ) :
    lpNorm F 2 μ = Real.sqrt (sqNorm μ F).toReal := by
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF,
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num [sqNorm, ENNReal.rpow_ofNat]

private theorem cubic_lpNorm_le {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {F : TorusField N → ℂ} {a : ℝ}
    (hF : AEStronglyMeasurable F μ) (ha : 0 ≤ a)
    (h : sqNorm μ F ≤ ENNReal.ofReal (a ^ 2)) : lpNorm F 2 μ ≤ a := by
  rw [cubic_lpNorm_eq hF, ← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt (by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg a)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h)

private theorem cubic_pair_integrable {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {Y F : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x => conj (Y x) * F x) μ := by
  have hc : MemLp (fun x => conj (Y x)) 2 μ :=
    hY.of_le ((Complex.continuous_conj).comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ fun x => (Complex.norm_conj (Y x)).le)
  exact hc.integrable_mul hF

private theorem cubic_perp_add {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F G : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    perpPart μ Y (F + G) = perpPart μ Y F + perpPart μ Y G := by
  have hi : l2Inner μ Y (F + G) = l2Inner μ Y F + l2Inner μ Y G := by
    simpa only [l2Inner, Pi.add_apply, mul_add] using
      (integral_add (cubic_pair_integrable hY hF) (cubic_pair_integrable hY hG))
  funext x
  simp only [perpPart, Pi.add_apply, hi]
  ring

private theorem cubic_perp_smul {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (Y F : TorusField N → ℂ) (a : ℂ) :
    perpPart μ Y (a • F) = a • perpPart μ Y F := by
  have hi : l2Inner μ Y (a • F) = a * l2Inner μ Y F := by
    unfold l2Inner
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, integral_const_mul]
  funext x
  simp only [perpPart, Pi.smul_apply, smul_eq_mul, hi]
  ring

private theorem cubic_perp_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    MemLp (perpPart μ Y F) 2 μ :=
  hF.sub (hY.const_mul _)

private theorem cubic_memLp_of_perp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : MemLp (perpPart μ Y F) 2 μ) :
    MemLp F 2 μ := by
  have he : F = perpPart μ Y F + (l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)) • Y := by
    funext x
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel]
  rw [he]
  exact hF.add (hY.const_smul _)

private theorem cubic_wickCube_continuous (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) (k : TorusSite N) : Continuous (wickCube b m N ν t k) := by
  unfold wickCube Matrix.mulVec dotProduct
  fun_prop

/-- The (S4) force error and (S5) prediction bound give the two terms in the
zero-momentum source error, as in line 4789. -/
public theorem cubic_source_replacement (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (j : ℕ) (hj : j ≤ M) (ν t gj A P : ℝ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    let Ch := depthChain b Q M mass g
    let μ := levelLaw b Q M mass g j
    let k : TorusSite (levelSide Q b M 0) := 0
    let Y := wave (foldMomentum k : TorusSite (levelSide Q b M j))
    let LY := generator (flowEnergy b Q M mass g j) Y
    let W := wickCube b j (levelSide Q b M j) ν t (foldMomentum k)
    let X := predict b Q M mass g (wave k) j
    let z : TorusField (levelSide Q b M j) → ℂ := Ch.source k j hj
    let a : ℂ := ↑(ν ^ 2 * gj : ℝ)
    let B : ℝ := (b : ℝ) ^ j / (sqNorm (spinLaw b Q M mass g) (wave k)).toReal
    MemLp Y 2 μ → MemLp z 2 μ → MemLp X 2 μ →
    sqNorm μ (perpPart μ Y W) < ∞ →
    sqNorm μ (perpPart μ Y (LY + a • W)) ≤ ENNReal.ofReal (A ^ 2) →
    sqNorm μ (perpPart μ Y X) ≤ ENNReal.ofReal (P ^ 2) →
    MemLp (z + a • perpPart μ Y W) 2 μ ∧
      lpNorm (z + a • perpPart μ Y W) 2 μ ≤ A + B * P := by
  dsimp only
  intro hY hz hX hW hForce hPred
  let Ch := depthChain b Q M mass g
  let μ := levelLaw b Q M mass g j
  let k : TorusSite (levelSide Q b M 0) := 0
  let Y := wave (foldMomentum k : TorusSite (levelSide Q b M j))
  let LY := generator (flowEnergy b Q M mass g j) Y
  let W := wickCube b j (levelSide Q b M j) ν t (foldMomentum k)
  let X := predict b Q M mass g (wave k) j
  let z : TorusField (levelSide Q b M j) → ℂ := Ch.source k j hj
  let a : ℂ := ↑(ν ^ 2 * gj : ℝ)
  let B : ℝ := (b : ℝ) ^ j / (sqNorm (spinLaw b Q M mass g) (wave k)).toReal
  change MemLp Y 2 μ at hY
  change MemLp z 2 μ at hz
  change MemLp X 2 μ at hX
  change sqNorm μ (perpPart μ Y W) < ∞ at hW
  change sqNorm μ (perpPart μ Y (LY + a • W)) ≤ ENNReal.ofReal (A ^ 2) at hForce
  change sqNorm μ (perpPart μ Y X) ≤ ENNReal.ofReal (P ^ 2) at hPred
  change MemLp (z + a • perpPart μ Y W) 2 μ ∧
    lpNorm (z + a • perpPart μ Y W) 2 μ ≤ A + B * P
  have hBW : 0 ≤ B := by dsimp [B]; positivity
  have hz_eq : z = perpPart μ Y (LY + (B : ℂ) • X) := by
    change Ch.source k j hj = _
    unfold ObservationChain.source
    have hc : Ch.spinsTo j hj (wave k) = X := (cubic_predict_eq_spinsTo b Q M mass g _ j hj).symm
    change perpPart μ Y (fun φ => (blockSymbol ((b : ℝ) ^ j) k : ℂ) * LY φ +
      (B : ℂ) * Ch.spinsTo j hj (wave k) φ) = _
    rw [hc]
    have hk : blockSymbol ((b : ℝ) ^ j) k = 1 := blockSymbol_zero _
    simp only [hk, Complex.ofReal_one, one_mul]
    rfl
  have hpW : MemLp (perpPart μ Y W) 2 μ := by
    apply cubic_memLp_of_sqNorm _ hW
    unfold perpPart
    exact ((cubic_wickCube_continuous b j _ ν t _).aestronglyMeasurable.sub
      (hY.const_mul _).aestronglyMeasurable)
  have hLW : MemLp W 2 μ := cubic_memLp_of_perp hY hpW
  have hLYB : MemLp (LY + (B : ℂ) • X) 2 μ :=
    cubic_memLp_of_perp hY (hz_eq ▸ hz)
  have hLY : MemLp LY 2 μ := by simpa only [add_sub_cancel_right] using hLYB.sub (hX.const_smul (B : ℂ))
  have he : z + a • perpPart μ Y W =
      perpPart μ Y (LY + a • W) + (B : ℂ) • perpPart μ Y X := by
    rw [hz_eq, cubic_perp_add hY hLY (hX.const_smul _), cubic_perp_add hY hLY (hLW.const_smul _),
      cubic_perp_smul, cubic_perp_smul, add_right_comm]
  refine ⟨hz.add (hpW.const_smul _), ?_⟩
  have hforceLp := cubic_perp_memLp hY (hLY.add (hLW.const_smul a))
  have hpredLp := cubic_perp_memLp hY hX
  rw [he]
  refine (lpNorm_add_le hforceLp (by norm_num)).trans ?_
  rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBW]
  exact add_le_add (cubic_lpNorm_le hforceLp.aestronglyMeasurable hA hForce)
    (mul_le_mul_of_nonneg_left (cubic_lpNorm_le hpredLp.aestronglyMeasurable hP hPred) hBW)

private theorem cubic_schedAt_zero_tendsto {b : ℕ} (hb : 3 ≤ b) (θ : ℝ) :
    Tendsto (fun M => schedAt b M θ 0) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have he (M : ℕ) : schedAt b M θ 0 = θ * (((b : ℝ) ^ 2)⁻¹) ^ M := by
    rw [schedAt, Int.natCast_zero, zero_sub, mul_neg, zpow_neg, zpow_mul, zpow_natCast, inv_pow]
    rfl
  simp_rw [he]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ ((b : ℝ) ^ 2)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb' (by norm_num)))
  simpa only [mul_zero] using h.const_mul θ

private theorem cubic_exports_on_tuned (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (j M : ℕ), 1 ≤ M → j ≤ M →
      let μ := T.law M j
      let k : TorusSite (D.side M) := 0
      let Y := wave (foldMomentum k : TorusSite (D.levSide M j))
      let LY : TorusField (D.levSide M j) → ℂ := generator (flowEnergy D.b D.Q M (T.lam M) g j) Y
      let W := wickCube D.b j (D.levSide M j) (T.nu M j) (schedAt D.b M D.θ j) (foldMomentum k)
      let X := predict D.b D.Q M (T.lam M) g (wave k) j
      MemLp Y 2 μ ∧ MemLp X 2 μ ∧ sqNorm μ (perpPart μ Y W) < ∞ ∧
        sqNorm μ (perpPart μ Y (LY + (↑(T.nu M j ^ 2 * T.coup M j : ℝ) : ℂ) • W)) ≤
          ENNReal.ofReal ((C * T.coup M j ^ 2) ^ 2) ∧
        sqNorm μ (perpPart μ Y X) ≤ ENNReal.ofReal ((C * D.ell j * T.coup M j) ^ 2) ∧
        ((sqNorm (spinLaw D.b D.Q M (T.lam M) g) (wave k)).toReal)⁻¹ ≤
          C * schedAt D.b M D.θ 0 := by
  obtain ⟨K₀, _, hr⟩ := h
  obtain ⟨r, hr⟩ := hr.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hr, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T j M hM hj
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨r', hcoords⟩ := T.isFlowCoords M hM
  have hexp := hg M s (T.lam M) (T.isTunedMass M hM) _ r' _ hcoords j hj
  let k : TorusSite (levelSide Q b M 0) := 0
  have hmom : momNorm k = 0 := by simp [k, momNorm]
  have homega : omegaSymbol (torusMomentum k) = 0 := by simp [k, omegaSymbol, torusMomentum]
  have hw := hexp.2.2.2.1 (foldMomentum k)
  have hspin := hexp.2.2.2.2.1 k
  have hx := hexp.2.2.2.2.2 k
  dsimp only
  refine ⟨hw.1, hx.1, hw.2.2.2.2.trans_lt ENNReal.ofReal_lt_top, hw.2.2.1, ?_, ?_⟩
  · exact hx.2.2.1 (by rw [hmom, mul_zero]; norm_num)
  · have hs0 : schedAt b M θ 0 = θ / ((b : ℝ) ^ M) ^ 2 := by
      simp only [schedAt, Int.natCast_zero, zero_sub, mul_neg, zpow_neg, zpow_mul,
        zpow_natCast, div_eq_mul_inv]
      exact congrArg (fun x : ℝ => θ * x⁻¹) (pow_right_comm (b : ℝ) 2 M)
    change ((sqNorm (spinLaw b Q M (T.lam M) g) (wave k)).toReal)⁻¹ ≤
      C * schedAt b M θ 0
    rw [hs0]
    simpa only [homega, zero_add, show s.θ' = θ from rfl, show s.n = M from rfl]
      using hspin.2.2.2

/-- Step 2 of Lemma 13.10. The extra prediction error is at most `g_j²` for
all sufficiently large depths at fixed bare coupling and level. -/
public theorem cubic_tuned_source_replacement (hE : FlowExports.Stmt) (hT : TunedMass.Stmt)
    (hS : SourceResolvent.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (j : ℕ), ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ hj : j ≤ M,
      let μ := T.law M j
      let k : TorusSite (D.side M) := 0
      let Y := wave (foldMomentum k : TorusSite (D.levSide M j))
      let W := wickCube D.b j (D.levSide M j) (T.nu M j) (schedAt D.b M D.θ j) (foldMomentum k)
      let z : TorusField (D.levSide M j) → ℂ := (depthChain D.b D.Q M (T.lam M) g).source k j hj
      0 < T.coup M j ∧
      MemLp (z + (↑(T.nu M j ^ 2 * T.coup M j : ℝ) : ℂ) • perpPart μ Y W) 2 μ ∧
      lpNorm (z + (↑(T.nu M j ^ 2 * T.coup M j : ℝ) : ℂ) • perpPart μ Y W) 2 μ ≤
        C * T.coup M j ^ 2 := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (cubic_exports_on_tuned hE) (MobilityAux.tunedEventually_and (MobilityAux.tunedMass_extract hT) hS))
  intro D ⟨⟨C, hC, hEx⟩, ⟨⟨c, hc, _, _, hcoups⟩, hb⟩, hs⟩
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hEx, hcoups, hs, self_mem_nhdsWithin] with g hEx hcoups hs hg
  intro T j
  have hg' : 0 < g := hg
  let a := c / (g⁻¹ + j)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim : Tendsto (fun M => C ^ 2 * (D.b : ℝ) ^ (2 * j) * schedAt D.b M D.θ 0)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (cubic_schedAt_zero_tendsto hb D.θ).const_mul
      (C ^ 2 * (D.b : ℝ) ^ (2 * j))
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ha))
  refine ⟨max 1 n, fun M hM hj => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left ..).trans hM
  have hnM : n ≤ M := (le_max_right ..).trans hM
  have hgj := (hcoups T M hM1 j hj).1
  have hp : 0 < T.coup M j := ha.trans_le hgj
  let k : TorusSite (D.side M) := 0
  obtain ⟨hY, hX, hW, hF, hP, hB⟩ := hEx T j M hM1 hj
  have hz := ((hs T M hM1 k j hj).2.2.2.1).2.1
  obtain ⟨hlp, herr⟩ := cubic_source_replacement D.b D.Q M (T.lam M) g j hj
    (T.nu M j) (schedAt D.b M D.θ j) (T.coup M j)
    (C * T.coup M j ^ 2) (C * D.ell j * T.coup M j)
    (by positivity) (by unfold TunedSetup.ell; positivity) hY hz hX hW hF hP
  refine ⟨hp, hlp, herr.trans ?_⟩
  dsimp only [TunedSetup.ell]
  have hBt := mul_le_mul_of_nonneg_left hB (show 0 ≤ (D.b : ℝ) ^ j by positivity)
  have hPt := mul_le_mul_of_nonneg_right hBt
    (show 0 ≤ C * (D.b : ℝ) ^ j * T.coup M j by positivity)
  rw [← div_eq_mul_inv] at hPt
  have small : C ^ 2 * (D.b : ℝ) ^ (2 * j) * schedAt D.b M D.θ 0 ≤ T.coup M j :=
    (hn M hnM).le.trans hgj
  have hmul := mul_le_mul_of_nonneg_right small hp.le
  rw [pow_mul, pow_right_comm] at hmul
  refine (add_le_add le_rfl hPt).trans ?_
  calc
    _ = C * T.coup M j ^ 2 +
        (C ^ 2 * ((D.b : ℝ) ^ j) ^ 2 * schedAt D.b M D.θ 0 * T.coup M j) := by ring
    _ ≤ (C + 1) * T.coup M j ^ 2 := by nlinarith only [hmul]

end Phi44.Proofs
