module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S12.CBound.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The source estimate below the wavelength, paper line 4433 -/

open Filter MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology

namespace Phi44.Proofs.CBound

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
private theorem predict_eq_spinsTo (b Q M : ℕ) [NeZero b] [NeZero Q]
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

private theorem wickCube_continuous (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) (k : TorusSite N) : Continuous (wickCube b m N ν t k) := by
  unfold wickCube Matrix.mulVec dotProduct
  fun_prop

variable {N : ℕ} [NeZero N]

private noncomputable def centeredMomentum (p : TorusSite N) (i : Fin 4) : ℝ :=
  2 * Real.pi * ((p i).valMinAbs : ℝ) / N

private theorem centeredMomentum_abs (p : TorusSite N) (i : Fin 4) :
    |centeredMomentum p i| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h : ((p i).valMinAbs.natAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp (p i).natAbs_valMinAbs_le)
  unfold centeredMomentum
  rw [abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    ← Int.cast_abs, ← Nat.cast_natAbs]
  apply (div_le_iff₀ hN).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

private theorem centeredMomentum_cos (p : TorusSite N) (i : Fin 4) :
    Real.cos (centeredMomentum p i) = Real.cos (torusMomentum p i) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold centeredMomentum torusMomentum
  rw [ZMod.valMinAbs_def_pos]
  split_ifs
  · push_cast
    ring_nf
  · push_cast
    have h : 2 * Real.pi * ((↑(p i).val : ℝ) - ↑N) / ↑N =
        2 * Real.pi * (↑(p i).val : ℝ) / ↑N + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    rw [h, Real.cos_add_int_mul_two_pi]

/-- Comparison of the lattice symbol with the squared momentum in ((-pi,pi]^4). -/
private theorem omega_bounds (p : TorusSite N) :
    (4 / Real.pi ^ 2) * momNorm p ^ 2 ≤ omegaSymbol (torusMomentum p) ∧
      omegaSymbol (torusMomentum p) ≤ momNorm p ^ 2 ∧
      omegaSymbol (torusMomentum p) ≤ 16 := by
  have hnorm : momNorm p ^ 2 = ∑ i, centeredMomentum p i ^ 2 := by
    unfold momNorm centeredMomentum
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hω : omegaSymbol (torusMomentum p) = omegaSymbol (centeredMomentum p) := by
    unfold omegaSymbol
    simp only [centeredMomentum_cos]
  have hωs : omegaSymbol (centeredMomentum p) = ∑ i, 4 * Real.sin (centeredMomentum p i / 2) ^ 2 := by
    unfold omegaSymbol
    apply Finset.sum_congr rfl
    intro i _
    rw [show centeredMomentum p i = 2 * (centeredMomentum p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring_nf
  rw [hω, hnorm]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hh := Real.cos_le_one_sub_mul_cos_sq (centeredMomentum_abs p i)
    calc
      _ = 2 * (2 / Real.pi ^ 2 * centeredMomentum p i ^ 2) := by ring
      _ ≤ _ := by linarith only [hh]
  · rw [hωs]
    exact Finset.sum_le_sum fun i _ => by linarith only [Real.sin_sq_le_sq (x := centeredMomentum p i / 2)]
  · unfold omegaSymbol
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ => by linarith only [Real.neg_one_le_cos (centeredMomentum p i)]
      _ = _ := by norm_num

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem blockSymbol_abs_le {N : ℕ} [NeZero N] (n : ℕ) (hn : 0 < n) (p : TorusSite N) :
    |blockSymbol n p| ≤ 1 := by
  have hw := omega_bounds p
  have hw₀ : 0 ≤ omegaSymbol (torusMomentum p) :=
    (by positivity : 0 ≤ (4 / Real.pi ^ 2) * momNorm p ^ 2).trans hw.1
  have hB : |1 - omegaSymbol (torusMomentum p) / 64| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hw₀, hw.2.2]
  unfold blockSymbol
  rw [abs_mul, Finset.abs_prod]
  refine (mul_le_mul hB ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)
  conv_rhs => rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin 4))) ]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro e _
  let x := torusMomentum p e / 2
  change |(if Real.sin x = 0 then 1 else Real.sin (↑n * torusMomentum p e / 2) / (↑n * Real.sin x))| ≤ 1
  split_ifs with hx
  · norm_num
  · rw [show (n : ℝ) * torusMomentum p e / 2 = n * x by dsimp [x]; ring,
      abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_le_one (mul_pos (Nat.cast_pos.mpr hn) (abs_pos.mpr hx))).mpr (abs_sin_nat_mul n x)

private theorem wavelength_momentum {N : ℕ} [NeZero N] (p : TorusSite N) {a d : ℝ}
    (_ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    (hw : omegaSymbol (torusMomentum p) ≤ (d ^ 2)⁻¹) : a * momNorm p ≤ 2 := by
  have hp := Real.pi_pos
  have hpos : 0 ≤ momNorm p := Real.sqrt_nonneg _
  have hsq := (omega_bounds p).1.trans hw
  have hsq' := (le_div_iff₀ (by positivity : 0 < d ^ 2)).mp
    (show (4 / Real.pi ^ 2) * momNorm p ^ 2 ≤ 1 / d ^ 2 by simpa only [one_div] using hsq)
  have he : (d * momNorm p) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    have hh := (div_le_iff₀ (by positivity : 0 < Real.pi ^ 2)).mp
      (show (4 * (d * momNorm p) ^ 2) / Real.pi ^ 2 ≤ 1 from by convert hsq' using 1; ring)
    nlinarith only [hh]
  have h := (pow_le_pow_iff_left₀ (mul_nonneg hd.le hpos) (by positivity : 0 ≤ Real.pi / 2)
    (by decide : 2 ≠ 0)).mp he
  exact (mul_le_mul_of_nonneg_right had hpos).trans (h.trans (by linarith only [Real.pi_lt_four]))

private theorem source_lp {b Q M : ℕ} [NeZero b] [NeZero Q]
    (mass g : ℝ) (j : ℕ) (hj : j ≤ M) (p : TorusSite (levelSide Q b M 0))
    (ν t gj C : ℝ) (hgj : 0 < gj) (hgj1 : gj ≤ 1) (hC : 0 < C) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hspin : ((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ * ((b : ℝ) ^ j) ^ 2 ≤ 2 * C) :
    let μ := levelLaw b Q M mass g j
    let k := (foldMomentum p : TorusSite (levelSide Q b M j))
    let Y := wave k
    let LY := generator (flowEnergy b Q M mass g j) Y
    let W := wickCube b j (levelSide Q b M j) ν t k
    let X := predict b Q M mass g (wave p) j
    let z : TorusField (levelSide Q b M j) → ℂ := (depthChain b Q M mass g).source p j hj
    MemLp Y 2 μ → MemLp z 2 μ → MemLp X 2 μ →
    sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2) →
    sqNorm μ (perpPart μ Y (LY + (↑(ν ^ 2 * gj : ℝ) : ℂ) • W)) ≤ ENNReal.ofReal ((C * gj ^ 2) ^ 2) →
    sqNorm μ (perpPart μ Y X) ≤ ENNReal.ofReal ((C * (b : ℝ) ^ j * gj) ^ 2) →
    lpNorm z 2 μ ≤ (5 * C + 2 * C ^ 2) * gj := by
  dsimp only
  intro hY hz hX hW hF hP
  let μ := levelLaw b Q M mass g j
  let Y := wave (foldMomentum p : TorusSite (levelSide Q b M j))
  let LY := generator (flowEnergy b Q M mass g j) Y
  let W := wickCube b j (levelSide Q b M j) ν t (foldMomentum p)
  let X := predict b Q M mass g (wave p) j
  let z : TorusField (levelSide Q b M j) → ℂ := (depthChain b Q M mass g).source p j hj
  let a : ℂ := ↑(ν ^ 2 * gj : ℝ)
  let B : ℝ := ((b : ℝ) ^ j) / (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
  let L : ℝ := blockSymbol ((b : ℝ) ^ j) p
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : |L| ≤ 1 := by
    dsimp [L]
    rw [← Nat.cast_pow]
    exact blockSymbol_abs_le (b ^ j) (pow_pos (NeZero.pos b) _) p
  have hz_eq : z = perpPart μ Y ((L : ℂ) • LY + (B : ℂ) • X) := by
    unfold z ObservationChain.source
    change perpPart μ Y (fun φ => (L : ℂ) * LY φ +
      (B : ℂ) * (depthChain b Q M mass g).spinsTo j hj (wave p) φ) = _
    have hpred := predict_eq_spinsTo b Q M mass g (wave p) j hj
    congr 1
    funext φ
    exact congrArg (fun w : TorusField (levelSide Q b M j) → ℂ =>
      (L : ℂ) * LY φ + (B : ℂ) * w φ) hpred.symm
  change MemLp Y 2 μ at hY
  change MemLp z 2 μ at hz
  change MemLp X 2 μ at hX
  have hpW : MemLp (perpPart μ Y W) 2 μ := by
    apply memLp_of_sqNorm _ (hW.trans_lt ENNReal.ofReal_lt_top)
    unfold perpPart
    exact (wickCube_continuous b j _ ν t _).aestronglyMeasurable.sub
      (hY.const_mul _).aestronglyMeasurable
  have hWL := memLp_of_perp hY hpW
  have hLX : MemLp ((L : ℂ) • LY + (B : ℂ) • X) 2 μ := memLp_of_perp hY (hz_eq ▸ hz)
  have hLL : MemLp ((L : ℂ) • LY) 2 μ := by
    simpa only [add_sub_cancel_right] using hLX.sub (hX.const_smul (B : ℂ))
  have hpred : MemLp (perpPart μ Y X) 2 μ := perp_memLp hY hX
  have hp := lpNorm_le_of_sqNorm hpred (by positivity) hP
  have hterm : B * (C * (b : ℝ) ^ j * gj) ≤ 2 * C ^ 2 * gj := by
    calc
      _ = (((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ * ((b : ℝ) ^ j) ^ 2) * (C * gj) := by
        dsimp [B]; rw [div_eq_mul_inv]; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hspin (show 0 ≤ C * gj by positivity) using 1; ring
  change lpNorm z 2 μ ≤ _
  by_cases h0 : L = 0
  · have hzero : z = (B : ℂ) • perpPart μ Y X := by
      rw [hz_eq, h0, Complex.ofReal_zero, zero_smul, zero_add, perp_smul]
    rw [hzero, lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    exact ((mul_le_mul_of_nonneg_left hp hB).trans hterm).trans (by nlinarith only [mul_pos hC hgj])
  have hc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have hLY : MemLp LY 2 μ := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hLL.const_smul (L : ℂ)⁻¹
  have hforce : MemLp (perpPart μ Y (LY + a • W)) 2 μ :=
    perp_memLp hY (hLY.add (hWL.const_smul a))
  have hsum : z = (L : ℂ) • (perpPart μ Y (LY + a • W) - a • perpPart μ Y W) +
      (B : ℂ) • perpPart μ Y X := by
    rw [hz_eq, perp_add hY hLL (hX.const_smul _), perp_smul, perp_smul,
      perp_add hY hLY (hWL.const_smul _), perp_smul, add_sub_cancel_right]
  change lpNorm z 2 μ ≤ _
  rw [hsum]
  refine (lpNorm_add_le ((hforce.sub (hpW.const_smul a)).const_smul (L : ℂ)) (by norm_num)).trans ?_
  simp only [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
  have hw := lpNorm_le_of_sqNorm hpW hC.le hW
  have hf := lpNorm_le_of_sqNorm hforce (by positivity) hF
  have hsub := lpNorm_add_le hforce (g := -(a • perpPart μ Y W)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [← sub_eq_add_neg, lpNorm_neg, lpNorm_const_smul, coe_nnnorm] at hsub
  have ha : ‖a‖ ≤ 4 * gj := by
    rw [show ‖a‖ = ν ^ 2 * gj by
      dsimp [a]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_right
      (by have := hν.1; have := hν.2; nlinarith only [hν.1, hν.2]) hgj.le
  calc
    _ ≤ (C * gj ^ 2 + 4 * gj * C) + 2 * C ^ 2 * gj := by
      apply add_le_add
      · refine (mul_le_of_le_one_left lpNorm_nonneg hL).trans (hsub.trans (add_le_add hf ?_))
        exact mul_le_mul ha hw lpNorm_nonneg (by positivity)
      · exact (mul_le_mul_of_nonneg_left hp hB).trans hterm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hgj1 (show 0 ≤ C * gj by positivity)
      nlinarith only [hh]

/-- The uniform source estimate extracted from (S4) and (S5) at line 4433. -/
public theorem source_bound (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) M, 1 ≤ M → ∀ m ≤ M, ∀ j ≤ m,
      ∀ p : TorusSite (D.side M), omegaSymbol (torusMomentum p) ≤ (D.ell m ^ 2)⁻¹ →
      ∀ hj : j ≤ M,
      let μ := T.law M j
      let z := (depthChain D.b D.Q M (T.lam M) g).source p j hj
      0 < T.coup M j → T.coup M j ≤ 1 → T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 →
      MemLp z 2 μ → lpNorm z 2 μ ≤ C * T.coup M j := by
  obtain ⟨K₀, _, hr⟩ := h
  obtain ⟨r, hr⟩ := hr.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hr, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hθ₁ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hb hodd, hθ₁] with θ hθ hθle
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨5 * C + 2 * C ^ 2, by positivity, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM m hm j hjm p hp hj
  dsimp only
  intro hgj hgj1 hν hz
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨rr, hcoords⟩ := T.isFlowCoords M hM
  have hexp := hg M s (T.lam M) (T.isTunedMass M hM) _ rr _ hcoords j hj
  have hw := hexp.2.2.2.1 (foldMomentum p)
  have hspin := hexp.2.2.2.2.1 p
  have hX := hexp.2.2.2.2.2 p
  have hle (i : ℕ) (hi : j ≤ i) : ((b : ℝ) ^ j) ^ 2 ≤ ((b : ℝ) ^ i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb₁ hi) 2
  have hs : θ / ((b : ℝ) ^ M) ^ 2 ≤ (((b : ℝ) ^ j) ^ 2)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right hθle (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (hle M hj))
  have hs' : omegaSymbol (torusMomentum p) ≤ (((b : ℝ) ^ j) ^ 2)⁻¹ :=
    hp.trans (inv_anti₀ (by positivity) (hle m hjm))
  have hbnd : ((sqNorm (spinLaw b Q M (T.lam M) g) (wave p)).toReal)⁻¹ *
      ((b : ℝ) ^ j) ^ 2 ≤ 2 * C := by
    refine (mul_le_mul_of_nonneg_right hspin.2.2.2 (by positivity)).trans ?_
    change C * (omegaSymbol (torusMomentum p) + θ / ((b : ℝ) ^ M) ^ 2) * ((b : ℝ) ^ j) ^ 2 ≤ _
    have ht := mul_le_mul_of_nonneg_right (add_le_add hs' hs)
      (show 0 ≤ ((b : ℝ) ^ j) ^ 2 by positivity)
    simp only [add_mul, inv_mul_cancel₀ (by positivity : (((b : ℝ) ^ j) ^ 2) ≠ 0), one_add_one_eq_two] at ht
    calc
      _ = C * ((omegaSymbol (torusMomentum p) + θ / ((b : ℝ) ^ M) ^ 2) * ((b : ℝ) ^ j) ^ 2) := mul_assoc _ _ _
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht hC.le]
  exact source_lp (T.lam M) g j hj p _ _ _ C hgj hgj1 hC hν hbnd hw.1 hz hX.1 hw.2.2.2.2
    hw.2.2.1 (hX.2.2.1 (wavelength_momentum p (by positivity) (by positivity)
      (pow_le_pow_right₀ hb₁ hjm) hp))

end Phi44.Proofs.CBound
