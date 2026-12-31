module

public import SigmaModel.Proofs.Mob.MeanCloseness.SpinBounds
public import SigmaModel.Proofs.Mob.MeanCloseness.Chord
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! MobMeanCloseness, L5273 and L5282: mean lengths and adjacent microscopic directions. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open MobMeanProof

noncomputable section

private theorem triangle_bridge {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {e₀ e₁ u₀ u₁ : Ω → E}
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₀ : eLpNorm (e₀ - u₀) p μ ≤ ENNReal.ofReal c)
    (h₁ : eLpNorm (e₁ - u₁) p μ ≤ ENNReal.ofReal c)
    (hch : eLpNorm (u₀ - u₁) p μ ≤ ENNReal.ofReal d) :
    eLpNorm (e₀ - e₁) p μ ≤ ENNReal.ofReal (2 * c + d) := by
  rw [show e₀ - e₁ = ((e₀ - u₀) + (u₀ - u₁)) + -(e₁ - u₁) by abel]
  refine (eLpNorm_add_le (μ := μ) (f := (e₀ - u₀) + (u₀ - u₁))
    (g := -(e₁ - u₁)) hp).trans ?_
  rw [eLpNorm_neg]
  have hsum := eLpNorm_add_le (μ := μ) (f := e₀ - u₀) (g := u₀ - u₁) hp
  refine (add_le_add hsum le_rfl).trans ?_
  refine (add_le_add (add_le_add h₀ hch) h₁).trans ?_
  rw [← ENNReal.ofReal_add hc hd, ← ENNReal.ofReal_add (add_nonneg hc hd) hc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem combine_history {n L j : ℕ} (hn : 3 ≤ n) {K : StepRules} {β : ℝ}
    {b B : ℕ → ℝ} {p : ℝ≥0} (hp : 1 ≤ p) {C Cch : ℝ} (hC : 0 ≤ C) (hCch : 0 ≤ Cch)
    {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (ht : L ^ j ≤ t 0) (hw : L ^ j ≤ w 0)
    (hB₀ : B 0 = β) (hZ : 0 < mobAmplitude n β (B j))
    (hb : 0 < b j) {Ag : ℕ → ℝ}
    (hcompat : (rectChain t w).IsCompatible K.grid j)
    (hreg : ∀ i < j, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (haxes : SpinMeanAxes (n := n) K L 1 0 j β b B p C (rectChain t w))
    (hlength : ∀ Y, SpinLpLe ((rectChain t w).locHistoryLaw (n := n) K.grid b β j) p
      (fun q => ‖spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j))
        (rectChain t w) Y none (q 0)‖ - 1) (C * spinNoise (b j) ^ 2))
    (hchord : eLpNorm (fun q : (rectChain t w).LocHistory j n =>
      (q (Fin.last j) 0 : Amb n) - q (Fin.last j) (1, 0))
      (p : ℝ≥0∞) ((rectChain t w).locHistoryLaw K.grid b β j) ≤ ENNReal.ofReal Cch) :
    let Q := square (0 : Site (t 0) (w 0)) (L ^ j)
    let μ := torusLaw β (t 0) (w 0) n
    eLpNorm (fun q => mobMean (mobAmplitude n β (B j)) Q q - meanDir q Q)
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C * spinNoise (b j) ^ 2) ∧
    eLpNorm (fun q => meanDir q Q - mobRightDir 0 (L ^ j) q) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (4 * C * spinNoise (b j) + Cch) := by
  dsimp only
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β j
  let d := L ^ j
  let Q := square (0 : Site (t 0) (w 0)) d
  let Q' := square ((d : ZMod (t 0)), (0 : ZMod (w 0))) d
  let Z := mobAmplitude n β (B j)
  let e₀ (q : X.LocHistory j n) := meanDir (q 0) Q
  let e₁ (q : X.LocHistory j n) := meanDir (q 0) Q'
  let u₀ (q : X.LocHistory j n) : Amb n := q (Fin.last j) 0
  let u₁ (q : X.LocHistory j n) : Amb n := q (Fin.last j) (1, 0)
  have h₀ := mean_axis_bounds ht hw hB₀ hZ (0 : Lattice) haxes (hlength 0)
  have h₁ := mean_axis_bounds ht hw hB₀ hZ (unitStep 0) haxes (hlength (unitStep 0))
  have hcorner₀ : (X.per 0).proj (fun i => (L ^ j : ℕ) * (0 : Lattice) i) = 0 := by
    rw [show (fun i : Fin 2 => (L ^ j : ℕ) * (0 : Lattice) i : Lattice) = 0 by
      funext i; simp, map_zero]
  have hcorner₁ : (X.per 0).proj (fun i => (L ^ j : ℕ) * unitStep 0 i) =
      ((d : ZMod (t 0)), (0 : ZMod (w 0))) := by
    simp [X, Periods.square, unitStep, d]
  have hobs₁ : (X.per j).proj (unitStep 0) = (1, 0) := by
    simp [X, Periods.square, unitStep]
  dsimp only at h₀ h₁
  change eLpNorm (fun q : X.LocHistory j n =>
    mobMean Z (square ((X.per 0).proj (fun i => (L ^ j : ℕ) * (0 : Lattice) i)) d) (q 0) -
    meanDir (q 0) (square ((X.per 0).proj (fun i => (L ^ j : ℕ) * (0 : Lattice) i)) d))
    _ μ ≤ _ ∧ _ at h₀
  rw [hcorner₀] at h₀
  have ha₀ : eLpNorm (fun q : X.LocHistory j n => mobMean Z Q (q 0) - e₀ q)
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C * spinNoise (b j) ^ 2) := by
    exact h₀.1
  have he₀ : eLpNorm (e₀ - u₀) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (2 * (C * spinNoise (b j))) := by
    have h := h₀.2
    change eLpNorm (fun q : X.LocHistory j n => e₀ q - (q (Fin.last j) ((X.per j).proj 0) :
      Amb n)) _ μ ≤ _ at h
    rw [map_zero] at h
    exact h
  have he₁ : eLpNorm (e₁ - u₁) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (2 * (C * spinNoise (b j))) := by
    have h := h₁.2
    change eLpNorm (fun q : X.LocHistory j n =>
      meanDir (q 0) (square ((X.per 0).proj (fun i => (L ^ j : ℕ) * unitStep 0 i)) d) -
      (q (Fin.last j) ((X.per j).proj (unitStep 0)) : Amb n)) _ μ ≤ _ at h
    rw [hcorner₁, hobs₁] at h
    exact h
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hnoise := SpinPredictionBounds.noise_pos hb
  have hsum : eLpNorm (e₀ - e₁) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (4 * C * spinNoise (b j) + Cch) := by
    have hh := triangle_bridge hp' (show 0 ≤ 2 * (C * spinNoise (b j)) by positivity)
      hCch he₀ he₁ (show eLpNorm (u₀ - u₁) (p : ℝ≥0∞) μ ≤ _ from hchord)
    convert hh using 2
    ring
  let f (q : Config (Site (t 0) (w 0)) n) := mobMean Z Q q - meanDir q Q
  let g (q : Config (Site (t 0) (w 0)) n) := meanDir q Q - meanDir q Q'
  have hf : Measurable f := (measurable_mobMean _ _).sub (measurable_meanDir _)
  have hg : Measurable g := (measurable_meanDir _).sub (measurable_meanDir _)
  have hbase := locMarginal_zero_rect (t := t) (w := w) (by omega : 0 < n) K.grid b β
  change eLpNorm (fun q : X.LocHistory j n => f (q 0)) _ μ ≤ _ at ha₀
  have hmap₀ := Tools.history_level_eLpNorm (β := β) hn hcompat hreg 0
    (p : ℝ≥0∞) f hf.aestronglyMeasurable
  change eLpNorm (fun q : X.LocHistory j n => f (q 0)) (p : ℝ≥0∞) μ =
    eLpNorm f (p : ℝ≥0∞) (X.locMarginal K.grid b β 0) at hmap₀
  rw [hbase] at hmap₀
  have hmap₁ := Tools.history_level_eLpNorm (β := β) hn hcompat hreg 0
    (p : ℝ≥0∞) g hg.aestronglyMeasurable
  change eLpNorm (fun q : X.LocHistory j n => g (q 0)) (p : ℝ≥0∞) μ =
    eLpNorm g (p : ℝ≥0∞) (X.locMarginal K.grid b β 0) at hmap₁
  rw [hbase] at hmap₁
  change eLpNorm (fun q : X.LocHistory j n => g (q 0)) _ μ ≤ _ at hsum
  simp only [mobRightDir, zero_add]
  change eLpNorm f (p : ℝ≥0∞) (torusLaw β (t 0) (w 0) n) ≤ _ ∧
    eLpNorm g (p : ℝ≥0∞) (torusLaw β (t 0) (w 0) n) ≤ _
  rw [← hmap₀, ← hmap₁]
  exact ⟨ha₀, hsum⟩

private theorem compare_scales {b B M Cs Cc : ℝ} (hM : 0 < M) (hCs : 0 ≤ Cs)
    (hCc : 0 ≤ Cc) (hB : 2 * M + 2 ≤ B) (hclose : |b - B| ≤ M) :
    Cs * spinNoise b ^ 2 ≤ (8 * Cs + Cc) / B ∧
    4 * Cs * spinNoise b + Cc / Real.sqrt B ≤ (8 * Cs + Cc) / Real.sqrt B := by
  have hbB : B / 2 ≤ b := by have := abs_le.mp hclose; linarith
  have hBpos : 0 < B := by linarith
  have hbpos : 0 < b := by linarith
  have hroot : Real.sqrt B ≤ 2 * Real.sqrt b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hBpos.le, mul_pow, Real.sq_sqrt hbpos.le]
    linarith
  have hnoise : spinNoise b ≤ 2 / Real.sqrt B := by
    rw [spinNoise, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hbpos) (Real.sqrt_pos.mpr hBpos)).mpr
    simpa only [one_mul] using hroot
  constructor
  · rw [SpinPredictionBounds.noise_sq hbpos, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hbpos hBpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hbB hCs,
      mul_nonneg hCs hbpos.le, mul_nonneg hCc hbpos.le]
  · calc
      _ ≤ 4 * Cs * (2 / Real.sqrt B) + Cc / Real.sqrt B :=
        add_le_add (mul_le_mul_of_nonneg_left hnoise (show 0 ≤ 4 * Cs by positivity)) le_rfl
      _ = _ := by ring

/-- L5273 and L5282. The Spin input supplies the normalized length and the observed axis. -/
theorem MobMeanCloseness.proof_of (hSpin : SpinMeanCloseness.Stmt) : MobMeanCloseness.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ls, hLs, spin⟩ := hSpin n hn φ hφ F
  obtain ⟨Lc, hLc, chord⟩ := spatial_bounds n hn φ Ag F
  refine ⟨max Ls Lc, hLs.trans (le_max_left ..), ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P D M₀ hP hM
  have hL₂ : 2 ≤ L := by have := hLs.trans ((le_max_left Ls Lc).trans hL); omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p hp
  let q : ℕ := 2 * ⌈p⌉₊
  let q' : ℝ≥0 := q
  have hpq : p ≤ (q : ℝ) := by
    dsimp [q]
    push_cast
    linarith [Nat.le_ceil p, Nat.cast_nonneg (α := ℝ) ⌈p⌉₊]
  have hq : 2 ≤ q := by exact_mod_cast hp.trans hpq
  have hq' : (1 : ℝ≥0) ≤ q' := by
    change (1 : ℝ) ≤ (q' : ℝ)
    simp only [q', NNReal.coe_natCast]
    exact_mod_cast (show 1 ≤ q by omega)
  have hqcast : (q' : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp only [q', NNReal.coe_natCast]
  have he : Even q := even_two_mul _
  by_cases hfree : (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cfree
  swap
  · refine ⟨0, 1, le_rfl, zero_lt_one, fun _ _ => ⟨2, one_lt_two, ?_⟩⟩
    intro β b B Y s setup
    exact (hfree ⟨setup.form, setup.base, setup.tower⟩).elim
  obtain ⟨Cs, Ps, hCs, hPs, spin⟩ :=
    spin L ((le_max_left ..).trans hL) hdy K σ A P D H M₀ hA 1 q' le_rfl hq'
  obtain ⟨Cc, Pc, hCc, hPc, chord⟩ :=
    chord L ((le_max_right ..).trans hL) hdy K A σ κ Cfree hr hfree.1 hfree.2.1
      hfree.2.2 P D M₀ H hP hM hH q he hq
  refine ⟨8 * Cs + Cc, max Ps Pc, by positivity, hPs.trans_le (le_max_left ..), ?_⟩
  intro Pper hPper
  obtain ⟨Bs, hBs, spin⟩ := spin Pper ((le_max_left ..).trans hPper)
  obtain ⟨Bc, hBc, chord⟩ := chord Pper ((le_max_right ..).trans hPper)
  let Bmin := max Bs (max Bc (2 * M₀ + 2))
  refine ⟨Bmin, hBs.trans_le (le_max_left ..), ?_⟩
  intro β b B Y s setup j hBj R W _ _ margin
  have hsc : LocChordScales s L P D H M₀ β b B :=
    ⟨rfl, setup.beta_ge, setup.strength_zero, setup.strength⟩
  have hBs' := (le_max_left Bs _).trans hBj
  have hBc' := ((le_max_left Bc _).trans (le_max_right Bs _)).trans hBj
  have hB₂ := ((le_max_right Bc _).trans (le_max_right Bs _)).trans hBj
  have hjN := margin.1
  obtain ⟨t, w, ht, hw, result⟩ :=
    chord β b B Y hsc setup.prefix j R W hBc' margin
  let : NeZero t := ⟨ht.ne'⟩
  let : NeZero w := ⟨hw.ne'⟩
  dsimp only at result
  obtain ⟨hR, hW, had, hch⟩ := result
  subst R W
  let a := towerSide L t j
  let c := towerSide L w j
  let X := rectChain a c
  have hsetup := SpinMeanSetup.ofRegular setup
  have hBpos : 0 < B j := by linarith
  have habs := (setup.strength j hjN).2.2
  have hbpos : 0 < b j := by have := abs_le.mp habs; linarith
  have hβ : 0 < β := by linarith [setup.beta_ge]
  have hβ' : (2 * Real.pi)⁻¹ ≤ β :=
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans
      (by linarith [setup.beta_ge, setup.h_large])
  have hB₀ : B 0 = β := isRemaining_unique hn
    (by simpa using (setup.strength 0 (Nat.zero_le _)).2.1) (isRemaining_one hβ')
  have hZ : 0 < mobAmplitude n β (B j) := by unfold mobAmplitude spinAmplitude; positivity
  have hreg (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨by rw [setup.grid]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
      (setup.strength i (hi.le.trans hjN)).1)
  let M (k : ℕ) : Prop :=
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
    let X := rectChain (towerSide L t k) (towerSide L w k)
    X.IsAdmitted K.grid s A k →
    LocMargin L s.N k (towerSide L t k 0) (towerSide L w k 0) (B k) Pper →
    SpinMeanAxes (n := n) K L 1 0 j β b B q' Cs X ∧
    ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ j))),
      SpinLpLe (X.locHistoryLaw (n := n) K.grid b β k) q'
        (fun v => ‖spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B k))
          X Y line (v 0)‖ - 1) (Cs * spinNoise (b k) ^ 2)
  have hM₀ : M (0 + j) :=
    spin s.N β b B Y κ Cfree hsetup 0 j (by simpa only [Nat.zero_add] using hjN)
      (by simpa only [Nat.zero_add] using hBs')
  have hMj : M j := by rwa [Nat.zero_add] at hM₀
  obtain ⟨haxes, hlen⟩ := hMj t w had margin.2.2.2.2.2
  have htfit : L ^ j ≤ a 0 := by
    change L ^ j ≤ towerSide L t j 0
    have := margin.2.2.2.1
    omega
  have hwfit : L ^ j ≤ c 0 := margin.2.2.2.2.1
  have h := combine_history hn hq' hCs.le (by positivity : 0 ≤ Cc / Real.sqrt (B j))
    htfit hwfit hB₀ hZ hbpos had.compatible hreg haxes (fun y => hlen y none)
    (by rw [hqcast]; exact hch)
  have hscale := compare_scales hM hCs.le hCc hB₂ habs
  have h' := translate_bounds hn β (mobAmplitude n β (B j)) (q' : ℝ≥0∞)
    (t := a 0) (w := c 0) (d := L ^ j)
  intro z
  have hz := h' z _ _ ⟨h.1.trans (ENNReal.ofReal_le_ofReal hscale.1),
    h.2.trans (ENNReal.ofReal_le_ofReal hscale.2)⟩
  let : IsProbabilityMeasure (torusLaw β (a 0) (c 0) n) :=
    isProbabilityMeasure_torusLaw (by omega : 0 < n) β _ _
  have hpq' : ENNReal.ofReal p ≤ (q' : ℝ≥0∞) := by rw [hqcast]; exact ENNReal.ofReal_le_ofReal hpq
  exact ⟨(eLpNorm_le_eLpNorm_of_exponent_le hpq').trans hz.1,
    (eLpNorm_le_eLpNorm_of_exponent_le hpq').trans hz.2⟩

end

end SigmaModel
