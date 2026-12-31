module

public import Phi44.Proofs.P1.DynExist.GrowthDrift
public import Phi44.Proofs.P1.DynExist.GrowthPath
public import Phi44.Proofs.P1.DynExist.BMBound
public import Phi44.Proofs.P1.DynExist.NoiseInc
public import Phi44.Proofs.P1.DynExist.TimeIntegral

/-!
# A uniform bound on the supremum of the torus solutions

For a torus solution of the system `TorusSys`, `𝔼 sup_{s≤T} φ(s,x)²` is bounded by `Bgrowth`, independently of the torus,
of `x` in its box and of the index.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

/-- The majorant of `sup_{s≤T} φ(s,x)²`. -/
noncomputable def Mmaj (L : ℕ) (m g : ℝ) (φ : ℝ → Ω → TorusField L) (T : ℝ) (x : Site) (ω : Ω) : ℝ≥0∞ :=
  3 * (ENNReal.ofReal (ext L φ 0 ω x ^ 2) +
        ENNReal.ofReal ((∫ u in (0 : ℝ)..T, |langevinDrift m g (ext L φ u ω) x|) ^ 2)) +
      3 * chainSup (fun r => defect L m g φ r ω x) T ^ 2

/-- The bound on `∫ Mmaj`. -/
noncomputable def Bgrowth (C C6 Λ2 g T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (3 * C + 3 * T ^ 2 * (27 * ((256 + Λ2) * C + g ^ 2 * C6)) + 3 * (30 * T * (1 + 4 * c4.toReal)))

theorem TorusSys.aemeasurable_drift (h : TorusSys P ξ lam g φT C) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : Site) :
    AEMeasurable (fun ω => langevinDrift (lam M) g (ext (L M) (φT M) s ω) x) P := by
  have hX := h.aemeasurable_ext M hs
  unfold langevinDrift latticeLaplacian
  refine AEMeasurable.sub (AEMeasurable.sub ?_ ((hX x).const_mul _)) (((hX x).pow_const 3).const_mul _)
  exact Finset.aemeasurable_fun_sum _ fun k _ => AEMeasurable.sub (AEMeasurable.add (hX _) (hX _)) ((hX x).const_mul _)

theorem TorusSys.aemeasurable_defect (h : TorusSys P ξ lam g φT C) (hξ : IsWhiteNoise latticeNoiseIntensity ξ P)
    (M : ℕ) {s : ℝ} (hs : 0 ≤ s) {x : Site} (hx : x ∈ torusBox (L M)) :
    AEMeasurable (fun ω => defect (L M) (lam M) g (φT M) s ω x) P := by
  have h1 := (hξ.hasLaw _ (memLp_timeSiteIndicator s x)).aemeasurable
  exact (h1.const_mul (√2)).congr
    ((defect_ae (h.sol M) hs (mem_torusBox.mp hx)).mono fun ω hω => hω.symm)

theorem TorusSys.lintegral_defect_inc (h : TorusSys P ξ lam g φT C) (hξ : IsWhiteNoise latticeNoiseIntensity ξ P)
    (M : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : Site} (hx : x ∈ torusBox (L M)) :
    ∫⁻ ω, ENNReal.ofReal ((defect (L M) (lam M) g (φT M) t ω x - defect (L M) (lam M) g (φT M) s ω x) ^ 4) ∂P ≤
      ENNReal.ofReal (4 * c4.toReal * (t - s) ^ 2) := by
  have h0 : 0 ≤ t := hs.trans hst
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal ((defect (L M) (lam M) g (φT M) t ω x -
      defect (L M) (lam M) g (φT M) s ω x) ^ 4) =
      ENNReal.ofReal 4 * ENNReal.ofReal ((ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) ^ 4) := by
    filter_upwards [defect_ae (h.sol M) h0 (mem_torusBox.mp hx), defect_ae (h.sol M) hs (mem_torusBox.mp hx)]
      with ω h1 h2
    rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have : (√2 * ξ (timeSiteIndicator t x) ω - √2 * ξ (timeSiteIndicator s x) ω) ^ 4 =
        (√2) ^ 4 * (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) ^ 4 := by ring
    rw [this]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_increment_pow_four hξ hs hst x]
  have hc4 : c4 = ENNReal.ofReal c4.toReal := (ENNReal.ofReal_toReal c4_lt_top.ne).symm
  rw [hc4, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

theorem TorusSys.lintegral_Mmaj_le [IsProbabilityMeasure P] (h : TorusSys P ξ lam g φT C) (hξ : IsWhiteNoise latticeNoiseIntensity ξ P)
    {C6 Λ2 : ℝ} (hC6 : 0 ≤ C6)
    (h6 : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (L M) (lam M) g ≤
      ENNReal.ofReal C6) (hΛ : ∀ M, lam M ^ 2 ≤ Λ2) (M : ℕ) {x : Site} (hx : x ∈ torusBox (L M)) {T : ℝ}
    (hT : 0 < T) :
    ∫⁻ ω, Mmaj (L M) (lam M) g (φT M) T x ω ∂P ≤ Bgrowth C C6 Λ2 g T := by
  have hcont : ∀ᵐ ω ∂P, ∀ z : TorusSite (L M), ContinuousOn (fun t => φT M t ω z) (Set.Ici 0) :=
    (h.sol M).continuous.mono fun ω hω z => hω z
  have hq : ∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun ω => |langevinDrift (lam M) g (ext (L M) (φT M) s ω) x|) P :=
    fun s hs => continuous_abs.measurable.comp_aemeasurable (h.aemeasurable_drift M hs.1 x)
  have hI : AEMeasurable (fun ω => ENNReal.ofReal ((∫ u in (0 : ℝ)..T,
      |langevinDrift (lam M) g (ext (L M) (φT M) u ω) x|) ^ 2)) P := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_intervalIntegral hT.le ?_ hq).pow_const 2)
    filter_upwards [hcont] with ω hω
    exact (continuous_drift_ext (lam M) g (φT M) hω x).abs.continuousOn
  have hA : AEMeasurable (fun ω => ENNReal.ofReal (ext (L M) (φT M) 0 ω x ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((h.aemeasurable_ext M le_rfl x).pow_const 2)
  have hf : AEMeasurable (fun ω => 3 * (ENNReal.ofReal (ext (L M) (φT M) 0 ω x ^ 2) +
      ENNReal.ofReal ((∫ u in (0 : ℝ)..T, |langevinDrift (lam M) g (ext (L M) (φT M) u ω) x|) ^ 2))) P :=
    (hA.add hI).const_mul _
  -- the three pieces
  have e1 : ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) 0 ω x ^ 2) ∂P ≤ ENNReal.ofReal C :=
    h.moment_ext M le_rfl x
  have e2 : ∫⁻ ω, ENNReal.ofReal ((∫ u in (0 : ℝ)..T, |langevinDrift (lam M) g (ext (L M) (φT M) u ω) x|) ^ 2) ∂P ≤
      ENNReal.ofReal (T ^ 2) * ENNReal.ofReal (27 * ((256 + Λ2) * C + g ^ 2 * C6)) := by
    refine lintegral_sq_intervalIntegral_le hT.le ?_ hq ?_
    · filter_upwards [hcont] with ω hω
      exact (continuous_drift_ext (lam M) g (φT M) hω x).abs.continuousOn
    · intro s hs
      simp_rw [sq_abs]
      refine (h.lintegral_drift_sq_le hC6 h6 M hs.1 x).trans (ENNReal.ofReal_le_ofReal ?_)
      have := hΛ M
      have hC := h.C_nonneg
      nlinarith [mul_nonneg hC (sub_nonneg.mpr this)]
  have e3 : ∫⁻ ω, chainSup (fun r => defect (L M) (lam M) g (φT M) r ω x) T ^ 2 ∂P ≤
      ENNReal.ofReal (30 * T * (1 + 4 * c4.toReal)) :=
    lintegral_chainSup_sq_le hT (fun s hs => h.aemeasurable_defect hξ M hs.1 hx)
      (by positivity) fun s hs t ht hst => h.lintegral_defect_inc hξ M hs.1 hst hx
  unfold Mmaj Bgrowth
  rw [lintegral_add_left' hf, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left' hA]
  have hC := h.C_nonneg
  have hD : 0 ≤ 27 * ((256 + Λ2) * C + g ^ 2 * C6) := by
    have : 0 ≤ Λ2 := (sq_nonneg _).trans (hΛ 0)
    positivity
  have hcc : 0 ≤ 30 * T * (1 + 4 * c4.toReal) := by positivity
  calc 3 * (∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) 0 ω x ^ 2) ∂P +
        ∫⁻ ω, ENNReal.ofReal ((∫ u in (0 : ℝ)..T, |langevinDrift (lam M) g (ext (L M) (φT M) u ω) x|) ^ 2) ∂P) +
        3 * ∫⁻ ω, chainSup (fun r => defect (L M) (lam M) g (φT M) r ω x) T ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal C + ENNReal.ofReal (T ^ 2) * ENNReal.ofReal (27 * ((256 + Λ2) * C + g ^ 2 * C6))) +
        3 * ENNReal.ofReal (30 * T * (1 + 4 * c4.toReal)) := by gcongr
    _ = _ := by
        have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
        have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 3) (by norm_num), ENNReal.ofReal_mul (p := 3 * T ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := 3) (by norm_num), ENNReal.ofReal_mul (p := 3) (by norm_num), h3]
        ring

end Phi44.Proofs.DynExist
