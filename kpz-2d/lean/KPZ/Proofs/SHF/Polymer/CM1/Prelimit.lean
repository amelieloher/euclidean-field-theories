module

public import KPZ.Proofs.SHF.Polymer.CM1.Bridge
public import KPZ.Statements.SHF.JunctionMulti
import KPZ.Proofs.SHF.JunctionMulti
import KPZ.Proofs.SHF.Polymer.PiecesMean
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.Fin.InsertNth

/-!
# (CM1) at limit points, step 2: the junction estimate for the gap integrals of the mollified flow

Source: `paper-shf/sections/07-polymer.tex:30-33` ((e.N.junction)): "By Corollary 3.5 with
`f = g = p_1`, for `ς ≤ min(2Δ₀/3, 2)`,
`sup_{0<v≤1} E[(N^0(ψ) - N^ς(ψ))²] ≤ C m² e^{CT} ‖ψ‖²_∞ / (1 + log(2/ς))`."

For the plane equation in the window `𝔉(1)` and two gaps `ς, ς' ≤ min(2Δ₀/3, 2)`, the gap integrals
`N^ς = gapIntegral (kernelFlow …) b ς t ψ` satisfy
`E[(N^ς - N^{ς'})²] ≤ 2 B(ς) + 2 B(ς')`, `B(ς) = K² ‖p_b‖⁴_{L²} ‖ψ‖²_∞ / (1 + log(2/ς))`,
`K = C m e^{C(t_{m+1} - t_0)}` (`lintegral_sq_gapIntegral_sub_le`), for any smoothing time `b > 0`
in place of `1`.

The proof: almost surely `N^ς` is Corollary 3.5's `𝒵^ς(p_b ⊗ ψ ⊗ p_b)` (`ae_gapIntegral_eq`, the
Fubini bridge of `Bridge.lean`; the chain of heat kernels is almost surely integrable against the
pieces since its mean is finite), and `(a - a')² ≤ 2(z - a)² + 2(z - a')²` with
`z = N^0 = 𝒵(p_b ⊗ ψ ⊗ p_b)`, which is measurable (`measurable_multiZero`).
-/

open MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerProof.CM1

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {m : ℕ}

theorem measurable_tk (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) : Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Icc s t)
    measurableSet_Icc).2.1

/-- The heat kernel is square integrable. -/
public theorem memLp_heatKernel {b : ℝ} (hb : 0 < b) : MemLp (heatKernel b) 2 := by
  have hc : Continuous (heatKernel b) := by unfold heatKernel; fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  refine ((integrable_heatKernel hb).const_mul (2 * Real.pi * b)⁻¹).mono'
    (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h0 := (Foundations.HeightHeat.kernel_pos hb x).le
  have hle : heatKernel b x ≤ (2 * Real.pi * b)⁻¹ := by
    unfold heatKernel
    have hpos : 0 < (2 * Real.pi * b)⁻¹ := by positivity
    have : Real.exp (-‖x‖ ^ 2 / (2 * b)) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
    calc _ ≤ (2 * Real.pi * b)⁻¹ * 1 := mul_le_mul_of_nonneg_left this hpos.le
      _ = _ := mul_one _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_two_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right hle h0

variable (d v ξ) in
/-- `N^0 = 𝒵_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` of (e.ZP), as in Corollary 3.5. -/
noncomputable def multiZero (t : Fin (m + 2) → ℝ) (b : ℝ) (ψ : (Fin (m + 2) → Plane) → ℝ)
    (ω : Ω) : ℝ :=
  ∫ x : Fin (m + 2) → Plane,
    (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
      (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
      (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

variable (d v ξ) in
/-- `N^ς = 𝒵^ς_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)`, as in Corollary 3.5. -/
noncomputable def multiGap (t : Fin (m + 2) → ℝ) (b ς : ℝ) (ψ : (Fin (m + 2) → Plane) → ℝ)
    (ω : Ω) : ℝ :=
  ∫ x : Fin (m + 2) → Plane,
    (∏ i : Fin (m + 1), if i.val = 0 then
        (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ)) (t i.castSucc) (t i.succ)
          (x i.castSucc) (x i.succ) ω).toReal
      else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
        (transitionKernel η d v ξ (Icc (t i.castSucc + ς) (t i.succ)) (t i.castSucc + ς) (t i.succ)
          x' (x i.succ) ω).toReal) *
      (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

theorem measurable_multiZero (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (b : ℝ) {ψ : (Fin (m + 2) → Plane) → ℝ}
    (hψ : Measurable ψ) : Measurable (multiZero η d v ξ t b ψ) := by
  have hΦ : Measurable fun x : Fin (m + 2) → Plane =>
      heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))) := by
    have hh : Measurable (heatKernel b) := by unfold heatKernel; fun_prop
    exact ((hh.comp (measurable_pi_apply 0)).mul hψ).mul (hh.comp (measurable_pi_apply _))
  have hF : Measurable (fun p : Ω × (Fin (m + 2) → Plane) =>
      (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (p.2 i.castSucc) (p.2 i.succ) p.1).toReal) *
        (heatKernel b (p.2 0) * ψ p.2 * heatKernel b (p.2 (Fin.last (m + 1))))) := by
    refine Measurable.mul (Finset.measurable_prod (f := fun (i : Fin (m + 1))
      (p : Ω × (Fin (m + 2) → Plane)) => (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (p.2 i.castSucc) (p.2 i.succ) p.1).toReal) _ fun i _ => ?_)
      (hΦ.comp measurable_snd)
    exact ((measurable_tk η hξ hd hv (hmono (Fin.castSucc_lt_succ (i := i)))).comp
      (f := fun p : Ω × (Fin (m + 2) → Plane) => ((p.2 i.castSucc, p.2 i.succ), p.1))
      ((((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd)).prodMk measurable_fst)).ennreal_toReal
  exact (hF.stronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun ω x => (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
        (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1)))))).measurable

/-- **The bridge, almost surely**: the gap integral of the mollified flow is Corollary 3.5's
`𝒵^ς(p_b ⊗ ψ ⊗ p_b)`. -/
theorem ae_gapIntegral_eq (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς)
    (hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, gapIntegral (kernelFlow η d v ξ) b ς t ψ ω = multiGap η d v ξ t b ς ψ ω := by
  set I := gapIntervals ς t hgap hς with hI
  have hdis := disjoint_gapIntervals ς t hgap hς hmono
  have hlf : ∀ᵐ ω ∂P, ∀ i, IsLocallyFiniteMeasure (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω) :=
    ae_all_iff.2 fun i => LimitPointsProof.ae_locallyFinite hd hv hξ.toIsWhiteNoise (I i).2
  have hchm := measurable_chainWeight m b b ς 0 0
  have hfin : ∀ᵐ ω ∂P, ∫⁻ z, chainWeight m b b ς 0 0 z
      ∂(piecesMeasure (kernelFlow η d v ξ) I ω) < ⊤ :=
    ae_lt_top' (aemeasurable_lintegral_piecesMeasure_kernelFlow η hξ hd hv hchm)
      (by rw [lintegral_piecesMeasure_kernelFlow η hξ hd hv hdis hchm,
            lintegral_chainWeight m _ (fun i => sub_pos.2 (I i).2) hb hb hς]
          exact ENNReal.ofReal_ne_top)
  filter_upwards [hlf, hfin] with ω hω hωf
  set k : Fin (m + 1) → Plane × Plane → ℝ≥0∞ := fun i z =>
    transitionKernel η d v ξ (Icc (I i).1.1 (I i).1.2) (I i).1.1 (I i).1.2 z.1 z.2 ω with hk_def
  have hk : ∀ i, Measurable (k i) := fun i =>
    (measurable_tk η hξ.toIsWhiteNoise hd hv (I i).2).comp
      (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)
  have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity (k i)) := fun i => by
    have := hω i
    exact (inferInstance : SigmaFinite (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω))
  have hpm : piecesMeasure (kernelFlow η d v ξ) I ω =
      Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i) := rfl
  rw [hpm] at hωf
  rw [gapIntegral_eq, gapPieces_eq ς t hgap hς, hpm, integral_gapIntegrand_eq hb hς hk ψ hωf.ne]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold multiIntegrand
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    simp [k, I, gapIntervals]
  · have hv0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [k, I, gapIntervals, hi, hv0]

/-- The bound of (e.N.junction) for one gap, with `K = C m e^{CT}` and `‖ψ‖_∞ ≤ M`:
`K² ‖p_b‖²_{L²} ‖p_b‖²_{L²} M² / (1 + log(2/ς))`. -/
@[expose] public noncomputable def junctionBound (C b : ℝ) (m : ℕ) (T ς M : ℝ) : ℝ :=
  (C * m * Real.exp (C * T)) ^ 2 / (1 + Real.log (2 / ς)) * (∫ x, heatKernel b x ^ 2) *
    (∫ x, heatKernel b x ^ 2) * M ^ 2

theorem two_mul_ofReal (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem sq_sub_le (a a' z : ℝ) : (a - a') ^ 2 ≤ 2 * (z - a) ^ 2 + 2 * (z - a') ^ 2 := by
  nlinarith [sq_nonneg (2 * z - a - a')]

/-- **The junction estimate for two gaps** (from Corollary 3.5): in the window `𝔉(1)`, for gaps
`ς, ς' ≤ min(2Δ₀/3, 2)`, `E[(N^ς - N^{ς'})²] ≤ 2 B(ς) + 2 B(ς')`. The measurability of `N^ς`
and `N^{ς'}` is assumed (it holds, e.g., along a convergent sequence, from the convergence in
law). -/
public theorem lintegral_sq_gapIntegral_sub_le : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ) (Δ₀ : ℝ), 0 < Δ₀ →
      (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς ς' : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 → 0 < ς' → ς' ≤ 2 * Δ₀ / 3 → ς' ≤ 2 →
    ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ,
      AEMeasurable (gapIntegral (kernelFlow η d v ξ) b ς t ψ) P →
      AEMeasurable (gapIntegral (kernelFlow η d v ξ) b ς' t ψ) P →
      ∫⁻ ω, ENNReal.ofReal ((gapIntegral (kernelFlow η d v ξ) b ς t ψ ω -
          gapIntegral (kernelFlow η d v ξ) b ς' t ψ ω) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς ‖ψ‖ +
          2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς' ‖ψ‖) := by
  obtain ⟨C, hC, hcor⟩ := multi_partPlane η 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro d v hW Ω _ P _ ξ hξ b hb m t Δ₀ hΔ hgapΔ ς ς' hς hς1 hς2 hς' hς'1 hς'2 ψ hA hB
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by linarith [hgapΔ i]
  have hgap : ∀ ς₀, ς₀ ≤ 2 * Δ₀ / 3 → ∀ i : Fin (m + 1), ς₀ < t i.succ - t i.castSucc :=
    fun ς₀ h i => by linarith [hgapΔ i]
  have hbound : 0 ≤ 2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς ‖ψ‖ +
      2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς' ‖ψ‖ := by
    have h1 : ∀ ς₀ : ℝ, 0 < ς₀ → ς₀ ≤ 2 → 0 ≤ junctionBound C b m (t (Fin.last (m + 1)) - t 0)
        ς₀ ‖ψ‖ := by
      intro ς₀ h0 h2
      have hl : 0 ≤ Real.log (2 / ς₀) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
      unfold junctionBound
      have := integral_nonneg (μ := (volume : Measure Plane)) fun x => sq_nonneg (heatKernel b x)
      positivity
    have := h1 ς hς hς2
    have := h1 ς' hς' hς'2
    positivity
  cases m with
  | zero =>
    have he : ∀ ω, gapIntegral (kernelFlow η d v ξ) b ς t ψ ω =
        gapIntegral (kernelFlow η d v ξ) b ς' t ψ ω := by
      intro ω
      have hfin : ∀ ς₀ : ℝ, gapPieces (kernelFlow η d v ξ) ς₀ t ω =
          Measure.pi fun _ : Fin 1 => kernelFlow η d v ξ (t 0) (t 1) ω := by
        intro ς₀
        unfold gapPieces
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]
        rfl
      unfold gapIntegral
      rw [hfin ς, hfin ς']
      simp
    simp only [he, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_zero, zero_le]
  | succ m =>
    have hψb : ∀ x, |ψ x| ≤ ‖ψ‖ := fun x => by
      rw [← Real.norm_eq_abs]
      exact ψ.norm_coe_le_norm x
    have hcorς : ∀ ς₀ : ℝ, 0 < ς₀ → ς₀ ≤ 2 * Δ₀ / 3 → ς₀ ≤ 2 →
        ∫⁻ ω, ENNReal.ofReal ((multiZero η d v ξ t b ψ ω - multiGap η d v ξ t b ς₀ ψ ω) ^ 2) ∂P ≤
          ENNReal.ofReal ((C * (((m + 2 : ℕ) : ℝ) - 1) *
            Real.exp (C * (t (Fin.last (m + 2)) - t 0))) ^ 2 / (1 + Real.log (2 / ς₀)) *
            (∫ x, heatKernel b x ^ 2) * (∫ x, heatKernel b x ^ 2) * ‖ψ‖ ^ 2) :=
      fun ς₀ h0 h1 h2 => hcor d v hW Ω P ξ hξ (m + 2) (by omega) t Δ₀ ς₀ hΔ hgapΔ h0 h1 h2
        (heatKernel b) (heatKernel b) ψ ‖ψ‖ (memLp_heatKernel hb) (memLp_heatKernel hb)
        ψ.continuous.measurable hψb
    have hcast : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcorς' : ∀ ς₀ : ℝ, 0 < ς₀ → ς₀ ≤ 2 * Δ₀ / 3 → ς₀ ≤ 2 →
        ∫⁻ ω, ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
          gapIntegral (kernelFlow η d v ξ) b ς₀ t ψ ω) ^ 2) ∂P ≤
          ENNReal.ofReal (junctionBound C b (m + 1) (t (Fin.last (m + 1 + 1)) - t 0) ς₀ ‖ψ‖) := by
      intro ς₀ h0 h1 h2
      have he := ae_gapIntegral_eq η hξ hW.d_pos hW.v_pos.le hmono hb h0 (hgap ς₀ h1) ψ
      rw [lintegral_congr_ae (he.mono fun ω hω => by rw [hω])]
      refine (hcorς ς₀ h0 h1 h2).trans_eq ?_
      rw [hcast]
      rfl
    have hZ := measurable_multiZero η hξ.toIsWhiteNoise hW.d_pos hW.v_pos.le hmono b
      ψ.continuous.measurable
    have hmA : AEMeasurable (fun ω => 2 * ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
        gapIntegral (kernelFlow η d v ξ) b ς t ψ ω) ^ 2)) P :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((hZ.aemeasurable.sub hA).pow_const 2)).const_mul 2
    calc ∫⁻ ω, ENNReal.ofReal ((gapIntegral (kernelFlow η d v ξ) b ς t ψ ω -
          gapIntegral (kernelFlow η d v ξ) b ς' t ψ ω) ^ 2) ∂P
        ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
            gapIntegral (kernelFlow η d v ξ) b ς t ψ ω) ^ 2) +
          2 * ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
            gapIntegral (kernelFlow η d v ξ) b ς' t ψ ω) ^ 2)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal (sq_sub_le _ _ _)
      _ = 2 * ∫⁻ ω, ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
            gapIntegral (kernelFlow η d v ξ) b ς t ψ ω) ^ 2) ∂P +
          2 * ∫⁻ ω, ENNReal.ofReal ((multiZero η d v ξ t b ψ ω -
            gapIntegral (kernelFlow η d v ξ) b ς' t ψ ω) ^ 2) ∂P := by
          rw [lintegral_add_left' hmA, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ 2 * ENNReal.ofReal (junctionBound C b (m + 1) (t (Fin.last (m + 1 + 1)) - t 0) ς ‖ψ‖) +
          2 * ENNReal.ofReal
            (junctionBound C b (m + 1) (t (Fin.last (m + 1 + 1)) - t 0) ς' ‖ψ‖) := by
          gcongr
          · exact hcorς' ς hς hς1 hς2
          · exact hcorς' ς' hς' hς'1 hς'2
      _ = _ := by
          have h1 : ∀ ς₀ : ℝ, 0 < ς₀ → ς₀ ≤ 2 → 0 ≤ junctionBound C b (m + 1)
              (t (Fin.last (m + 1 + 1)) - t 0) ς₀ ‖ψ‖ := by
            intro ς₀ h0 h2
            have hl : 0 ≤ Real.log (2 / ς₀) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
            unfold junctionBound
            have := integral_nonneg (μ := (volume : Measure Plane)) fun x =>
              sq_nonneg (heatKernel b x)
            positivity
          rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add
              (mul_nonneg (by norm_num) (h1 ς hς hς2)) (mul_nonneg (by norm_num) (h1 ς' hς' hς'2))]

end KPZ.SHF.PolymerProof.CM1
