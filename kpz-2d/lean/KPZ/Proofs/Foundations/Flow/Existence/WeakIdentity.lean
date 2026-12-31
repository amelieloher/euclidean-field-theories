module

public import KPZ.Proofs.Foundations.Flow.Existence.Drift
public import KPZ.Proofs.Foundations.Flow.Existence.NoiseLimit
import KPZ.Proofs.Foundations.Flow.Existence.Integral
import KPZ.Proofs.Foundations.Flow.Basic.Cell
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Profile.Periodization
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# From spatial tests to the pointwise integrated equation

The drift in Section 2 is read from time-independent tests.
Spatial integration by parts puts the Laplacian on the height, and the
noise term converges along the same local tests in the noise Hilbert space.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.Foundations.FlowExistence

private theorem continuous_laplacian {u : Plane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (Δ u) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (ι := Fin 2) ℝ)]
  apply continuous_finsetSum
  intro i _
  exact (continuous_eval_const _).comp (hu.continuous_iteratedFDeriv (by simp))

private theorem drift_test {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {u φ f : Plane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ cell l)
    (he : EqOn φ f (cell l)) (c : ℝ) :
    ∫ x in cell l, (Δ φ) x / 2 * u x + φ x * (‖fderiv ℝ u x‖ ^ 2 - c) / 2 =
      ∫ x in cell l, f x * kpzDrift c u x := by
  have hgrad := (hu.continuous_fderiv (by simp)).norm.pow 2
  have hA : IntegrableOn (fun x => (Δ φ) x / 2 * u x) (cell l) :=
    FlowProof.integrable_cell hl hlt (((continuous_laplacian hφ).div_const 2).mul hu.continuous)
  have hB : IntegrableOn (fun x => φ x * (‖fderiv ℝ u x‖ ^ 2 - c) / 2) (cell l) :=
    FlowProof.integrable_cell hl hlt ((hφ.continuous.mul (hgrad.sub (continuous_const (y := c)))).div_const 2)
  have hA' : IntegrableOn (fun x => f x * (Δ u) x / 2) (cell l) :=
    FlowProof.integrable_cell hl hlt ((hf.continuous.mul (continuous_laplacian hu)).div_const 2)
  have hB' : IntegrableOn (fun x => f x * (‖fderiv ℝ u x‖ ^ 2 - c) / 2) (cell l) :=
    FlowProof.integrable_cell hl hlt ((hf.continuous.mul (hgrad.sub (continuous_const (y := c)))).div_const 2)
  rw [integral_add hA hB]
  have h1 : (∫ x in cell l, (Δ φ) x / 2 * u x) = ∫ x in cell l, f x * (Δ u) x / 2 := by
    simp_rw [div_mul_eq_mul_div, integral_div, setIntegral_laplacian_mul_of_eqOn hu hf hfc hfs he]
    exact congrArg (fun w : ℝ => w / 2)
      (setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun x hx => by rw [he hx])
  have h2 : (∫ x in cell l, φ x * (‖fderiv ℝ u x‖ ^ 2 - c) / 2) =
      ∫ x in cell l, f x * (‖fderiv ℝ u x‖ ^ 2 - c) / 2 :=
    setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun x hx => by rw [he hx]
  rw [h1, h2, ← integral_add hA' hB']
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by unfold kpzDrift; ring

private theorem timeIndependent_deriv {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (q : ℝ) (x : Plane) :
    fderiv ℝ (fun p : ℝ × Plane => φ p.2) (q, x) (1, 0) = 0 := by
  have h := (hφ.differentiable (by simp) x).hasFDerivAt.comp (q, x) (hasFDerivAt_snd (𝕜 := ℝ))
  change fderiv ℝ (φ ∘ Prod.snd) (q, x) (1, 0) = 0
  rw [h.fderiv]
  change fderiv ℝ φ x 0 = 0
  exact map_zero _

private theorem continuous_interval_drift {Ω : Type} [MeasurableSpace Ω] {U : ℝ × Ω → Height}
    (hm : Measurable U) (hs : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (U p)) (c : ℝ)
    {r t : ℝ} (hrt : r ≤ t) (ω : Ω)
    (hB : ∀ j, ∃ B : ℝ → ℝ, Integrable B (volume.restrict (Icc r t)) ∧
      ∀ᵐ q ∂(volume.restrict (Icc r t)), ∀ x,
        ‖iteratedFDeriv ℝ j (kpzDrift c (U (q, ω))) x‖ ≤ B q) :
    Continuous (fun x => ∫ q in r..t, kpzDrift c (U (q, ω)) x) := by
  let μ : Measure ℝ := volume.restrict (Icc r t)
  let N (p : ℝ × Ω) : Height := ⟨kpzDrift c (U p), (kpzDrift_smooth c (hs p)).continuous⟩
  have hNs (p : ℝ × Ω) : ContDiff ℝ (⊤ : ℕ∞) (N p) := kpzDrift_smooth c (hs p)
  have hNm : Measurable N := measurable_kpzDrift hm hs c
  have hMj (j : ℕ) (x : Plane) :
      Measurable (fun q => iteratedFDeriv ℝ j (N (q, ω)) x) := by
    simp_rw [← spatialJet_apply j (hNs _) x]
    exact (ContinuousMap.measurable_eval x).comp
      ((measurable_spatialJet j).comp (hNm.comp (measurable_id.prodMk measurable_const)))
  have hJ := (jet_integral_cutoff (μ := μ) (fun q => hNs (q, ω))
    (fun j x => (hMj j x).aestronglyMeasurable) hB).1 t
  have hμ : μ.restrict (Iic t) = μ := by
    dsimp [μ]
    rw [Measure.restrict_restrict measurableSet_Iic, inter_eq_right.mpr fun _ h => h.2]
  simp_rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
  exact ((show ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ q in Iic t, N (q, ω) x ∂μ) from hJ).continuous
    |>.congr (by intro x; change _ = ∫ q, N (q, ω) x ∂μ; rw [hμ]))

private theorem drift_integral_swap {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Continuous f) {N : ℝ × Plane → ℝ} (hm : Measurable N)
    {r t : ℝ} (hrt : r ≤ t) {B : ℝ → ℝ}
    (hBi : Integrable B (volume.restrict (Icc r t)))
    (hB : ∀ᵐ q ∂(volume.restrict (Icc r t)), ∀ x, ‖N (q, x)‖ ≤ B q) :
    ∫ q in r..t, ∫ x in cell l, f x * N (q, x) =
      ∫ x in cell l, f x * (∫ q in r..t, N (q, x)) := by
  let μ : Measure ℝ := volume.restrict (Icc r t)
  let ν : Measure Plane := volume.restrict (cell l)
  have hfI : Integrable f ν := FlowProof.integrable_cell hl hlt hf
  let B' := hBi.aestronglyMeasurable.mk B
  have hBm : Measurable B' := hBi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hBe : B =ᵐ[μ] B' := hBi.aestronglyMeasurable.ae_eq_mk
  have hB'i : Integrable B' μ := hBi.congr hBe
  have hB' : ∀ᵐ q ∂μ, ∀ x, ‖N (q, x)‖ ≤ B' q := by
    filter_upwards [hB, hBe] with q hq hqe x
    exact hqe ▸ hq x
  have hi : Integrable (fun p : ℝ × Plane => f p.2 * N p) (μ.prod ν) := by
    have hF : Measurable (fun p : ℝ × Plane => f p.2 * N p) :=
      (hf.measurable.comp measurable_snd).mul hm
    apply (hB'i.mul_prod hfI.norm).mono' hF.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hF.norm
      ((hBm.comp measurable_fst).mul (hf.measurable.norm.comp measurable_snd)))).2
    exact hB'.mono fun q hq => Eventually.of_forall fun x => by
      change ‖f x * N (q, x)‖ ≤ B' q * ‖f x‖
      rw [norm_mul, mul_comm (B' q)]
      exact mul_le_mul_of_nonneg_left (hq x) (norm_nonneg _)
  simp_rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  exact integral_integral_swap hi

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {s : ℝ} {h : Ω → Height}

/-- The fixed-pair integrated equation for the measurable smooth representative. -/
public theorem ae_integrated_interior (h1 : FlowWeak.Stmt) (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hh : Measurable h)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (hind : Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ s q (h ω) ω) s)
    (W : ℝ → Ω → Height)
    (hW : ∀ r t, r ≤ t → ∀ᵐ ω ∂P, ∀ x, W t ω x - W r ω x = noiseField η d v ξ r t x ω)
    (hWp : ∀ᵐ ω ∂P, ∀ t, IsPeriodic l (W t ω))
    {r t : ℝ} (hr : s < r) (hrt : r ≤ t) :
    ∀ᵐ ω ∂P, ∀ x, U.height (t, ω) x = U.height (r, ω) x +
      (∫ q in r..t, kpzDrift (pairPotential η d v 0) (U.height (q, ω)) x) +
      (W t ω x - W r ω x) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc r t)
  let c := pairPotential η d v 0
  let A (ω : Ω) (x : Plane) := ∫ q in r..t, kpzDrift c (U.height (q, ω)) x
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have htime : ∀ᵐ ω ∂P, ∀ᵐ q ∂μ, U.height (q, ω) = flow η d v ξ s q (h ω) ω := by
    let V (p : ℝ × Ω) := flow η d v ξ s (max s p.1) (h p.2) p.2
    have hm := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry s).2.2
    have hproj : Measurable (fun p : ℝ × Ω => (⟨max s p.1, le_max_left s p.1⟩ : Ici s)) :=
      (measurable_const.max measurable_fst).subtype_mk
    have hVm : Measurable V :=
      hm.comp ((hproj.prodMk (hh.comp measurable_snd)).prodMk measurable_snd)
    have hV : ∀ᵐ ω ∂P, ∀ᵐ q ∂μ, U.height (q, ω) = V (q, ω) := by
      apply (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun U.measurable_height hVm)).1
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with q hq
      have hsq := hr.trans_le hq.1
      simpa only [V, max_eq_right hsq.le] using U.ae_eq q hsq
    filter_upwards [hV] with ω hω
    filter_upwards [hω, ae_restrict_mem (μ := volume) measurableSet_Icc] with q hq hmem
    simpa only [V, max_eq_right (hr.trans_le hmem.1).le] using hq
  have henv := ae_drift_envelopes h2 h3 hd hv hdl hlt hξ hper U (t := t) hr c
  have hNm : Measurable (fun p : ℝ × Ω =>
      (⟨kpzDrift c (U.height p), (kpzDrift_smooth c (U.smooth p)).continuous⟩ : Height)) :=
    measurable_kpzDrift U.measurable_height U.smooth c
  have hpoint {x : Plane} (hx : x ∈ cell l) :
      ∀ᵐ ω ∂P, U.height (t, ω) x = U.height (r, ω) x + A ω x + (W t ω x - W r ω x) := by
    obtain ⟨b, hb, hsmall⟩ := exists_cell_bumps hx
    let φ (n : ℕ) := periodize l ((b n).normed volume)
    have hφ (n : ℕ) := local_periodized_bump hl hlt (b n) (hb n)
    have hw (n : ℕ) := h1 η d v l hd hv hdl hlt Ω P ξ hξ s r t hr hrt h hh hper hind
      (fun p => φ n p.2) ((hφ n).1.of_le (by simp) |>.comp contDiff_snd) (fun _ => (hφ n).2.1)
    choose g hg hidentity using hw
    obtain ⟨ns, hns, hGa⟩ := ae_noise_bump_subseq hξ.toIsWhiteNoise hd hv hl hlt hx hb hsmall hg
    filter_upwards [hGa, ae_all_iff.2 hidentity, U.ae_eq r hr, U.ae_eq t (hr.trans_le hrt),
      htime, henv, hW r t hrt] with ω hGa hw her het htime hopen hWω
    have hcA := continuous_interval_drift U.measurable_height U.smooth c hrt ω hopen
    obtain ⟨B, hBi, hB⟩ := hopen 0
    have hbnd : ∀ᵐ q ∂μ, ∀ x, ‖kpzDrift c (U.height (q, ω)) x‖ ≤ B q :=
      hB.mono fun q hq x => by simpa only [norm_iteratedFDeriv_zero] using hq x
    have hNm' : Measurable (fun p : ℝ × Plane => kpzDrift c (U.height (p.1, ω)) p.2) :=
      continuous_eval.measurable.comp
        ((hNm.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
    let T (n : ℕ) (f : Plane → ℝ) := ∫ y in cell l, (b n).normed volume y * f y
    have he (n : ℕ) : T n (U.height (t, ω)) =
        T n (U.height (r, ω)) + ξ (g n) ω + T n (A ω) := by
      have hw' := hw n
      simp only [timeIndependent_deriv (φ := φ n) (hφ n).1, zero_add, ← her, ← het] at hw'
      have hR : ∫ q in r..t, ∫ y in cell l, (Δ (φ n)) y / 2 *
          flow η d v ξ s q (h ω) ω y +
          φ n y * (‖fderiv ℝ (flow η d v ξ s q (h ω) ω) y‖ ^ 2 - c) / 2 =
          ∫ q in r..t, ∫ y in cell l, (b n).normed volume y * kpzDrift c (U.height (q, ω)) y := by
        simp only [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
        apply integral_congr_ae
        filter_upwards [htime] with q hq
        rw [← hq]
        exact drift_test hl hlt (U.smooth (q, ω)) (hφ n).1 (b n).contDiff_normed
          (b n).hasCompactSupport_normed ((b n).tsupport_normed_eq (μ := volume) |>.symm ▸ hb n) (hφ n).2.2 c
      rw [hR, drift_integral_swap hl hlt ((b n).continuous_normed (μ := volume)) hNm' hrt hBi hbnd] at hw'
      have hT (f : Plane → ℝ) : ∫ y in cell l, φ n y * f y = T n f :=
        setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun y hy =>
          congrArg (fun w : ℝ => w * f y) ((hφ n).2.2 hy)
      rw [hT, hT] at hw'
      exact hw'
    have hT {f : Plane → ℝ} (hf : Continuous f) :
        Tendsto (fun n => T (ns n) f) atTop (𝓝 (f x)) :=
      (bump_average_tendsto hb hsmall hf).comp hns.tendsto_atTop
    have hleft := hT (U.height (t, ω)).continuous
    simp_rw [he] at hleft
    have hright := ((hT (U.height (r, ω)).continuous).add hGa).add (hT hcA)
    rw [← hWω x] at hright
    have H := tendsto_nhds_unique hleft hright
    linarith only [H]
  have hD (n : ℕ) : ∀ᵐ ω ∂P, ∀ hx : denseSeq Plane n ∈ cell l,
      U.height (t, ω) (denseSeq Plane n) = U.height (r, ω) (denseSeq Plane n) +
        A ω (denseSeq Plane n) + (W t ω (denseSeq Plane n) - W r ω (denseSeq Plane n)) := by
    by_cases hx : denseSeq Plane n ∈ cell l
    · exact (hpoint hx).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h => (hx h).elim
  filter_upwards [ae_all_iff.2 hD, henv, hWp] with ω hω henv hWp
  let f (x : Plane) := U.height (r, ω) x + A ω x + (W t ω x - W r ω x)
  have hAf : IsPeriodic l (A ω) := by
    intro a ha x
    simp_rw [A, kpzDrift_periodic c (U.periodic _) a ha]
  have hfc : Continuous f := ((U.height (r, ω)).continuous.add
    (continuous_interval_drift U.measurable_height U.smooth c hrt ω henv)).add
    ((W t ω).continuous.sub (W r ω).continuous)
  have hfp : IsPeriodic l f := by
    intro a ha x
    simp only [f, U.periodic _ a ha, hAf a ha, hWp _ a ha]
  have he : EqOn (U.height (t, ω)) f (cell l) := by
    have hdense := denseRange_denseSeq Plane
    intro x hx
    by_contra hne
    obtain ⟨y, ⟨⟨hy, hny⟩, n, rfl⟩⟩ := hdense.inter_open_nonempty
      (cell l ∩ {y | U.height (t, ω) y ≠ f y})
      ((isOpen_cell l).inter (isClosed_eq (U.height (t, ω)).continuous hfc).isOpen_compl)
      ⟨x, hx, hne⟩
    exact hny (hω n hy)
  exact congrFun (eq_of_eqOn_cell hl hlt (U.height (t, ω)).continuous hfc (U.periodic _) hfp he)

end KPZ.Foundations.FlowExistence
