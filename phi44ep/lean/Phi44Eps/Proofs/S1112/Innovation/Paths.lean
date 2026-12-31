module

public import Phi44Eps.Proofs.S1112.Innovation.Setting
import Phi44Eps.Proofs.S1112.Innovation.Series
import Phi44Eps.Proofs.S9.LatticeChain.Field
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The drift along the paths of the observations

Paper `paper/phi44eps.tex`, lines 3922–3929. Almost surely the paths `u ↦ h_u(x)` are continuous (`exists_goodEvent`). The mean of `∫_r^∞ |α d_u K_u m_u(h_u)| du/u` is at most
`E|φ| ∫_r^∞ α d_u du/u` (`lintegral_drift_le`). So the integral of (e.scal.innov) converges (`ae_paths`), and
`∫_ℓ^R α d_u K_u (φ - m_u(h_u)) du/u = (D_ℓ - D_R) φ - ∫_ℓ^R α d_u K_u m_u(h_u) du/u` (`integral_average`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

open Phi44Eps.Proofs.LatticeChain

variable {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field} {r : ℝ} {E : Set Ω}

/-! ### The good event -/

/-- Almost surely all series `D_s φ`, `s > 0`, converge. -/
private theorem ae_summable_all (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * φ ω y := by
  have hn (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_summable_field hε hgb ch (hn n)] with ω hω s hs x
  obtain ⟨n, hns⟩ := exists_nat_one_div_lt hs
  refine Summable.of_norm_bounded (hω n x).norm fun y => ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (cutKernel_nonneg hε hs _), Real.norm_of_nonneg (cutKernel_nonneg hε (hn n) _)]
  exact mul_le_mul_of_nonneg_right (cutKernel_le hε (hn n) hns.le _) (norm_nonneg _)

/-- `D_u φ` is continuous in `u`. -/
private theorem continuousOn_smoothed (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {f : Field} (hf : ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * f y) (x : Site) :
    ContinuousOn (fun u => ∑' y, cutKernel ε u (x - y) * f y) (Ioi 0) := by
  intro u hu
  have hu2 : 0 < u / 2 := half_pos hu
  have h1 : ContinuousOn (fun u => ∑' y, cutKernel ε u (x - y) * f y) (Ioi (u / 2)) := by
    refine continuousOn_tsum (fun y => ((continuousOn_cutKernel hε (x - y)).mono (Ioi_subset_Ioi hu2.le)).mul continuousOn_const) (hf _ hu2 x).norm fun y v hv => ?_
    have hv0 : 0 < v := hu2.trans hv
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (cutKernel_nonneg hε hv0 _), Real.norm_of_nonneg (cutKernel_nonneg hε hu2 _)]
    exact mul_le_mul_of_nonneg_right (cutKernel_le hε hu2 (le_of_lt hv) _) (norm_nonneg _)
  exact (h1.continuousAt (Ioi_mem_nhds (half_lt_self hu))).continuousWithinAt

/-- An event of probability one on which the noise and the observations are continuous in the length and the series `D_s φ` converge. -/
theorem exists_goodEvent (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧ ∀ ω ∈ E, (∀ x, ContinuousOn (fun u => chainNoise ε φ H u ω x) (Ioi 0)) ∧
      (∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) ∧ ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * φ ω y := by
  let G : Set Ω := {ω | (∀ x, ContinuousOn (fun u => chainNoise ε φ H u ω x) (Ioi 0)) ∧ ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * φ ω y}
  have hS : chainLengths ⊤ = Ioi 0 := Set.ext fun s => mem_chainLengths_top
  have h1 : ∀ᵐ ω ∂P, ω ∈ G := by
    have h2 := ch.noise.continuous
    rw [hS] at h2
    exact h2.and (ae_summable_all hε hgb ch)
  refine ⟨(toMeasurable P Gᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [ae_iff]
    simp only [mem_compl_iff, not_not, ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact h1
  · have h2 : ω ∈ G := by
      by_contra hc
      exact hω (subset_toMeasurable _ _ hc)
    refine ⟨h2.1, fun x => ?_, h2.2⟩
    refine ((h2.1 x).add (continuousOn_smoothed hε h2.2 x)).congr fun u _ => ?_
    simp only [chainNoise_eq, Pi.add_apply]
    ring

/-- The observation at the length `max(u,r)`, on the event `E`. -/
@[expose] noncomputable def obsAt (H : ℝ → Ω → Field) (r : ℝ) (E : Set Ω) (u : ℝ) (ω : Ω) : Field := E.indicator (H (max u r)) ω

omit m in
theorem continuous_obsAt (hr : 0 < r) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) (ω : Ω) : Continuous fun u => obsAt H r E u ω := by
  by_cases hω : ω ∈ E
  · simp only [obsAt, indicator_of_mem hω]
    exact continuous_pi fun x => (hEc ω hω x).comp_continuous (continuous_id.max continuous_const) fun u => hr.trans_le (le_max_right _ _)
  · simp only [obsAt, indicator_of_notMem hω]
    exact continuous_const

omit m in
/-- The length and the observation are jointly measurable, for every σ-algebra for which the observations are measurable. -/
theorem measurable_lengthObs {m₁ : MeasurableSpace Ω} (hr : 0 < r) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) (h : ∀ u, Measurable[m₁] (obsAt H r E u)) :
    Measurable fun p : ℝ × Ω => (max p.1 r, obsAt H r E p.1 p.2) :=
  (measurable_fst.max measurable_const).prodMk (measurable_uncurry_of_continuous_of_measurable (continuous_obsAt hr hEc) h)

theorem measurable_obsAt (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) (hEm : MeasurableSet E) (u : ℝ) : Measurable (obsAt H r E u) :=
  (measurable_obs ch (hr.trans_le (le_max_right _ _))).indicator hEm

/-! ### The drift -/

/-- The drift `α d_u (K_u m_u(k))(x) / u` at the pair `(u,k)`. -/
@[expose] noncomputable def driftAt (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (x : Site) (p : ℝ × Field) : ℝ :=
  rate ε p.1 * ∑' y, smoothingKernel p.1 (x - y) * meanAt ε g lam y p

theorem measurable_rate (ε : ℝ) : Measurable (rate ε) := by
  unfold rate cutMass
  fun_prop

theorem measurable_smooth_mean (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (x y : Site) :
    Measurable fun p : ℝ × Field => smoothingKernel p.1 (x - y) * meanAt ε g lam y p :=
  ((continuous_smoothingKernel (x - y)).measurable.comp measurable_fst).mul (measurable_meanAt hε hgb hlam y)

theorem measurable_driftAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (x : Site) : Measurable (driftAt ε g lam x) :=
  ((measurable_rate ε).comp measurable_fst).mul (Measurable.tsum fun y => measurable_smooth_mean hε hgb hlam x y)

/-- **The mean of the absolute value of the integral** (line 3924). -/
theorem lintegral_drift_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    (hEm : MeasurableSet E) (hE : ∀ᵐ ω ∂P, ω ∈ E) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) (x : Site) :
    ∫⁻ ω, (∫⁻ u in Ioi r, ‖driftAt ε g lam x (u, H u ω)‖ₑ) ∂P ≤ (∫⁻ u in Ioi r, ‖rate ε u‖ₑ) * ENNReal.ofReal (1 + spinMass ε g lam) := by
  have hP := ch.isProbabilityMeasure
  have hV := measurable_lengthObs hr hEc (measurable_obsAt ch hr hEm)
  have h1 : ∫⁻ ω, (∫⁻ u in Ioi r, ‖driftAt ε g lam x (u, H u ω)‖ₑ) ∂P = ∫⁻ ω, (∫⁻ u in Ioi r, ‖driftAt ε g lam x (max u r, obsAt H r E u ω)‖ₑ) ∂P := by
    refine lintegral_congr_ae (hE.mono fun ω hω => setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
    simp only [obsAt, indicator_of_mem hω, max_eq_left (le_of_lt (mem_Ioi.1 hu))]
  have hm : Measurable fun p : ℝ × Ω => ‖driftAt ε g lam x (max p.1 r, obsAt H r E p.1 p.2)‖ₑ := ((measurable_driftAt hε hgb hlam x).comp hV).enorm
  rw [h1, lintegral_lintegral_swap (f := fun ω u => ‖driftAt ε g lam x (max u r, obsAt H r E u ω)‖ₑ) (hm.comp measurable_swap).aemeasurable, ← lintegral_mul_const _ (measurable_rate ε).enorm]
  refine setLIntegral_mono ((measurable_rate ε).enorm.mul_const _) fun u hu => ?_
  have hu0 : 0 < u := hr.trans hu
  have h2 : ∫⁻ ω, ‖driftAt ε g lam x (max u r, obsAt H r E u ω)‖ₑ ∂P ≤ ∫⁻ ω, ‖rate ε u‖ₑ * ∑' y, ‖smoothingKernel u (x - y) * meanAt ε g lam y (u, H u ω)‖ₑ ∂P := by
    refine lintegral_mono_ae (hE.mono fun ω hω => ?_)
    simp only [obsAt, indicator_of_mem hω, max_eq_left (le_of_lt (mem_Ioi.1 hu)), driftAt, enorm_mul (rate ε u)]
    exact mul_le_mul_right enorm_tsum_le_tsum_enorm _
  refine h2.trans ?_
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  exact mul_le_mul_right (lintegral_smooth_le hε hgb hlam ch hu0 x).2 _

theorem lintegral_rate_lt_top (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) : ∫⁻ u in Ioi r, ‖rate ε u‖ₑ < ⊤ := (integrableOn_rate hε hr).2

/-- **The paths at the lengths above `r`.** For almost every length the source has linear growth and the sums over `y` converge; the drift is integrable. -/
theorem ae_paths (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    (x : Site) : ∀ᵐ ω ∂P, (∀ᵐ u ∂volume.restrict (Ioi r), H u ω ∈ linearSources ∧ (Summable fun y => smoothingKernel u (x - y) * meanAt ε g lam y (u, H u ω)) ∧
      Summable fun y => smoothingKernel u (x - y) * φ ω y) ∧ IntegrableOn (fun u => driftAt ε g lam x (u, H u ω)) (Ioi r) := by
  have hP := ch.isProbabilityMeasure
  obtain ⟨E, hEm, hE, hEg⟩ := exists_goodEvent hε hgb ch
  have hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0) := fun ω hω => (hEg ω hω).2.1
  have hV := (measurable_lengthObs hr hEc (measurable_obsAt ch hr hEm)).comp measurable_swap
  have hs {a : Site → ℝ} (h : ∑' y, ‖a y‖ₑ < ⊤) : Summable a := by
    have h1 := ENNReal.summable_toReal h.ne
    simp only [toReal_enorm] at h1
    exact h1.of_norm
  -- the event in the product space
  let V : Ω × ℝ → ℝ × Field := fun p => (max p.2 r, obsAt H r E p.2 p.1)
  have hV' : Measurable V := hV
  have h1 : MeasurableSet {p : Ω × ℝ | (V p).2 ∈ linearSources ∧ ∑' y, ‖smoothingKernel (V p).1 (x - y) * meanAt ε g lam y (V p)‖ₑ < ⊤ ∧
      ∑' y, ‖smoothingKernel (V p).1 (x - y) * φ p.1 y‖ₑ < ⊤} := by
    have m1 : Measurable fun p : Ω × ℝ => ∑' y, ‖smoothingKernel (V p).1 (x - y) * meanAt ε g lam y (V p)‖ₑ :=
      Measurable.tsum fun y => ((measurable_smooth_mean hε hgb hlam x y).comp hV').enorm
    have m2 : Measurable fun p : Ω × ℝ => ∑' y, ‖smoothingKernel (V p).1 (x - y) * φ p.1 y‖ₑ := Measurable.tsum fun y =>
      (((continuous_smoothingKernel (x - y)).measurable.comp (measurable_fst.comp hV')).mul ((measurable_pi_apply y).comp (ch.measurable_field.comp measurable_fst))).enorm
    have m3 : MeasurableSet {p : Ω × ℝ | (V p).2 ∈ linearSources} := (measurable_snd.comp hV') measurableSet_linearSources
    exact m3.inter ((measurableSet_lt m1 measurable_const).inter (measurableSet_lt m2 measurable_const))
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := volume.restrict (Ioi r)) (p := fun ω u => (V (ω, u)).2 ∈ linearSources ∧
    ∑' y, ‖smoothingKernel (V (ω, u)).1 (x - y) * meanAt ε g lam y (V (ω, u))‖ₑ < ⊤ ∧ ∑' y, ‖smoothingKernel (V (ω, u)).1 (x - y) * φ ω y‖ₑ < ⊤) h1).2 (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu => ?_)
      have hu0 : 0 < u := hr.trans hu
      obtain ⟨h3, h4⟩ := lintegral_smooth_le hε hgb hlam ch hu0 x
      have h5 := ae_lt_top (Measurable.tsum fun y => (((measurable_pi_apply y).comp ch.measurable_field).const_mul (smoothingKernel u (x - y))).enorm) (h3.trans_lt ENNReal.ofReal_lt_top).ne
      have h6 := ae_lt_top (Measurable.tsum fun y => ((measurable_mean hε hgb hlam ch hu0 y).const_mul (smoothingKernel u (x - y))).enorm) (h4.trans_lt ENNReal.ofReal_lt_top).ne
      filter_upwards [hE, h5, h6, ae_obs_mem hε hgb ch hu0] with ω hω h7 h8 h9
      simp only [V, obsAt, indicator_of_mem hω, max_eq_left (le_of_lt (mem_Ioi.1 hu))]
      exact ⟨h9, h8, h7⟩)
  -- the drift
  have hd : Measurable fun p : Ω × ℝ => ‖driftAt ε g lam x (V p)‖ₑ := ((measurable_driftAt hε hgb hlam x).comp hV').enorm
  have h3 := lintegral_drift_le hε hgb hlam ch hr hEm hE hEc x
  have hVe {ω : Ω} (hω : ω ∈ E) {u : ℝ} (hu : u ∈ Ioi r) : V (ω, u) = (u, H u ω) := by
    simp only [V, obsAt, indicator_of_mem hω, max_eq_left (le_of_lt (mem_Ioi.1 hu))]
  have h4 : ∫⁻ ω, (∫⁻ u in Ioi r, ‖driftAt ε g lam x (V (ω, u))‖ₑ) ∂P < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae (hE.mono fun ω hω => setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_))
      (h3.trans_lt (ENNReal.mul_lt_top (lintegral_rate_lt_top hε hr) ENNReal.ofReal_lt_top))
    simp only [hVe hω hu]
  filter_upwards [hE, h2, ae_lt_top hd.lintegral_prod_right' h4.ne] with ω hω h5 h6
  constructor
  · filter_upwards [h5, ae_restrict_mem measurableSet_Ioi] with u h7 hu
    rw [hVe hω hu] at h7
    exact ⟨h7.1, hs h7.2.1, hs h7.2.2⟩
  · have h7 : IntegrableOn (fun u => driftAt ε g lam x (V (ω, u))) (Ioi r) :=
      ⟨((measurable_driftAt hε hgb hlam x).comp (hV'.comp measurable_prodMk_left)).aestronglyMeasurable, h6⟩
    exact h7.congr_fun (fun u hu => congrArg (driftAt ε g lam x) (hVe hω hu)) measurableSet_Ioi

/-! ### The integral of the average of the residual -/

/-- `∫_ℓ^R α d_u K_u f du/u = D_ℓ f - D_R f`. -/
private theorem integral_smooth (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {f : Field} (hf : ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * f y) {l R : ℝ} (hl : 0 < l)
    (hlR : l ≤ R) (x : Site) : IntegrableOn (fun u => rate ε u * ∑' y, smoothingKernel u (x - y) * f y) (Ioc l R) ∧
      ∫ u in Ioc l R, rate ε u * ∑' y, smoothingKernel u (x - y) * f y = (∑' y, cutKernel ε l (x - y) * f y) - ∑' y, cutKernel ε R (x - y) * f y := by
  let F (y : Site) (u : ℝ) : ℝ := rate ε u * smoothingKernel u (x - y) * f y
  have hF (y : Site) : Measurable (F y) := ((measurable_rate ε).mul (continuous_smoothingKernel _).measurable).mul_const _
  have hi (y : Site) : IntegrableOn (F y) (Ioc l R) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlR).1 (intervalIntegrable_density hl hlR (x - y))).mul_const _
  have hv (y : Site) (c : ℝ) : ∫ u in Ioc l R, rate ε u * smoothingKernel u (x - y) * c = (cutKernel ε l (x - y) - cutKernel ε R (x - y)) * c := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hlR, integral_density hε hl hlR]
  have hn (y : Site) : ∫ u in Ioc l R, ‖F y u‖ = (cutKernel ε l (x - y) - cutKernel ε R (x - y)) * ‖f y‖ := by
    rw [← hv]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [F, norm_mul, Real.norm_of_nonneg (rate_nonneg hε (hl.trans hu.1)), Real.norm_of_nonneg (smoothingKernel_nonneg u _)]
  have hR := hl.trans_le hlR
  have hs1 {s : ℝ} (h : 0 < s) : Summable fun y => cutKernel ε s (x - y) * ‖f y‖ :=
    (hf s h x).norm.congr fun y => by rw [norm_mul, Real.norm_of_nonneg (cutKernel_nonneg hε h _)]
  have hs : Summable fun y => ∫ u in Ioc l R, ‖F y u‖ := by
    simp only [hn, sub_mul]
    exact (hs1 hl).sub (hs1 hR)
  have e (u : ℝ) : rate ε u * ∑' y, smoothingKernel u (x - y) * f y = ∑' y, F y u := by
    rw [← tsum_mul_left]
    simp only [F, mul_assoc]
  simp only [e]
  refine ⟨integrable_tsum_of_summable hF hi hs, ?_⟩
  rw [← (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq]
  simp only [F, hv, sub_mul]
  exact (hf l hl x).tsum_sub (hf R hR x)

/-- `α d_u K_u (φ - m_u(h_u)) / u`. -/
@[expose] noncomputable def averageAt (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (x : Site) (u : ℝ) (ω : Ω) : ℝ :=
  rate ε u * ∑' y, smoothingKernel u (x - y) * residual ε g lam φ H u y ω

/-- **The integral of the average** (line 3926). -/
theorem integral_average (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    (x : Site) : ∀ᵐ ω ∂P, ∀ l R : ℝ, r ≤ l → l ≤ R → IntegrableOn (fun u => averageAt ε g lam φ H x u ω) (Ioc l R) ∧
      ∫ u in Ioc l R, averageAt ε g lam φ H x u ω =
        (H R ω x - chainNoise ε φ H R ω x) * (-1) + (H l ω x - chainNoise ε φ H l ω x) - ∫ u in Ioc l R, driftAt ε g lam x (u, H u ω) := by
  filter_upwards [ae_summable_all hε hgb ch, ae_paths hε hgb hlam ch hr x] with ω h1 h2 l R hrl hlR
  obtain ⟨h3, h4⟩ := integral_smooth hε h1 (hr.trans_le hrl) hlR x
  have hsub : Ioc l R ⊆ Ioi r := fun u hu => hrl.trans_lt hu.1
  have h5 := h2.2.mono_set hsub
  have h6 : (fun u => averageAt ε g lam φ H x u ω) =ᵐ[volume.restrict (Ioc l R)]
      fun u => rate ε u * (∑' y, smoothingKernel u (x - y) * φ ω y) - driftAt ε g lam x (u, H u ω) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2.1] with u hu
    simp only [averageAt, residual, driftAt, mul_sub]
    rw [hu.2.2.tsum_sub hu.2.1, mul_sub]
  refine ⟨(h3.sub h5).congr h6.symm, ?_⟩
  rw [integral_congr_ae h6, integral_sub h3 h5, h4, chainNoise_eq, chainNoise_eq]
  ring

end Phi44Eps.Proofs.ObsInnovation
