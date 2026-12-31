module

public import Phi44Eps.Proofs.S1112.Innovation.Noise
import Phi44Eps.Proofs.Foundations.Innovation.Main
import Phi44Eps.Proofs.S1112.Innovation.SameLaw
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# The increments of the innovation

Paper `paper/phi44eps.tex`, lines 3926–3936. Between two lengths `r ≤ R` the innovation has the increments `ζ̃_u - ζ̃_R = ζ_u - ζ_R + ∫_u^R α d_v K_v (φ - m_v(h_v)) dv/v`. They are adapted to the
observations, and the conditional mean of `K_v (φ - m_v(h_v))` vanishes. By `GaussianInnovation` they are an additive noise for the filtration of the observations, with the covariance of
`ζ_u - ζ_R`; so their law is that of `ζ_u - ζ_R` (`map_increments`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

open Phi44Eps.Proofs.LatticeChain
open Phi44Eps.Proofs.ChainEquation (completed completed_le le_completed measurable_completed measurable_completed_congr condExp_completed)

variable {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field} {r R : ℝ} {E : Set Ω}

/-- The innovation `ζ̃_l = h_l - ∫_l^∞ α d_u K_u m_u(h_u) du/u`. -/
@[expose] noncomputable def innov (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (H : ℝ → Ω → Field) (l : ℝ) (ω : Ω) (x : Site) : ℝ :=
  H l ω x - ∫ u in Ioi l, driftAt ε g lam x (u, H u ω)

/-! ### A measurable version of the average of the residual -/

/-- `α d_u K_u (φ - m_u(h_u)) / u` at the length `max(u,r)`, with the observations set to zero outside `E`. -/
private noncomputable def version (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (r : ℝ) (E : Set Ω) (x : Site) (u : ℝ) (ω : Ω) : ℝ :=
  rate ε (max u r) * ∑' y, smoothingKernel (max u r) (x - y) * (φ ω y - meanAt ε g lam y (max u r, obsAt H r E u ω))

omit m in
private theorem version_eq {ω : Ω} (hω : ω ∈ E) {u : ℝ} (hu : r ≤ u) (x : Site) : version ε g lam φ H r E x u ω = averageAt ε g lam φ H x u ω := by
  simp only [version, averageAt, residual, obsAt, indicator_of_mem hω, max_eq_left hu]

private theorem measurable_version (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    (hr : 0 < r) (hEm : MeasurableSet E) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) (x : Site) :
    Measurable fun p : ℝ × Ω => version ε g lam φ H r E x p.1 p.2 := by
  have hV := measurable_lengthObs hr hEc (measurable_obsAt ch hr hEm)
  have h1 : Measurable fun p : ℝ × Ω => max p.1 r := measurable_fst.max measurable_const
  exact ((measurable_rate ε).comp h1).mul (Measurable.tsum fun y => ((continuous_smoothingKernel (x - y)).measurable.comp h1).mul
    (((measurable_pi_apply y).comp (ch.measurable_field.comp measurable_snd)).sub ((measurable_meanAt hε hgb hlam y).comp hV)))

/-! ### The step -/

/-- The drift between the lengths `l` and `R` is measurable for the observations at the lengths at least `l`. -/
private theorem measurable_driftIntegral (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    {l : ℝ} (hl : 0 < l) (hEm : MeasurableSet E) (hE : ∀ᵐ ω ∂P, ω ∈ E) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)) (R : ℝ) (x : Site) :
    Measurable[completed P (obsAlgebra H l)] fun ω => ∫ u in Ioc l R, driftAt ε g lam x (max u l, obsAt H l E u ω) := by
  have h1 (u : ℝ) : Measurable[completed P (obsAlgebra H l)] (obsAt H l E u) := by
    have h2 : Measurable[obsAlgebra H l] (H (max u l)) :=
      (measurable_pi_apply (⟨max u l, le_max_right _ _, le_top⟩ : coarseLengths l ⊤)).comp (comap_measurable (obsPath H (coarseLengths l ⊤)))
    exact measurable_completed h2 (hE.mono fun ω hω => by rw [obsAt, indicator_of_mem hω]) (measurable_obsAt ch hl hEm u)
  have h3 := (measurable_driftAt hε hgb hlam x).comp (measurable_lengthObs (m₁ := completed P (obsAlgebra H l)) hl hEc h1)
  exact (@StronglyMeasurable.integral_prod_left _ _ _ _ (completed P (obsAlgebra H l)) (volume.restrict (Ioc l R)) _ _ _
    (fun u ω => driftAt ε g lam x (max u l, obsAt H l E u ω)) h3.stronglyMeasurable).measurable

/-- The data of the step between the lengths `r ≤ R`: a chain at a mass `λ ≥ λ_c`, and the event on which the paths are continuous. -/
private structure Step (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (P : Measure Ω) (r R : ℝ) (E : Set Ω) : Prop where
  hε : ε ∈ Icc (0 : ℝ) (1 / 5)
  hgb : IsFerroParam g (-lam)
  hlam : criticalMass ε g ≤ lam
  ch : IsLatticeChain ε g lam ⊤ 0 φ H P
  hr : 0 < r
  hrR : r ≤ R
  hEm : MeasurableSet E
  hE : ∀ᵐ ω ∂P, ω ∈ E
  hEz : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => chainNoise ε φ H u ω x) (Ioi 0)
  hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun u => H u ω x) (Ioi 0)

/-- The event on which the average of the residual is integrable between `r` and `R`. -/
private noncomputable def goodPaths (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (r R : ℝ) (E : Set Ω) (S : Finset Site) : Set Ω :=
  ⋂ x : S, {ω | ∫⁻ u in Ioc r R, ‖version ε g lam φ H r E x u ω‖ₑ < ⊤}

/-- The drift `γ_t = α d_u K_u (φ - m_u(h_u)) / u`, `u = R - t`, on this event. -/
private noncomputable def gammaAt (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (r R : ℝ) (E : Set Ω) (S : Finset Site) (t : ℝ) (ω : Ω) (x : S) : ℝ :=
  (goodPaths ε g lam φ H r R E S).indicator (version ε g lam φ H r E x (R - t)) ω

variable {S : Finset Site} {t : ℝ}

private theorem time_mem (ht : t ∈ Icc 0 (R - r)) : r ≤ R - t ∧ R - t ≤ R := ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem Step.measurable_version (h : Step ε g lam φ H P r R E) (x : Site) : Measurable fun p : ℝ × Ω => version ε g lam φ H r E x p.1 p.2 :=
  ObsInnovation.measurable_version h.hε h.hgb h.hlam h.ch h.hr h.hEm h.hEc x

private theorem Step.measurableSet_goodPaths (h : Step ε g lam φ H P r R E) : MeasurableSet (goodPaths ε g lam φ H r R E S) :=
  MeasurableSet.iInter fun x => measurableSet_lt ((h.measurable_version x).enorm.lintegral_prod_left' (μ := volume.restrict (Ioc r R))) measurable_const

private theorem Step.ae_goodPaths (h : Step ε g lam φ H P r R E) : ∀ᵐ ω ∂P, ω ∈ goodPaths ε g lam φ H r R E S := by
  have h1 : ∀ᵐ ω ∂P, ∀ x : S, ∫⁻ u in Ioc r R, ‖version ε g lam φ H r E x u ω‖ₑ < ⊤ := ae_all_iff.2 fun x => by
    filter_upwards [h.hE, integral_average h.hε h.hgb h.hlam h.ch h.hr x.1] with ω hω h2
    have h3 : ∫⁻ u in Ioc r R, ‖averageAt ε g lam φ H x u ω‖ₑ < ⊤ := (h2 r R le_rfl h.hrR).1.2
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_) h3
    exact congrArg enorm (version_eq hω hu.1.le x.1)
  exact h1.mono fun ω hω => mem_iInter.2 hω

private theorem measurable_indicator_reflect {F : ℝ → Ω → ℝ} (hF : Measurable fun p : ℝ × Ω => F p.1 p.2) {G : Set Ω} (hG : MeasurableSet G) (R : ℝ) :
    Measurable fun p : ℝ × Ω => G.indicator (F (R - p.1)) p.2 := by
  have h0 : Measurable fun p : ℝ × Ω => (R - p.1, p.2) := (measurable_fst.const_sub R).prodMk measurable_snd
  have h1 : Measurable fun p : ℝ × Ω => F (R - p.1) p.2 := hF.comp h0
  exact h1.indicator (measurable_snd hG)

private theorem Step.measurable_gamma_apply (h : Step ε g lam φ H P r R E) (x : S) : Measurable fun p : ℝ × Ω => gammaAt ε g lam φ H r R E S p.1 p.2 x := by
  unfold gammaAt
  exact measurable_indicator_reflect (F := version ε g lam φ H r E x.1) (h.measurable_version x.1) h.measurableSet_goodPaths R

private theorem Step.gamma_ae (h : Step ε g lam φ H P r R E) (ht : t ∈ Icc 0 (R - r)) (x : S) :
    (fun ω => gammaAt ε g lam φ H r R E S t ω x) =ᵐ[P] averageAt ε g lam φ H x (R - t) := by
  filter_upwards [h.hE, h.ae_goodPaths (S := S)] with ω h1 h2
  rw [gammaAt, indicator_of_mem h2, version_eq h1 (time_mem ht).1]

/-- The second moments of `γ` are bounded. -/
private theorem Step.gamma_moment (h : Step ε g lam φ H P r R E) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 (R - r), ∀ x : S, MemLp (fun ω => gammaAt ε g lam φ H r R E S t ω x) 2 P ∧ ∫ ω, gammaAt ε g lam φ H r R E S t ω x ^ 2 ∂P ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_Icc (a := r) (b := R) |>.exists_bound_of_continuousOn ((continuousOn_rate ε).mono fun u hu => h.hr.trans_le hu.1)
  refine ⟨B ^ 2 * spinMass ε g lam, fun t ht x => ?_⟩
  obtain ⟨h1, h2, -⟩ := average_residual h.hε h.hgb h.hlam h.ch (h.hr.trans_le (time_mem ht).1) x.1
  refine ⟨(h1.const_mul (rate ε (R - t))).ae_eq (h.gamma_ae ht x).symm, ?_⟩
  have h3 : ∫ ω, gammaAt ε g lam φ H r R E S t ω x ^ 2 ∂P = rate ε (R - t) ^ 2 * ∫ ω, (∑' y, smoothingKernel (R - t) (x.1 - y) * residual ε g lam φ H (R - t) y ω) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((h.gamma_ae ht x).mono fun ω hω => ?_)
    simp only [hω, averageAt, mul_pow]
  rw [h3]
  have h4 : rate ε (R - t) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (rate ε (R - t))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB (R - t) (time_mem ht)) 2
  exact mul_le_mul h4 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

private theorem Step.gamma_intervalIntegrable (h : Step ε g lam φ H P r R E) (ω : Ω) (x : S) :
    IntervalIntegrable (fun s => gammaAt ε g lam φ H r R E S s ω x) volume 0 (R - r) := by
  by_cases hω : ω ∈ goodPaths ε g lam φ H r R E S
  · simp only [gammaAt, indicator_of_mem hω]
    have h1 : IntervalIntegrable (fun u => version ε g lam φ H r E x u ω) volume r R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h.hrR).2 ⟨((h.measurable_version x).comp measurable_prodMk_right).aestronglyMeasurable, mem_iInter.1 hω x⟩
    have h2 := h1.symm.comp_sub_left R
    rwa [sub_self] at h2
  · simp only [gammaAt, indicator_of_notMem hω]
    exact intervalIntegrable_const

/-- The conditional means of `γ` vanish (line 3932). -/
private theorem Step.gamma_condExp (h : Step ε g lam φ H P r R E) (ht : t ∈ Icc 0 (R - r)) (x : S) :
    P[fun ω => gammaAt ε g lam φ H r R E S t ω x | obsFiltration P H r R t] =ᵐ[P] 0 := by
  have hP := h.ch.isProbabilityMeasure
  obtain ⟨K, hK⟩ := h.gamma_moment (S := S)
  refine condExp_completed (obsAlgebra_le h.ch (lengthAt_pos h.hr t)) ((hK t ht x).1.integrable one_le_two) ?_
  rw [lengthAt_eq ht]
  refine (condExp_congr_ae (h.gamma_ae ht x)).trans ?_
  refine (condExp_smul (μ := P) (rate ε (R - t)) (fun ω => ∑' y, smoothingKernel (R - t) (x.1 - y) * residual ε g lam φ H (R - t) y ω) (obsAlgebra H (R - t))).trans ?_
  filter_upwards [(average_residual h.hε h.hgb h.hlam h.ch (h.hr.trans_le (time_mem ht).1) x.1).2.2] with ω hω
  rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]

/-- The increment `ζ_u - ζ_R + ∫₀ᵗ γ` of the innovation, `u = R - t`. -/
private theorem Step.sum_ae (h : Step ε g lam φ H P r R E) (ht : t ∈ Icc 0 (R - r)) (x : S) :
    ∀ᵐ ω ∂P, motion ε φ H r R E t ω x + ∫ s in (0 : ℝ)..t, gammaAt ε g lam φ H r R E S s ω x =
      H (R - t) ω x - H R ω x - ∫ u in Ioc (R - t) R, driftAt ε g lam x (u, H u ω) := by
  filter_upwards [h.hE, h.ae_goodPaths (S := S), integral_average h.hε h.hgb h.hlam h.ch h.hr x.1] with ω h1 h2 h3
  have h4 : ∫ s in (0 : ℝ)..t, gammaAt ε g lam φ H r R E S s ω x = ∫ u in Ioc (R - t) R, averageAt ε g lam φ H x u ω := by
    simp only [gammaAt, indicator_of_mem h2]
    rw [intervalIntegral.integral_comp_sub_left (fun u => version ε g lam φ H r E x u ω) R, sub_zero, intervalIntegral.integral_of_le (time_mem ht).2]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => version_eq h1 ((time_mem ht).1.trans hu.1.le) x.1
  rw [h4, (h3 (R - t) R (time_mem ht).1 (time_mem ht).2).2, motion, indicator_of_mem h1, lengthAt_eq ht]
  simp only [Pi.sub_apply]
  ring

/-- The increments of the innovation are adapted to the observations. -/
private theorem Step.sum_adapted (h : Step ε g lam φ H P r R E) (ht : t ∈ Icc 0 (R - r)) :
    Measurable[obsFiltration P H r R t] fun ω => (fun x : S => motion ε φ H r R E t ω x) + fun x => ∫ s in (0 : ℝ)..t, gammaAt ε g lam φ H r R E S s ω x := by
  refine @Measurable.of_eval _ _ _ (obsFiltration P H r R t) _ _ fun x => ?_
  have h1 {u : ℝ} (hu : R - t ≤ u) : Measurable[obsFiltration P H r R t] (H u) := by
    have h2 : lengthAt r R t ≤ u := (lengthAt_eq ht).trans_le hu
    exact ((measurable_pi_apply (⟨u, h2, le_top⟩ : coarseLengths (lengthAt r R t) ⊤)).comp (comap_measurable (obsPath H (coarseLengths (lengthAt r R t) ⊤)))).mono
      (le_completed (obsAlgebra_le h.ch (lengthAt_pos h.hr t))) le_rfl
  have h2 := measurable_driftIntegral h.hε h.hgb h.hlam h.ch (lengthAt_pos (R := R) h.hr t) h.hEm h.hE h.hEc R x.1
  have h3 : Measurable[obsFiltration P H r R t] fun ω =>
      H (R - t) ω x - H R ω x - ∫ u in Ioc (lengthAt r R t) R, driftAt ε g lam x (max u (lengthAt r R t), obsAt H (lengthAt r R t) E u ω) :=
    (((measurable_pi_apply x.1).comp (h1 le_rfl)).sub ((measurable_pi_apply x.1).comp (h1 (time_mem ht).2))).sub h2
  refine measurable_completed_congr h3 ?_ ?_
  · filter_upwards [h.sum_ae ht x, h.hE] with ω h4 h5
    refine h4.trans ?_
    rw [lengthAt_eq ht]
    refine congrArg (H (R - t) ω x - H R ω x - ·) (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)
    simp only [obsAt, indicator_of_mem h5, max_eq_left hu.1.le]
  · have h4 : Measurable fun ω => ∫ s in Ioc 0 t, gammaAt ε g lam φ H r R E S s ω x :=
      ((h.measurable_gamma_apply x).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable
    simp only [intervalIntegral.integral_of_le ht.1]
    exact ((measurable_pi_apply x.1).comp (measurable_motion h.ch h.hr (h.hr.trans_le h.hrR) h.hEm t)).add h4

private theorem Step.continuousOn_covariance (h : Step ε g lam φ H P r R E) (x y : S) :
    ContinuousOn (fun t => rate ε (R - t) * smoothingKernel (R - t) (x.1 - y.1)) (Icc 0 (R - r)) :=
  (continuousOn_density ε (x.1 - y.1)).comp (by fun_prop) fun _ ht => mem_Ioi.2 (h.hr.trans_le (time_mem ht).1)

/-- **The increments of the innovation are an additive noise** for the filtration of the observations. -/
private theorem Step.isAdditiveNoise (h : Step ε g lam φ H P r R E) :
    IsAdditiveNoise (obsFiltration P H r R) (fun t (x y : S) => rate ε (R - t) * smoothingKernel (R - t) (x.1 - y.1)) (R - r)
      (fun t ω => (fun x : S => motion ε φ H r R E t ω x) + fun x => ∫ s in (0 : ℝ)..t, gammaAt ε g lam φ H r R E S s ω x) P := by
  have hP := h.ch.isProbabilityMeasure
  exact gaussianInnovation S Ω P (fieldFiltration P φ H r R) (obsFiltration P H r R) (R - r) _ _ (gammaAt ε g lam φ H r R E S) (sub_nonneg.2 h.hrR) h.continuousOn_covariance
    (isAdditiveNoise_motion h.hε h.ch h.hr h.hrR h.hEm h.hE h.hEz S) obsFiltration_le (Measurable.of_eval h.measurable_gamma_apply) h.gamma_moment h.gamma_intervalIntegrable
    (fun _ ht x => h.gamma_condExp ht x) fun _ ht => h.sum_adapted ht

/-- `ζ̃_l - ζ̃_R = h_l - h_R - ∫_l^R α d_u K_u m_u(h_u) du/u`. -/
private theorem innov_sub (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    {l : ℝ} (hl : l ∈ Icc r R) (x : Site) :
    ∀ᵐ ω ∂P, H l ω x - H R ω x - ∫ u in Ioc l R, driftAt ε g lam x (u, H u ω) = innov ε g lam H l ω x - innov ε g lam H R ω x := by
  filter_upwards [ae_paths hε hgb hlam ch hr x] with ω h2
  have h4 := setIntegral_union (μ := volume) (f := fun u => driftAt ε g lam x (u, H u ω)) (Ioc_disjoint_Ioi (le_refl R)) measurableSet_Ioi
    (h2.2.mono_set fun u hu => hl.1.trans_lt hu.1) (h2.2.mono_set (Ioi_subset_Ioi (hl.1.trans hl.2)))
  rw [Ioc_union_Ioi_eq_Ioi hl.2] at h4
  rw [innov, innov, h4]
  ring

/-- **The increments of the innovation have the law of the increments of the noise** (line 3936). -/
theorem map_increments (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r)
    (hrR : r ≤ R) {ι : Type} [Fintype ι] (l : ι → ℝ) (hl : ∀ i, l i ∈ Icc r R) (x : ι → Site) (c : ι → ℝ) :
    P.map (fun ω => ∑ i, c i * (innov ε g lam H (l i) ω (x i) - innov ε g lam H R ω (x i))) =
      P.map (fun ω => ∑ i, c i * (chainNoise ε φ H (l i) ω (x i) - chainNoise ε φ H R ω (x i))) := by
  classical
  have hP := ch.isProbabilityMeasure
  obtain ⟨E, hEm, hE, hEg⟩ := exists_goodEvent hε hgb ch
  have h : Step ε g lam φ H P r R E := ⟨hε, hgb, hlam, ch, hr, hrR, hEm, hE, fun ω hω => (hEg ω hω).1, fun ω hω => (hEg ω hω).2.1⟩
  let S : Finset Site := Finset.univ.image x
  let x' (i : ι) : S := ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have ht (i : ι) : R - l i ∈ Icc 0 (R - r) := ⟨sub_nonneg.2 (hl i).2, by linarith [(hl i).1]⟩
  have key := map_combination_eq (sub_nonneg.2 hrR) h.continuousOn_covariance (h.isAdditiveNoise (S := S)) (isAdditiveNoise_motion hε ch hr hrR hEm hE h.hEz S) Finset.univ
    (fun i => R - l i) ht x' c
  refine Eq.trans (Measure.map_congr ?_) (key.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.2 fun i => h.sum_ae (ht i) (x' i), ae_all_iff.2 fun i => innov_sub hε hgb hlam ch hr (hl i) (x i)] with ω h1 h2
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    have h3 := h1 i
    rw [sub_sub_cancel] at h3
    exact (h3.trans (h2 i)).symm
  · filter_upwards [hE] with ω h1
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    rw [motion, indicator_of_mem h1, lengthAt_eq (ht i), sub_sub_cancel]
    rfl

end Phi44Eps.Proofs.ObsInnovation
