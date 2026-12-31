module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Sequences

/-! The derivative of the torus spin correlation, computed from the integral equation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Matrix RealInnerProductSpace

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m g : ℝ}
  {φ : ℝ → Ω → TorusField L}

private theorem stationary_eLpNorm_tendsto
    {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P)
    (hPath : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0))
    {f : TorusField L → ℝ} (hc : Continuous f) (hf : MemLp f 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => eLpNorm (fun ω => f (φ s ω) - f (φ t ω)) 2 P)
      (𝓝[Ici 0] t) (𝓝 0) := by
  let I := Ici (0 : ℝ)
  rw [← map_nhds_subtype_val (⟨t, ht⟩ : I), tendsto_map'_iff, tendsto_iff_seq_tendsto]
  intro s hs
  let F (n : ℕ) (ω : Ω) := f (φ (s n) ω)
  let a (ω : Ω) := f (φ t ω)
  have hF (n : ℕ) : MemLp (F n) 2 P := (hLaw _ (s n).2).memLp_comp hf
  have ha : MemLp a 2 P := (hLaw t ht).memLp_comp hf
  have hui : UnifIntegrable F 2 P := by
    refine unifIntegrable_of (by norm_num) (by norm_num)
      (fun n => (hF n).aestronglyMeasurable) fun ε hε => ?_
    have hu := uniformIntegrable_const (ι := Unit) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num) hf
    have htail := hu.spec (by norm_num) (by norm_num) (ε := ε) (by exact_mod_cast hε)
    obtain ⟨C, hC⟩ := htail
    refine ⟨C, fun n => ?_⟩
    let aC := {z : TorusField L | C ≤ ‖f z‖₊}.indicator f
    have hm : Measurable aC := hc.measurable.indicator
      (measurableSet_le measurable_const hc.measurable.nnnorm)
    change eLpNorm (aC ∘ φ (s n)) 2 P ≤ ε
    have h := hLaw _ (s n).2
    rw [← eLpNorm_map_measure hm.aestronglyMeasurable h.aemeasurable, h.map_eq]
    exact hC ()
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (a ω)) := by
    filter_upwards [hPath] with ω hω
    have hp : ContinuousOn (fun r => f (φ r ω)) I :=
      hc.comp_continuousOn (continuousOn_pi.2 hω)
    exact (continuousOn_iff_continuous_domRestrict.1 hp).continuousAt.tendsto.comp hs
  exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hF n).aestronglyMeasurable) ha hui hlim

theorem stationary_pairing_continuous
    {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P)
    (hPath : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0))
    {f : TorusField L → ℝ} (hc : Continuous f) (hf : MemLp f 2 μ)
    {a : Ω → ℝ} (ha : MemLp a 2 P) :
    ContinuousOn (fun t => ∫ ω, a ω * f (φ t ω) ∂P) (Ici 0) := by
  let I := Ici (0 : ℝ)
  let F (t : I) := fun ω => f (φ t ω)
  have hF (t : I) : MemLp (F t) 2 P := (hLaw _ t.2).memLp_comp hf
  let U (t : I) := (hF t).toLp (F t)
  have hU : Continuous U := continuous_iff_continuousAt.2 fun t => by
    have h := stationary_eLpNorm_tendsto hLaw hPath hc hf t.2
    rw [← map_nhds_subtype_val t, tendsto_map'_iff] at h
    apply tendsto_iff_edist_tendsto_0.2
    simp only [U, Lp.edist_toLp_toLp]
    refine h.congr fun s => congrArg (fun q => eLpNorm q 2 P) ?_
    funext ω
    simp only [Pi.sub_apply, F]
  have he (t : I) : (⟪ha.toLp a, U t⟫ : ℝ) = ∫ ω, a ω * F t ω ∂P := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, (hF t).coeFn_toLp] with ω h₁ h₂
    change (⟪ha.toLp a ω, (hF t).toLp (F t) ω⟫ : ℝ) = _
    rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
  exact continuousOn_iff_continuous_domRestrict.2
    ((continuous_const.inner hU).congr he)

omit [IsProbabilityMeasure P] in
private theorem exists_measurable_torus_paths
    (hm : ∀ t ≥ 0, AEMeasurable (φ t) P)
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0)) :
    ∃ ψ : ℝ → Ω → TorusField L, Measurable (Function.uncurry ψ) ∧
      ∀ᵐ ω ∂P, ∀ t ≥ 0, ψ t ω = φ t ω := by
  classical
  let d (q : ℚ) : ℝ := max 0 q
  let h (q : ℚ) := hm (d q) (le_max_left _ _)
  have he : ∀ᵐ ω ∂P, (∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0)) ∧
      ∀ q : ℚ, φ (d q) ω = (h q).mk (φ (d q)) ω :=
    hc.and (ae_all_iff.2 fun q => (h q).ae_eq_mk)
  let N := {ω | ¬ ((∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0)) ∧
    ∀ q : ℚ, φ (d q) ω = (h q).mk (φ (d q)) ω)}
  let S := (toMeasurable P N)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hgood (ω : Ω) (hω : ω ∈ S) :
      (∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0)) ∧
        ∀ q : ℚ, φ (d q) ω = (h q).mk (φ (d q)) ω := by
    by_contra hb
    exact hω (subset_toMeasurable P N hb)
  let ψ (t : ℝ) (ω : Ω) := if ω ∈ S then φ (max 0 t) ω else 0
  have hpc (ω : Ω) : Continuous (fun t => ψ t ω) := by
    by_cases hω : ω ∈ S
    · have hcont : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
      exact ((continuousOn_pi.2 (hgood ω hω).1).comp_continuous hcont
        (fun _ => le_max_left _ _)).congr (fun t => (ite_eq_left hω).symm)
    · simpa only [ψ, hω, ite_false] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : TorusField L)))
  refine ⟨ψ, measurable_uncurry_of_continuous_of_measurable hpc (fun t => ?_), ?_⟩
  · obtain ⟨q, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    let Y (n : ℕ) (ω : Ω) := if ω ∈ S then (h (q n)).mk (φ (d (q n))) ω else 0
    refine measurable_of_tendsto_metrizable
      (f := Y) (fun n => (h (q n)).measurable_mk.ite hS measurable_const) ?_
    apply tendsto_pi_nhds.2
    intro ω
    have e (n : ℕ) : Y n ω = ψ (q n) ω := by
      by_cases hω : ω ∈ S
      · simpa only [Y, ψ, d, hω, ite_true] using ((hgood ω hω).2 (q n)).symm
      · simp only [Y, ψ, hω, ite_false]
    exact (((hpc ω).tendsto t).comp hq.2).congr (fun n => (e n).symm)
  · have hN : P N = 0 := ae_iff.1 he
    have hSae : ∀ᵐ ω ∂P, ω ∈ S := by
      rw [ae_iff]
      simp only [S, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable, hN]
    filter_upwards [hSae] with ω hω
    intro t ht
    simp only [ψ, hω, ite_true, max_eq_right ht]

omit [NeZero L] in
private theorem stationary_pairing_fubini
    {μ : Measure (TorusField L)} {ψ : ℝ → Ω → TorusField L}
    (hm : Measurable (Function.uncurry ψ))
    (hLaw : ∀ t ≥ 0, HasLaw (ψ t) μ P)
    {f : TorusField L → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    {a : Ω → ℝ} (ha : MemLp a 2 P) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, ∫ ω, a ω * f (ψ s ω) ∂P) =
      ∫ ω, (∫ s in 0..t, a ω * f (ψ s ω)) ∂P := by
  let ν := volume.restrict (Ioc 0 t)
  let F (z : ℝ × Ω) := a z.2 * f (ψ z.1 z.2)
  have hF : AEStronglyMeasurable F (ν.prod P) :=
    (ha.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).aestronglyMeasurable.mul
      (hf.comp hm).aestronglyMeasurable
  refine intervalIntegral_integral_swap ?_
  rw [uIoc_of_le ht]
  change Integrable F (ν.prod P)
  rw [integrable_prod_iff hF]
  have h₂ (s : ℝ) (hs : 0 ≤ s) : MemLp (fun ω => f (ψ s ω)) 2 P :=
    (hLaw s hs).memLp_comp hf₂
  have hae : ∀ᵐ s ∂ν, s ∈ Ioc 0 t := by
    exact ae_restrict_mem measurableSet_Ioc
  refine ⟨hae.mono (fun s hs => ha.integrable_mul (h₂ s hs.1.le)), ?_⟩
  refine (integrable_const ((∫ ω, a ω ^ 2 ∂P) + ∫ z, f z ^ 2 ∂μ)).mono'
    hF.norm.integral_prod_right' ?_
  filter_upwards [hae] with s hs
  have H := hLaw s hs.1.le
  have haSq : Integrable (fun ω => a ω ^ 2) P := by
    exact (ha.integrable_mul ha).congr (ae_of_all _ fun ω => (Pi.mul_apply ..).trans (sq (a ω)).symm)
  have hbSq : Integrable (fun ω => f (ψ s ω) ^ 2) P := by
    exact ((h₂ s hs.1.le).integrable_mul (h₂ s hs.1.le)).congr
      (ae_of_all _ fun ω => (Pi.mul_apply ..).trans (sq (f (ψ s ω))).symm)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    (∫ ω, ‖F (s, ω)‖ ∂P) ≤ ∫ ω, a ω ^ 2 + f (ψ s ω) ^ 2 ∂P := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (haSq.add hbSq)
      filter_upwards with ω
      change |a ω * f (ψ s ω)| ≤ ((fun ω => a ω ^ 2) + fun ω => f (ψ s ω) ^ 2) ω
      rw [Pi.add_apply, abs_le]
      constructor
      · nlinarith [sq_nonneg (a ω + f (ψ s ω)), sq_nonneg (a ω), sq_nonneg (f (ψ s ω))]
      · nlinarith [sq_nonneg (a ω - f (ψ s ω)), sq_nonneg (a ω), sq_nonneg (f (ψ s ω))]
    _ = _ := by
      rw [integral_add haSq hbSq, ← H.map_eq,
        integral_map H.aemeasurable (hf.pow_const 2).aestronglyMeasurable]

private theorem drift_memLp (hg : 0 < g) (x : TorusSite L) :
    MemLp (fun z => torusLangevinDrift L m g z x) 2 (torusGibbs L m g) := by
  have hd := Bridge.torus_density (L := L) m g hg
  have hx (y : TorusSite L) : MemLp (fun z : TorusField L => z y) 2 (torusGibbs L m g) := by
    simpa only [pow_one] using S12Exist.torusPower_memLp m g hg hd y 1
  unfold torusLangevinDrift
  simp only [laplacian_mulVec_apply]
  exact ((memLp_finsetSum _ fun k _ => ((hx _).add (hx _)).sub ((hx x).const_mul 2)).sub
    ((hx x).const_mul m)).sub ((S12Exist.torusPower_memLp m g hg hd x 3).const_mul g)

theorem torusSpinPair_hasDerivWithinAt (hstation : TorusLangevinStationaryReversible.Stmt)
    (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (t : ℝ) (ht : 0 ≤ t) (y x : TorusSite L) :
    HasDerivWithinAt (fun s => ∫ ω, φ 0 ω y * φ s ω x ∂P)
      (∫ ω, φ 0 ω y * torusLangevinDrift L m g (φ t ω) x ∂P) (Ici 0) t := by
  let μ := torusGibbs L m g
  let a (ω : Ω) := φ 0 ω y
  let f (z : TorusField L) := torusLangevinDrift L m g z x
  let C (s : ℝ) := ∫ ω, a ω * φ s ω x ∂P
  let B (s : ℝ) := ∫ ω, a ω * f (φ s ω) ∂P
  have hLaw := (hstation L m g hg Ω P ξ φ hsol).1
  have hspin (y : TorusSite L) : MemLp (fun z : TorusField L => z y) 2 μ := by
    simpa only [pow_one] using
      S12Exist.torusPower_memLp m g hg (Bridge.torus_density (L := L) m g hg) y 1
  have ha : MemLp a 2 P := (hLaw 0 le_rfl).memLp_comp (hspin y)
  have hc : Continuous f := (continuous_apply x).comp (continuous_torusLangevinDrift m g)
  have hf : MemLp f 2 μ := drift_memLp hg x
  have hB : ContinuousOn B (Ici 0) := stationary_pairing_continuous hLaw hsol.continuous hc hf ha
  obtain ⟨ψ, hm, he⟩ := exists_measurable_torus_paths
    (fun s hs => (hLaw s hs).aemeasurable) hsol.continuous
  have hψ (s : ℝ) (hs : 0 ≤ s) : HasLaw (ψ s) μ P :=
    (hLaw s hs).congr (he.mono fun _ hw => hw s hs)
  have hidentity (s : ℝ) (hs : 0 ≤ s) :
      C s = C 0 + ∫ r in 0..s, B r := by
    let N (ω : Ω) := ξ (torusTimeSiteIndicator s x) ω
    have hN := hsol.noise.hasLaw _ (memLp_torusTimeSiteIndicator s x)
    have hN₂ : MemLp N 2 P := hN.memLp_comp (memLp_id_gaussianReal 2)
    have hNM : ∫ ω, N ω ∂P = 0 := by
      exact hN.integral_eq.trans integral_id_gaussianReal
    have hin : IndepFun a N P :=
      hsol.indep.comp (measurable_pi_apply y)
        (measurable_pi_apply (⟨torusTimeSiteIndicator s x, memLp_torusTimeSiteIndicator s x⟩ :
          NoiseTest (torusNoiseIntensity L)))
    have hmean : ∫ ω, a ω * (Real.sqrt 2 * N ω) ∂P = 0 := by
      have hh := hin.integral_mul_eq_mul_integral ha.aestronglyMeasurable hN₂.aestronglyMeasurable
      change (∫ ω, a ω * N ω ∂P) = _ at hh
      simp only [hNM, mul_zero] at hh
      have hmul : (fun ω => a ω * (Real.sqrt 2 * N ω)) =
          fun ω => Real.sqrt 2 * (a ω * N ω) := by
        funext ω
        ring
      rw [hmul, integral_const_mul, hh, mul_zero]
    have hiSpin (r : ℝ) (hr : 0 ≤ r) : Integrable (fun ω => a ω * φ r ω x) P := by
      exact (ha.integrable_mul ((hLaw r hr).memLp_comp (hspin x))).congr
        (ae_of_all _ fun ω => Pi.mul_apply ..)
    have h0 := hiSpin 0 le_rfl
    have hsx := hiSpin s hs
    have hNoise : Integrable (fun ω => a ω * (Real.sqrt 2 * N ω)) P :=
      (ha.integrable_mul (hN₂.const_mul (Real.sqrt 2))).congr
        (ae_of_all _ fun ω => Pi.mul_apply ..)
    have hEq : (fun ω => a ω * φ s ω x) =ᵐ[P] fun ω =>
        a ω * φ 0 ω x + (∫ r in 0..s, a ω * f (ψ r ω)) + a ω * (Real.sqrt 2 * N ω) := by
      filter_upwards [hsol.integral_eq s hs x, he] with ω hw hmω
      have hi : (∫ r in 0..s, a ω * f (ψ r ω)) = a ω * ∫ r in 0..s, f (φ r ω) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        exact congrArg f (hmω r hr.1)
      rw [hi]
      change φ s ω x = φ 0 ω x + (∫ r in 0..s, f (φ r ω)) + Real.sqrt 2 * N ω at hw
      rw [hw]
      ring
    have hI : Integrable (fun ω => ∫ r in 0..s, a ω * f (ψ r ω)) P := by
      apply ((hsx.sub h0).sub hNoise).congr
      filter_upwards [hEq] with ω hw
      simp only [Pi.sub_apply] at *
      linarith only [hw]
    change (∫ ω, a ω * φ s ω x ∂P) = _
    have hsum : Integrable (fun ω => a ω * φ 0 ω x + ∫ r in 0..s, a ω * f (ψ r ω)) P :=
      (h0.add hI).congr (ae_of_all _ fun ω => Pi.add_apply ..)
    rw [integral_congr_ae hEq, integral_add hsum hNoise, integral_add h0 hI, hmean, add_zero,
      ← stationary_pairing_fubini hm hψ hc.measurable hf ha hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    apply integral_congr_ae
    filter_upwards [he] with ω hω using by rw [hω r hr.1]
  let J (s : ℝ) := B (max 0 s)
  have hJ : Continuous J :=
    hB.comp_continuous (show Continuous (fun s : ℝ => max 0 s) from continuous_const.max continuous_id)
      (fun _ => le_max_left _ _)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable 0 t)
    hJ.aestronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt).const_add
      (C 0)
  have hJt : J t = B t := congrArg B (max_eq_right ht)
  rw [hJt] at hd
  have hp (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      C s = C 0 + ∫ r in 0..s, J r := by
    rw [hidentity s hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact congrArg B (max_eq_right hr.1).symm
  exact hd.hasDerivWithinAt.congr (fun s hs => hp s hs) (hp t ht)

theorem torusCorrelation_hasDerivWithinAt (hstation : TorusLangevinStationaryReversible.Stmt)
    (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (t : ℝ) (ht : 0 ≤ t) (x : TorusSite L) :
    HasDerivWithinAt (fun s => torusDynCorrelation φ P s x)
      (∫ ω, φ 0 ω 0 * torusLangevinDrift L m g (φ t ω) x ∂P) (Ici 0) t :=
  torusSpinPair_hasDerivWithinAt hstation hg hsol t ht 0 x

end Phi44.Proofs.KTorus
