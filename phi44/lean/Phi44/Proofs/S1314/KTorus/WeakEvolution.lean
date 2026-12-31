module

public import Phi44.Proofs.S1314.KTorus.CompactEvolution
import Phi44.Proofs.S1314.KTorus.GraphApproximation
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.TestApproximation
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Extending the compact-test evolution to the scalar weak generator in
the Gibbs Hilbert space. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {φ : ℝ → Ω → TorusField L}

omit [NeZero L] [IsProbabilityMeasure P] in
private theorem norm_toLp_comp_hasLaw {μ : Measure (TorusField L)}
    {E : Type*} [NormedAddCommGroup E] {q : Ω → TorusField L}
    (hq : HasLaw q μ P) {f : TorusField L → E} (hf : MemLp f 2 μ) :
    ‖(hq.memLp_comp hf).toLp (f ∘ q)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, ← eLpNorm_map_measure (hq.map_eq.symm ▸ hf.aestronglyMeasurable)
    hq.aemeasurable, hq.map_eq]

private theorem norm_real_toLp {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖(Complex.ofRealCLM.comp_memLp' hf).toLp (Complex.ofRealCLM ∘ f)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (Complex.ofRealCLM.comp_memLp' hf).aestronglyMeasurable
    hf.aestronglyMeasurable (ae_of_all _ fun z => Complex.norm_real (f z))

omit [NeZero L] [IsProbabilityMeasure P] in
private theorem torusTimePair_inner {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P) {u : TorusField L → ℂ} (hu : MemLp u 2 μ)
    {f : TorusField L → ℝ} (hf : MemLp f 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    torusTimePair φ P u f t =
      conj ⟪((hLaw 0 le_rfl).memLp_comp hu).toLp (u ∘ φ 0),
        (Complex.ofRealCLM.comp_memLp' ((hLaw t ht).memLp_comp hf)).toLp
          (Complex.ofRealCLM ∘ f ∘ φ t)⟫_ℂ := by
  rw [L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [((hLaw 0 le_rfl).memLp_comp hu).coeFn_toLp,
    (Complex.ofRealCLM.comp_memLp' ((hLaw t ht).memLp_comp hf)).coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', map_mul, Complex.conj_conj]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.conj_ofReal]

omit [NeZero L] [IsProbabilityMeasure P] in
theorem torusTimePair_norm_le {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P) {u : TorusField L → ℂ} (hu : MemLp u 2 μ)
    {f : TorusField L → ℝ} (hf : MemLp f 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖torusTimePair φ P u f t‖ ≤ ‖hu.toLp u‖ * ‖hf.toLp f‖ := by
  rw [torusTimePair_inner hLaw hu hf ht, Complex.norm_conj]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_real_toLp ((hLaw t ht).memLp_comp hf), norm_toLp_comp_hasLaw (hLaw 0 le_rfl) hu,
    norm_toLp_comp_hasLaw (hLaw t ht) hf]

omit [NeZero L] [IsProbabilityMeasure P] in
private theorem torusTimePair_diff_bound {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P) {u v : TorusField L → ℂ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) {f h : TorusField L → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖torusTimePair φ P u f t - torusTimePair φ P v h t‖ ≤
      ‖hu.toLp u - hv.toLp v‖ * ‖hf.toLp f‖ + ‖hv.toLp v‖ * ‖hf.toLp f - hh.toLp h‖ := by
  have hint (a : TorusField L → ℂ) (ha : MemLp a 2 μ) (b : TorusField L → ℝ) (hb : MemLp b 2 μ) :
      Integrable (fun z => a (φ 0 z) * (b (φ t z) : ℂ)) P :=
    (((hLaw 0 le_rfl).memLp_comp ha).integrable_mul
      (Complex.ofRealCLM.comp_memLp' ((hLaw t ht).memLp_comp hb))).congr
        (ae_of_all _ fun _ => Pi.mul_apply ..)
  have he : torusTimePair φ P u f t - torusTimePair φ P v h t =
      torusTimePair φ P (u - v) f t + torusTimePair φ P v (f - h) t := by
    unfold torusTimePair
    rw [← integral_sub (hint u hu f hf) (hint v hv h hh),
      ← integral_add (hint (u - v) (hu.sub hv) f hf) (hint v hv (f - h) (hf.sub hh))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring
  rw [he, ← MemLp.toLp_sub hu hv, ← MemLp.toLp_sub hf hh]
  exact (norm_add_le _ _).trans (add_le_add (torusTimePair_norm_le hLaw (hu.sub hv) hf ht)
    (torusTimePair_norm_le hLaw hv (hf.sub hh) ht))

omit [NeZero L] [IsProbabilityMeasure P] in
private theorem torusTimePair_limit {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P)
    {u : TorusField L → ℂ} (hu : MemLp u 2 μ) {f : TorusField L → ℝ} (hf : MemLp f 2 μ)
    {U : ℕ → TorusField L → ℂ} {F : ℕ → TorusField L → ℝ}
    (hU : ∀ n, MemLp (U n) 2 μ) (hF : ∀ n, MemLp (F n) 2 μ)
    (htU : Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hu.toLp u)))
    (htF : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => torusTimePair φ P (U n) (F n) t) atTop (𝓝 (torusTimePair φ P u f t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hU₀ := (htU.sub (tendsto_const_nhds (x := hu.toLp u))).norm
  have hF₀ := (htF.sub (tendsto_const_nhds (x := hf.toLp f))).norm
  simp only [sub_self, norm_zero] at hU₀ hF₀
  have hb := (hU₀.mul htF.norm).add (hF₀.const_mul ‖hu.toLp u‖)
  simp only [zero_mul, mul_zero, add_zero] at hb
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hb
  rw [dist_eq_norm]
  exact torusTimePair_diff_bound hLaw (hU n) hu (hF n) hf ht

private theorem torusTimePair_integral_limit {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P)
    (hPath : ∀ᵐ w ∂P, ∀ x, ContinuousOn (fun t => φ t w x) (Ici 0))
    {u : TorusField L → ℂ} (hu : MemLp u 2 μ) {f : TorusField L → ℝ} (hf : MemLp f 2 μ)
    {U : ℕ → TorusField L → ℂ} {F : ℕ → TorusField L → ℝ}
    (hU : ∀ n, MemLp (U n) 2 μ) (hF : ∀ n, MemLp (F n) 2 μ)
    (htU : Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hu.toLp u)))
    (htF : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hc : Continuous f) (hC : ∀ n, Continuous (F n)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in 0..t, torusTimePair φ P (U n) (F n) s) atTop
      (𝓝 (∫ s in 0..t, torusTimePair φ P u f s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let b (n : ℕ) := ‖(hU n).toLp (U n) - hu.toLp u‖ * ‖(hF n).toLp (F n)‖ +
    ‖hu.toLp u‖ * ‖(hF n).toLp (F n) - hf.toLp f‖
  have htB : Tendsto b atTop (𝓝 0) := by
    have hU₀ := (htU.sub (tendsto_const_nhds (x := hu.toLp u))).norm
    have hF₀ := (htF.sub (tendsto_const_nhds (x := hf.toLp f))).norm
    simp only [sub_self, norm_zero] at hU₀ hF₀
    simpa only [zero_mul, mul_zero, add_zero] using
      (hU₀.mul htF.norm).add (hF₀.const_mul ‖hu.toLp u‖)
  have h' := htB.mul_const |t - 0|
  rw [zero_mul] at h'
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h'
  rw [dist_eq_norm]
  have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := (uIcc_of_le ht).symm ▸ Icc_subset_Ici_self
  have hi : IntervalIntegrable (torusTimePair φ P (U n) (F n)) volume 0 t :=
    ((torusTimePair_continuous hLaw hPath (hU n) (hC n) (hF n)).mono hsub).intervalIntegrable
  have hj : IntervalIntegrable (torusTimePair φ P u f) volume 0 t :=
    ((torusTimePair_continuous hLaw hPath hu hc hf).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_sub hi hj]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  change ‖torusTimePair φ P (U n) (F n) s - torusTimePair φ P u f s‖ ≤ b n
  exact torusTimePair_diff_bound hLaw (hU n) hu (hF n) hf
    (hsub (uIoc_subset_uIcc hs))

theorem torusTimePair_weak_evolution {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {u b : TorusField L → ℂ} {U : TorusField L → TorusSite L → ℂ}
    (hu : IsWeakGenerator (torusGibbs L m g) u U b)
    (hscore : ∀ i, MemLp (fun z => sitePartial i (gibbsEnergy L m g) z • u z) 2 (torusGibbs L m g))
    {f : TorusField L → ℝ} (hf : Continuous f) (hfL : MemLp f 2 (torusGibbs L m g)) (t : ℝ≥0) :
    torusTimePair φ P u f t - torusTimePair φ P u f 0 =
      ∫ s in 0..(t : ℝ), torusTimePair φ P b f s := by
  let μ := torusGibbs L m g
  let H := gibbsEnergy L m g
  have hd : HasGibbsDensity H := ⟨TorusRev.integrable_exp_neg_gibbsEnergy m g hg,
    integral_exp_pos (TorusRev.integrable_exp_neg_gibbsEnergy m g hg)⟩
  have : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hs := S12Exist.smoothEnergy (L := L) m g
  obtain ⟨a, haS, haC, haT⟩ := graph_approximation_of_score hs hd hu hscore
  have hLa (n : ℕ) : MemLp (Bochner.generator H (a n)) 2 μ :=
    Bochner.generator_memLp hs (haS n) (haC n)
  have ha (n : ℕ) : MemLp (a n) 2 μ := (haS n).continuous.memLp_of_hasCompactSupport (haC n)
  have haT₁ := (continuous_fst.tendsto (Bochner.graph u b U hu.1.1 hu.1.2.1 hu.2.1)).comp haT
  have haT₃ := ((continuous_snd.comp continuous_snd).tendsto
    (Bochner.graph u b U hu.1.1 hu.1.2.1 hu.2.1)).comp haT
  have hta : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hu.1.1.toLp u)) := by
    change Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hu.1.1.toLp u)) at haT₁
    exact haT₁
  have htL : Tendsto (fun n => (hLa n).toLp (Bochner.generator H (a n))) atTop (𝓝 (hu.2.1.toLp b)) := by
    change Tendsto (fun n => (hLa n).toLp (Bochner.generator H (a n))) atTop (𝓝 (hu.2.1.toLp b))
      at haT₃
    exact haT₃
  let S : Set (Lp ℝ 2 μ) := {v | ∃ h : TorusField L → ℝ, v =ᵐ[μ] h ∧ HasCompactSupport h ∧ ContDiff ℝ ∞ h}
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  obtain ⟨v, hvs, hvT⟩ := mem_closure_iff_seq_limit.1 (hS (hfL.toLp f))
  choose fN hEq hC hS using hvs
  have hF (n : ℕ) : MemLp (fN n) 2 μ := (hS n).continuous.memLp_of_hasCompactSupport (hC n)
  have hvT' : Tendsto (fun n => (hF n).toLp (fN n)) atTop (𝓝 (hfL.toLp f)) :=
    hvT.congr fun n => Lp.ext ((hEq n).trans (hF n).coeFn_toLp.symm)
  have hLaw := (hstat L m g hg Ω P ξ φ hsol).1
  have hN (n : ℕ) : torusTimePair φ P (a n) (fN n) t - torusTimePair φ P (a n) (fN n) 0 =
      ∫ s in 0..(t : ℝ), torusTimePair φ P (Bochner.generator H (a n)) (fN n) s := by
    let E : TorusRev.TorusE L ≃L[ℝ] TorusField L := PiLp.continuousLinearEquiv 2 ℝ _
    have hc : HasCompactSupport (fN n ∘ WithLp.ofLp (p := 2)) := (hC n).comp_homeomorph E.toHomeomorph
    have hs' : ContDiff ℝ 1 (fN n ∘ WithLp.ofLp (p := 2)) := ((hS n).of_le (by simp)).comp E.contDiff
    exact torusTimePair_compact_evolution hg hsol hstat (haS n) (haC n)
      (TorusRev.Infra.semigroupC1b_of_compact hs' hc) (hF n) t
  have hlt := torusTimePair_limit hLaw hu.1.1 hfL ha hF hta hvT' t.2
  have hl₀ := torusTimePair_limit hLaw hu.1.1 hfL ha hF hta hvT' le_rfl
  have hr := torusTimePair_integral_limit hLaw hsol.continuous hu.2.1 hfL hLa hF htL hvT'
    hf (fun n => (hS n).continuous) t.2
  exact tendsto_nhds_unique (hlt.sub hl₀) (hr.congr fun n => (hN n).symm)

end Phi44.Proofs.KTorus
