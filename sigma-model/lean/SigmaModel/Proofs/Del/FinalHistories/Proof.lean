module

public import SigmaModel.Statements.Del.Final
public import SigmaModel.Proofs.Del.FinalHistories.Bias
public import SigmaModel.Proofs.Del.FinalHistories.Form
public import SigmaModel.Proofs.Del.FinalHistories.Density
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Statements.Grad.InitialGradientTools
import SigmaModel.Proofs.Hist.Log.Tools
import Mathlib.Probability.Kernel.WithDensity

/-!
# `DelFinalHistories` (l.del.final, P2:L3850–3866)

Target: `DelFinalHistories.Stmt`. The common law of two outputs `q, q'` which agree off the disk
of radius `10 K` about `o` is the history law of `q` conditioned on no history meeting the disk
of radius `10 K + s + 1`, where `s` is the range of the increment bound. Its density against the
law of either state is bounded and localised (`common_density`); the bias is e.del.bias
(`covariance_bias`) with the reciprocally weighted form bounded by `inverseForm_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace SigmaModel.DelFinalHistories

open Compact Hist Del HistoryLocalAgreement

noncomputable section

/-- The bias of a density is its covariance with the test. -/
private theorem mean_sub_eq_cov {Γ : Type} [MeasurableSpace Γ] (μ : Measure Γ)
    [IsProbabilityMeasure μ] {h : Γ → ℝ} (hm : Measurable h) (h0 : ∀ γ, 0 ≤ h γ) {M : ℝ}
    (hM : ∀ γ, h γ ≤ M) [IsProbabilityMeasure (μ.withDensity fun γ => ENNReal.ofReal (h γ))]
    {F : Γ → ℂ} (hF : Measurable F) (hFb : boundedTest F) :
    (∫ γ, F γ ∂μ.withDensity fun γ => ENNReal.ofReal (h γ)) - ∫ γ, F γ ∂μ =
      histCov μ (fun γ => (h γ : ℂ)) F := by
  have hdens (G : Γ → ℂ) : (∫ γ, G γ ∂μ.withDensity fun γ => ENNReal.ofReal (h γ)) =
      ∫ γ, (h γ : ℂ) * G γ ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), Complex.real_smul]
  have hb (γ : Γ) : ‖(h γ : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 γ)]
    exact hM γ
  have hhm : Measurable fun γ => (h γ : ℂ) := Complex.continuous_ofReal.measurable.comp hm
  have h1 : (∫ γ, (h γ : ℂ) ∂μ) = 1 := by
    have := hdens fun _ => 1
    simp only [mul_one] at this
    rw [← this, integral_const, probReal_univ, one_smul]
  obtain ⟨K, -, hK⟩ := hFb
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable K (.of_forall hK)
  obtain ⟨mF, hmF⟩ : ∃ m : ℂ, ∫ γ, F γ ∂μ = m := ⟨_, rfl⟩
  have hhF : Integrable (fun γ => (h γ : ℂ) * F γ) μ :=
    hFi.bdd_mul hhm.aestronglyMeasurable (.of_forall hb)
  have hhi : Integrable (fun γ => (h γ : ℂ)) μ :=
    Integrable.of_bound hhm.aestronglyMeasurable M (.of_forall hb)
  rw [hdens, hmF, histCov, h1, hmF]
  have e : (fun γ => conj ((h γ : ℂ) - 1) * (F γ - mF)) =
      fun γ => (h γ : ℂ) * F γ - mF * (h γ : ℂ) - (F γ - mF) := by
    funext γ
    rw [map_sub, Complex.conj_ofReal, map_one]
    ring
  have i1 : Integrable (fun γ => (h γ : ℂ) * F γ - mF * (h γ : ℂ)) μ :=
    hhF.sub (hhi.const_mul mF)
  have i2 : Integrable (fun γ => F γ - mF) μ := hFi.sub (integrable_const _)
  rw [e, integral_sub i1 i2, integral_sub hhF (hhi.const_mul mF), integral_const_mul,
    integral_sub hFi (integrable_const _), h1, hmF, integral_const, probReal_univ, one_smul]
  ring

/-- The history laws of one step, with a fixed set of excluded words, as a Markov kernel of the
two outputs. -/
private theorem exists_kernel {R n : ℕ} [NeZero R] {J : Type} [Fintype J] [LinearOrder J]
    (d : StepData (Site R R) Empty (Site R R) J n) (hchart : MeasurableSet d.chart)
    (E : Set d.Word) (hfin : IsFiniteMeasure (d.weights E).reference)
    (hw : Measurable (Function.uncurry (d.weights E).weight))
    (hprob : ∀ r ∈ d.chart, IsProbabilityMeasure (d.π E r)) :
    ∃ κ : Kernel (Spins R n × Spins R n) d.Collection, IsMarkovKernel κ ∧
      ∀ q q', spinState q ∈ d.chart → κ (q, q') = d.π E (spinState q) := by
  classical
  have := hfin
  have hZm : Measurable (d.Z E) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (d.weights E).reference)).measurable
  let k : State (Site R R) Empty n → d.Collection → ℝ≥0∞ := fun r γ =>
    ENNReal.ofReal (d.weight E r γ / d.Z E r)
  have hk : Measurable (Function.uncurry k) :=
    (Measurable.div hw (hZm.comp measurable_fst)).ennreal_ofReal
  obtain ⟨K, hK⟩ : ∃ K : Kernel (State (Site R R) Empty n) d.Collection,
      ∀ r, K r = d.π E r := by
    refine ⟨(Kernel.const _ (d.weights E).reference).withDensity k, fun r => ?_⟩
    have : IsSFiniteKernel (Kernel.const (State (Site R R) Empty n) (d.weights E).reference) :=
      inferInstance
    rw [Kernel.withDensity_apply _ hk, Kernel.const_apply]
    rfl
  have hsp : Measurable fun p : Spins R n × Spins R n => spinState p.1 :=
    measurable_fst.prodMk measurable_const
  let S : Set (Spins R n × Spins R n) := {p | spinState p.1 ∈ d.chart}
  have hS : MeasurableSet S := hsp hchart
  let κ : Kernel (Spins R n × Spins R n) d.Collection :=
    Kernel.piecewise hS (K.comap _ hsp) (Kernel.const _ (Measure.dirac empty))
  refine ⟨κ, ⟨fun p => ?_⟩, fun q q' h => ?_⟩
  · dsimp only [κ]
    rw [Kernel.piecewise_apply]
    split
    · next h =>
        rw [Kernel.comap_apply, hK]
        exact hprob _ h
    · rw [Kernel.const_apply]
      infer_instance
  · dsimp only [κ]
    rw [Kernel.piecewise_apply, ite_eq_left (show (q, q') ∈ S from h), Kernel.comap_apply, hK]

end

end SigmaModel.DelFinalHistories

namespace SigmaModel

open Compact Hist Del HistoryLocalAgreement DelFinalHistories

/-- l.del.final, P2:L3850–3866. -/
theorem DelFinalHistories.proof : DelFinalHistories.Stmt := by
  intro n hn t _ C P c₀ cPath α sStar Kmesh hC hc₀ hcP hα _ _
  refine ⟨min (α / 32) 1, lt_min (by positivity) one_pos, min_le_left _ _, ?_⟩
  intro u hu huM B hB
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hMom⟩ :=
    HistoryMoments.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP 1 le_rfl
  obtain ⟨bc, hbc, hCov⟩ := covariance_bias n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨Ks, hKs, hsum⟩ := gradTorusExpSum hα
  obtain ⟨k, hk⟩ : ∃ k, k = 10 * Kmesh := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = k + sStar + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 * ρ + 1) ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ by positivity
  refine ⟨max (max bm bc) (2 * N * Bm / cm),
    hbm.trans ((le_max_left _ _).trans (le_max_left _ _)), fun H hH => ?_⟩
  have hbmH : bm ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hbcH : bc ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hNH : 2 * N * Bm / cm ≤ H := (le_max_right _ _).trans hH
  have hH1 : 1 ≤ H := hbm.trans hbmH
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ,
      E₀ = (H + B) * (C * (H + B) ^ P * ((2 * k + 1) ^ 2 : ℕ)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hT : 0 ≤ H + B := by linarith
  have hE0 : 0 ≤ E₀ := hE₀ ▸ by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * Real.exp (2 * E₀) := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = M * Real.exp (α * ρ) * (1 + E₀) := ⟨_, rfl⟩
  refine ⟨M + 4 * (K ^ 2 * Bm * Ks), by positivity, ?_⟩
  intro R hR _ _ d U a₂ cut hHb hbH hterm hprop hsmooth hinc o
  have hbm' : bm ≤ d.b := hbmH.trans hHb
  have hbc' : bc ≤ d.b := hbcH.trans hHb
  have hblock : d.block = id := hterm.1
  have hchart : MeasurableSet d.chart := hprop.domains.1.measurableSet
  have hout : d.output ⊆ d.chart := hprop.domains.2.2.2.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = Compact.neighbourhood {o} k := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = Compact.neighbourhood {o} ρ := ⟨_, rfl⟩
  have hE := measurableSet_meetingWords d A'
  have norm (E : Set d.Word) (hEm : MeasurableSet E) :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ d hprop hsmooth E hEm
  have mom := hMom R hR _ _ _ d hbm' hprop hsmooth hinc
  have hmom (r : State (Site R R) Empty n) (hr : r ∈ d.chart) (y : Site R R) :
      d.moment ∅ r y 1 ≤ Bm := by
    refine (mom ∅ MeasurableSet.empty r hr y).trans (mul_le_of_le_one_right hBm.le ?_)
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg hcm.le (by linarith))
  -- histories rarely meet the enlarged disk
  have hsmall (r : State (Site R R) Empty n) (hr : r ∈ d.chart) :
      (d.π ∅ r).real (meeting d A') ≤ 1 / 2 := by
    have := ((norm ∅ MeasurableSet.empty).2.2.2.2.2 r hr).2.2.1
    refine (meeting_measure_le d ∅ r A').trans ?_
    have hcard : (A'.card : ℝ) ≤ N := by
      have h := HistLog.card_neighbourhood_le ({o} : Finset (Site R R)) ρ
      rw [Finset.card_singleton, one_mul, ← hA'] at h
      rw [hN]
      exact_mod_cast h
    have hexp : Real.exp (-cm * d.b) ≤ 1 / (cm * d.b) := by
      have h0 : 0 < cm * d.b := mul_pos hcm (by linarith)
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ h0 (by linarith [Real.add_one_le_exp (cm * d.b)])
    have hbig : 2 * N * Bm ≤ cm * d.b := by
      have h := (div_le_iff₀ hcm).1 (hNH.trans hHb)
      linarith
    calc (∑ y ∈ A', d.moment ∅ r y 1) ≤ ∑ _y ∈ A', Bm * (1 / (cm * d.b)) :=
          Finset.sum_le_sum fun y _ => (mom ∅ MeasurableSet.empty r hr y).trans
            (mul_le_mul_of_nonneg_left hexp hBm.le)
      _ = A'.card * Bm / (cm * d.b) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (mul_pos hcm (by linarith))]
          have := mul_le_mul_of_nonneg_right hcard hBm.le
          linarith
  obtain ⟨hfin, -, hwm, -, -, hdata⟩ := norm _ hE
  obtain ⟨κ, hκ, hκv⟩ := exists_kernel d hchart _ hfin hwm fun r hr => (hdata r hr).2.2.1
  refine ⟨κ, hκ, fun q q' hq hq' hag => ?_⟩
  dsimp only
  rw [← hk, ← hA]
  replace hag : agreesOff A q q' := by rw [hA, hk]; exact hag
  have hqc := hout hq
  have hqc' := hout hq'
  have hagree : d.Agree (Finset.univ \ A) (spinState q) (spinState q') := by
    intro z hz
    rcases z with x | y
    · have hx : x ∉ A := by
        have h := (Finset.mem_sdiff.1 hz).2
        simpa only [StepData.blockOf, Sum.elim_inl, hblock, id] using h
      simp only [joinState, spinState, Sum.elim_inl, hag x hx]
    · exact y.elim
  rw [hκv q q' hqc]
  have := (hdata _ hqc).2.2.1
  have hAA' : A ⊆ A' := by
    intro x hx
    rw [hA] at hx
    rw [hA']
    obtain ⟨w, hw, h⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, h.trans (by omega)⟩
  have hae := (hdata _ hqc).2.2.2
  refine ⟨hae.mono fun γ hγ g hg => ?_, .of_forall fun γ x hx => ?_, fun r hr => ?_⟩
  · refine Finset.disjoint_left.2 fun x hx hxA => (hγ.2.2 g hg).1 ?_
    exact ⟨x, Finset.mem_inter.2 ⟨hx, hAA' hxA⟩⟩
  · have h := undo_agree hprop γ hagree (Sum.inl x) (by
      simp only [StepData.blockOf, Sum.elim_inl, hblock, id]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)
    exact h
  have hrc : spinState r ∈ d.chart := by
    rcases hr with rfl | rfl
    exacts [hqc, hqc']
  have pair : Pair d o k (spinState q) (spinState r) := by
    refine ⟨hqc, hrc, ?_⟩
    rw [← hA]
    rcases hr with rfl | rfl
    exacts [fun _ _ => rfl, hagree]
  have hbE : d.b * (C * d.b ^ P * (Compact.neighbourhood {o} k).card) ≤ E₀ := by
    have hb0 : 0 ≤ d.b := by linarith
    have hbT : d.b ≤ H + B := hbH
    have hcard : (Compact.neighbourhood {o} k).card ≤ (2 * k + 1) ^ 2 := by
      have h := HistLog.card_neighbourhood_le ({o} : Finset (Site R R)) k
      rwa [Finset.card_singleton, one_mul] at h
    rw [hE₀]
    refine mul_le_mul hbT (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb0 hbT P) hC0) (Nat.cast_le.2 hcard) (Nat.cast_nonneg _)
      (by positivity)) (by positivity) hT
  have hsm := hsmall (spinState q) hqc
  have hsm' := hsmall (spinState r) hrc
  rw [hA', hρ] at hsm hsm'
  obtain ⟨h, hhm, hhb, hlaw, hdel⟩ := common_density hn hR hC hc₀ hcP hprop hsmooth hinc hα.le
    pair hbE hsm hsm'
  rw [← hρ, ← hA'] at hlaw
  rw [← hM] at hhb
  rw [← hM, ← hρ, ← hK] at hdel
  obtain ⟨hπ, hπae⟩ := ((norm ∅ MeasurableSet.empty).2.2.2.2.2 _ hrc).2.2
  refine ⟨?_, fun f hf hfb => ?_⟩
  · rw [hlaw]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, ← setLIntegral_const]
    refine lintegral_mono fun γ => ENNReal.ofReal_le_ofReal ((hhb γ).2.trans ?_)
    have : 0 ≤ 4 * (K ^ 2 * Bm * Ks) := by positivity
    linarith
  -- the bias
  have hF : Measurable fun γ : d.Collection => f (restored d r γ) := by
    have hu : Measurable fun γ : d.Collection => Collection.undo γ (spinState r) :=
      (HistorySiteOmission.measurable_collection_undo hprop.normalized).comp
        (measurable_const.prodMk measurable_id)
    exact hf.comp (measurable_fst.comp hu)
  have hFb : boundedTest fun γ : d.Collection => f (restored d r γ) := by
    obtain ⟨Kf, hKf, h⟩ := hfb
    exact ⟨Kf, hKf, fun γ => h _⟩
  have hhc : Measurable fun γ => (h γ : ℂ) := Complex.continuous_ofReal.measurable.comp hhm
  have hhcb : boundedTest fun γ => (h γ : ℂ) :=
    ⟨M, hM0.le, fun γ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hhb γ).1]
      exact (hhb γ).2⟩
  have huα : u ≤ α / 16 := huM.trans ((min_le_left _ _).trans (by linarith))
  have hcov := hCov R hR _ _ _ d hbc' hprop hsmooth hinc ∅ MeasurableSet.empty _ hrc _ _ hF hFb
    hhc hhcb o u hu.le huα
  have hform : d.form ∅ (spinState r) (fun g => (spatialWeight d o u g)⁻¹)
      (fun γ => (h γ : ℂ)) ≤ K ^ 2 * Bm * Ks := by
    refine (inverseForm_le hprop ∅ (spinState r) hπae hu.le
      (huM.trans ((min_le_left _ _).trans (by linarith))) (huM.trans (min_le_right _ _)) o h hdel
      (hmom _ hrc)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [SquareTorus.siteDist_comm o]
    exact hsum R o
  have hprobκ : IsProbabilityMeasure
      ((d.π ∅ (spinState r)).withDensity fun γ => ENNReal.ofReal (h γ)) :=
    hlaw ▸ (hdata _ hqc).2.2.1
  rw [hlaw, mean_sub_eq_cov _ hhm (fun γ => (hhb γ).1) (fun γ => (hhb γ).2) hF hFb]
  have hR0 : 0 ≤ finalRemovalAt d f u o r := by
    change 0 ≤ d.form ∅ (spinState r) (spatialWeight d o u) fun γ => f (restored d r γ)
    rw [form_eq]
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    rcases γ j with a | g
    exacts [le_rfl, (Real.exp_pos _).le]
  have hrem : d.form ∅ (spinState r) (spatialWeight d o u) (fun γ => f (restored d r γ)) =
      finalRemovalAt d f u o r := rfl
  rw [hrem] at hcov
  refine hcov.trans ?_
  refine (mul_le_mul_of_nonneg_left hform (mul_nonneg (by norm_num) hR0)).trans ?_
  have h1 := mul_nonneg hM0.le hR0
  linear_combination h1

end SigmaModel
