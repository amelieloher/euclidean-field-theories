module

public import SigmaModel.Proofs.Hist.ObservationTests.Domains
public import SigmaModel.Proofs.Hist.ObservationTests.Counts

/-!
# `HistoryObservationTests` (P2:L1156-1166, L1760, L1809-1815, L1876-1878)

The facts about the literal data of an observation whose rules are a family of
p.cpt.moves: the fields `StepTestFields`, the support of the input and `ObservationStep`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist Filter Set
open SigmaModel.CompactPass SigmaModel.CompactLaws SigmaModel.LiftFlatScore
open scoped Topology

namespace SigmaModel.HistObsTests

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {t : Tests} {cm : PassProfile (1 / 4) (1 / 2)}

/-- The cutoffs are local in the blocks of their patches. -/
theorem obsCutoff_local (z : g.X ⊕ g.Y) (r r' : State g.X g.Y n)
    (h : ∀ w, Sum.elim g.index id w ∈ obsPatch g t.rcut z → joinState r w = joinState r' w) :
    obsCutoff g φ t cm z r = obsCutoff g φ t cm z r' := by
  cases z with
  | inl x =>
    have hq : ∀ y ∈ ball x (t.rcut + 1), r.1 y = r'.1 y := fun y hy =>
      h (.inl y) (Finset.mem_image_of_mem _ hy)
    change t.χ r.1 x = t.χ r'.1 x
    unfold Tests.χ Tests.Ezero
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · obtain ⟨h1, h2⟩ := dist_to_bond_ends he
      have hc : chord r.1 e = chord r'.1 e := by
        rw [chord, chord, hq _ (ball_of_dist h1), hq _ (ball_of_dist h2)]
      rw [hc]
    · rfl
  | inr Y =>
    have hV : r.2 Y = r'.2 Y := h (.inr Y) (Finset.mem_singleton_self Y)
    have hm : g.mean φ r.1 Y = g.mean φ r'.1 Y :=
      mean_agree φ Y _ _ fun x hx => h (.inl x) (Finset.mem_singleton.mpr hx)
    simp only [obsCutoff, Grid.noiseChord, hm, hV]

/-- At a constant configuration all cutoffs are one. -/
theorem obsCutoff_const (s : Setup n g φ t) (u : Sph n) (z : g.X ⊕ g.Y) :
    obsCutoff g φ t cm z (fun _ => u, fun _ => u) = 1 := by
  have hv := s.guards.1
  have hν : 0 < t.ν₀ := hv.2.2.2.2.2.2.1
  cases z with
  | inl x =>
    have h0 : t.Ezero (fun _ : g.X => u) x = 0 := by
      unfold Tests.Ezero
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs <;> simp [chord, Real.zero_rpow (by norm_num [Compact.p] : Compact.p ≠ 0)]
    change t.χ (fun _ => u) x = 1
    rw [Tests.χ, h0, zero_div]
    exact t.cut.one 0 zero_le_one
  | inr Y =>
    have hm : g.mean φ (fun _ => u) Y = (u : Amb n) := by
      rw [Grid.mean, ← Finset.sum_smul, CompactMargins.Q_sum g s.legal s.ten s.bump, one_smul]
    have hu : ‖(u : Amb n)‖ = 1 := by simp
    have h1 : cm.f (1 - ‖(u : Amb n)‖) = 1 := cm.one _ (by rw [hu]; norm_num)
    have h2 : g.noiseChord φ (fun _ => u) (fun _ => u) Y = 0 := by
      rw [Grid.noiseChord, hm, hat, hu, inv_one, one_smul, sub_self, norm_zero]
    simp only [obsCutoff, hm, h1, h2, t.noiseCut.one 0 hν.le]
    simp [extendPass]

/-- The input weight is integrable and has a positive integral. -/
theorem normalizer (s : Setup n g φ t) (U : Config g.X n → ℝ)
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart t.τ)))
    (b : ℝ) (e : State g.X g.Y n → ℝ)
    (hin : ∀ r : State g.X g.Y n, r.1 ∈ chart t.τ → e r = g.Aincoming φ t U r)
    (hout : ∀ r : State g.X g.Y n, r.1 ∉ chart t.τ → e r = 0)
    (W : State g.X g.Y n → ℝ)
    (hW : W = {r | r.1 ∈ chart t.τ}.indicator fun r =>
      Real.exp (-b * e r) * ∏ z, obsCutoff g φ t cm z r) :
    Integrable W ((productUnif g.X n).prod (productUnif g.Y n)) ∧
      0 < ∫ r, W r ∂(productUnif g.X n).prod (productUnif g.Y n) := by
  have hv := s.guards.1
  have hτ : 0 < t.τ := hv.2.2.2.2.1
  have hn : 0 < n := by have := s.three; omega
  let := isProbabilityMeasure_sphUnif (n := n) (by have := s.three; omega)
  let := ReflectionNeighbour.sphUnif_openPos (n := n) hn
  have hX : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
  have hY : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  have hXo : (productUnif g.X n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hYo : (productUnif g.Y n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hchart : IsOpen {r : State g.X g.Y n | r.1 ∈ chart t.τ} :=
    (isOpen_chart t.τ).preimage continuous_fst
  have hcont (z : g.X ⊕ g.Y) := obsCutoff_continuous (n := n) (φ := φ) (cm := cm) hv z
  have hmeas : Measurable W := by
    rw [hW]
    refine Measurable.indicator ?_ hchart.measurableSet
    exact ((measurable_energy U hU e hin hout).const_mul (-b)).exp.mul
      (Finset.measurable_prod _ fun z _ => (hcont z).measurable)
  have hnonneg : ∀ r, 0 ≤ W r := by
    intro r
    rw [hW]
    refine indicator_nonneg (fun r _ => ?_) r
    exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun z _ => (obsCutoff_bounds z r).1)
  obtain ⟨M, hM⟩ := (isClosed_inputSet (n := n) (g := g) (φ := φ)
      (t := t)).isCompact.exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_energy U hU e hin s).const_smul (-b)))
  have hbound : ∀ r, ‖W r‖ ≤ max M 0 := by
    intro r
    rw [Real.norm_of_nonneg (hnonneg r), hW]
    by_cases hr : r.1 ∈ chart t.τ
    · rw [indicator_of_mem (by exact hr)]
      by_cases hc : ∀ z, obsCutoff g φ t cm z r ≠ 0
      · have h := hM r (s.mem_inputSet hr hc)
        rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, Pi.smul_apply,
          smul_eq_mul] at h
        refine le_trans ?_ (h.trans (le_max_left M 0))
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (Finset.prod_le_one₀ (fun z _ => (obsCutoff_bounds z r).1)
            fun z _ => (obsCutoff_bounds z r).2)
      · obtain ⟨z, hz⟩ := not_forall.mp hc
        rw [Finset.prod_eq_zero (Finset.mem_univ z) (not_not.mp hz), mul_zero]
        exact le_max_right _ _
    · rw [indicator_of_notMem (by exact hr)]
      exact le_max_right _ _
  have hint : Integrable W ((productUnif g.X n).prod (productUnif g.Y n)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall hbound)
  refine ⟨hint, (integral_pos_iff_support_of_nonneg hnonneg hint).mpr ?_⟩
  let O : Set (State g.X g.Y n) :=
    {r | r.1 ∈ chart t.τ} ∩ ⋂ z, {r | 0 < obsCutoff g φ t cm z r}
  have hO : IsOpen O :=
    hchart.inter (isOpen_iInter_of_finite fun z => isOpen_lt continuous_const (hcont z))
  have hne : O.Nonempty := by
    obtain ⟨u⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
    refine ⟨(fun _ => u, fun _ => u), fun a => by simpa [chord] using hτ,
      mem_iInter.mpr fun z => ?_⟩
    rw [mem_ofPred_eq, obsCutoff_const s u z]
    exact one_pos
  refine (hO.measure_pos _ hne).trans_le (measure_mono fun r hr => ?_)
  rw [Function.mem_support, hW, indicator_of_mem (by exact hr.1)]
  exact (mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun z _ => mem_iInter.mp hr.2 z)).ne'

/-- The output domain is measurable: the centres are continuous on the coarse chart, which
contains all outputs of small truncated energy. -/
theorem measurableSet_output (hτ : 0 < t.τ) (h8 : 8 * t.T < t.τ ^ Compact.p) {j : ℕ}
    (S : Config g.Y n → Config g.X n) (hS : g.LocalCentres t.τ j S) :
    MeasurableSet {r : State g.X g.Y n | Ecut t.rate r.2 < 8 * t.T ∧
      ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ} := by
  classical
  let O : Set (Config g.Y n) := {V | Ecut t.rate V < 8 * t.T}
  have hO : MeasurableSet O := (isOpen_ecut_lt _ _).measurableSet
  have hsub : O ⊆ chart (4 * t.τ) := fun V hV e =>
    (chart_of_ecut hτ h8 hV e).trans_le (by linarith)
  have hcont (x : g.X) : ContinuousOn (fun V => (S V x : Amb n)) O := by
    have hc : Continuous (fun V : Config g.Y n => fun y => (V y : Amb n)) :=
      continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
    refine ((hS.2.2 x).continuousOn.comp hc.continuousOn fun V hV =>
      CompactLocalCentres.ambientChart_coe _ V (hsub hV)).congr fun V _ => ?_
    rw [Function.comp_apply, CompactLocalCentres.normalizedExtension_coe]
  have hm (x : g.X) : Measurable (fun V => if V ∈ O then (S V x : Amb n) else 0) :=
    (hcont x).measurable_piecewise continuousOn_const hO
  have hq (x : g.X) : Measurable (fun r : State g.X g.Y n => (r.1 x : Amb n)) :=
    (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)).measurable
  have he : {r : State g.X g.Y n | Ecut t.rate r.2 < 8 * t.T ∧
        ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ} =
      Prod.snd ⁻¹' O ∩ ⋂ x, {r : State g.X g.Y n |
        ‖(r.1 x : Amb n) - (if r.2 ∈ O then (S r.2 x : Amb n) else 0)‖ ≤ 2 * t.σ} := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, residualChord]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : r.2 ∈ O := h1
      exact ⟨h1', fun x => by rw [ite_eq_left h1']; exact h2 x⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x => ?_⟩
      have h := h2 x
      rwa [ite_eq_left h1] at h
  rw [he]
  refine (measurable_snd hO).inter (MeasurableSet.iInter fun x => ?_)
  exact measurableSet_le ((hq x).sub ((hm x).comp measurable_snd)).norm measurable_const

theorem measurableSet_running :
    MeasurableSet (g.running (n := n) φ t) := by
  have hE : Measurable (fun r : State g.X g.Y n => Ecut t.rate r.1) :=
    Measurable.iSup fun x =>
      ((continuous_weightedEnergy t.rate x).comp continuous_fst).measurable
  have he : g.running (n := n) φ t = {r | Ecut t.rate r.1 ≤ 6 * t.T} ∩
      ⋂ Y, {r | g.noiseChord φ r.1 r.2 Y ≤ 2 * t.ν₀} := by
    ext r
    simp [Grid.running]
  rw [he]
  exact (measurableSet_le hE measurable_const).inter
    (MeasurableSet.iInter fun Y => measurableSet_le (measurable_noiseChord Y) measurable_const)

end SigmaModel.HistObsTests

namespace SigmaModel

open HistObsTests

theorem HistoryObservationTests.proof : HistoryObservationTests.Stmt := by
  intro n hn φ hφ t ht cτ cm L hL B c₀ cpath cnoise k N _ _ _
  obtain ⟨J, hJ, hjets⟩ := uniform_cutoff_jets n t ht cm
  let K₁ : ℕ := 4 * (L + 1) ^ 2 + 6
  let K₂ : ℕ := (L + 1) ^ 2 + 1
  let K₃ : ℕ := (2 * k + 1) ^ 2 * (L + 1) ^ 2 * (2 * (t.rcut + 1) + 1) ^ 2 + (2 * k + 1) ^ 2
  let C : ℝ := J + (K₁ + K₂ + K₃ : ℕ)
  have hJC : J ≤ C := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hKC (m : ℕ) (hm : m ≤ K₁ + K₂ + K₃) : (m : ℝ) ≤ C :=
    le_add_of_nonneg_of_le (zero_le_one.trans hJ) (by exact_mod_cast hm)
  refine ⟨C, hJ.trans hJC, ?_⟩
  intro b _ D _ a hlegal haL hg₁ hg₂ hU hcen hmarg θ _ rules hG _ E budget cap d
  have s : Setup n a.g φ t := ⟨hn, hlegal, haL ▸ hL, hφ, hg₁, hmarg.1⟩
  have hv : t.Valid := ht
  have hτ : 0 < t.τ := hv.2.2.2.2.1
  have hT : 0 < t.T := hv.2.2.2.2.2.2.2.1
  have hν : 0 < t.ν₀ := hv.2.2.2.2.2.2.1
  have hσ : 0 < t.σ := hv.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 * t.T < t.τ ^ Compact.p := hg₁.2.1
  obtain ⟨hfam, hpass, -, -⟩ := hG
  have hin : ∀ r : State a.g.X a.g.Y n, r.1 ∈ chart t.τ →
      d.energy r = a.g.Aincoming φ t a.I.U r := fun r hr => ite_eq_left hr
  have hout : ∀ r : State a.g.X a.g.Y n, r.1 ∉ chart t.τ → d.energy r = 0 :=
    fun r hr => ite_eq_right hr
  have hcut : ∀ z, d.cutoff z = obsCutoff a.g φ t cm z := fun z => by cases z <;> rfl
  have hpatch : ∀ z, d.cutoffPatch z = obsPatch a.g t.rcut z := fun z => by cases z <;> rfl
  have hread : ∀ z (w : (a.g.X ⊕ a.g.Y) → Amb n) (hw : ∀ i, w i ≠ 0),
      d.cutoff z (splitState fun i => unitSpin (w i) (hw i)) = ambCutoff a.g φ t cm z w :=
    fun z w hw => by rw [hcut]; exact obsCutoff_read z w hw
  have hW : d.inWeight = {r : State a.g.X a.g.Y n | r.1 ∈ chart t.τ}.indicator fun r =>
      Real.exp (-b * d.energy r) * ∏ z, obsCutoff a.g φ t cm z r := by
    funext r
    by_cases hr : r.1 ∈ chart t.τ
    · rw [indicator_of_mem (by exact hr), StepData.inWeight,
        ite_eq_left (show r ∈ d.chart from hr)]
      simp only [hcut]
      rfl
    · rw [indicator_of_notMem (by exact hr), StepData.inWeight,
        ite_eq_right (show r ∉ d.chart from hr)]
  have hsupp : d.inputSupport ⊆ inputSet a.g φ t := by
    refine closure_minimal (fun r hr => ?_) isClosed_inputSet
    rw [mem_ofPred_eq, hW] at hr
    have hc : r.1 ∈ chart t.τ := by
      by_contra h
      rw [indicator_of_notMem (by exact h)] at hr
      exact lt_irrefl _ hr
    rw [indicator_of_mem (by exact hc)] at hr
    refine s.mem_inputSet (cm := cm) hc fun z hz => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ z) hz, mul_zero] at hr
    exact lt_irrefl _ hr
  have hinput : d.inputSupport ⊆
      {r | Ecut t.rate r.1 ≤ 3 * t.T ∧ ∀ Y, a.g.noiseChord φ r.1 r.2 Y ≤ 2 * t.ν₀} :=
    fun r hr => ⟨ecut_of_mem_inputSet (hsupp hr), (hsupp hr).2.2⟩
  have hrun : d.running ⊆ d.chart := fun r hr =>
    chart_of_ecut hτ h8 (lt_of_le_of_lt hr.1 (by linarith))
  have hcoarse (V : Config a.g.Y n) (hV : Ecut t.rate V < 8 * t.T) : V ∈ chart t.τ :=
    chart_of_ecut hτ h8 hV
  have houtput : ∀ r ∈ d.output, r.1 ∈ chart t.τ ∧ Ecut t.rate r.1 < t.T / 2 ∧
      ∀ Y, a.g.noiseChord φ r.1 r.2 Y < t.ν₀ / 2 := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hmarg.2 r.2 (hcoarse _ hr.1) r.1 hr.2
    exact ⟨fun e => (h1 e).trans_le (by linarith), h3 hr.1.le⟩
  have hsub : ∀ r ∈ d.output, r ∈ d.running := fun r hr =>
    ⟨by linarith [(houtput r hr).2.1], fun Y => by linarith [(houtput r hr).2.2 Y]⟩
  have hnorm := normalizer (cm := cm) s a.I.U hU b d.energy hin hout d.inWeight hW
  refine ⟨?_, hinput, ?_⟩
  · exact
    { domains := ⟨(isOpen_chart t.τ).preimage continuous_fst, measurableSet_running,
        measurableSet_output hτ h8 a.S hcen,
        fun r hr => ⟨(hinput hr).1.trans (by linarith), (hinput hr).2⟩, hrun,
        fun r hr => (houtput r hr).1⟩
      energy := ⟨measurable_energy a.I.U hU d.energy hin hout,
        smoothOn_energy a.I.U hU d.energy hin s⟩
      normalizer := hnorm
      outputCutoffs := fun r hr z => by
        obtain ⟨h1, h2, h3⟩ := houtput r hr
        rw [hcut]
        cases z with
        | inl x => exact cut_eq_one hg₁ h2 x
        | inr Y =>
          rw [noiseCutoff_of_mean (s.mean r.1 h1 Y)]
          exact t.noiseCut.one _ (by linarith [h3 Y])
      passOutput := fun r hr hp => by
        have hpos (j : a.g.TestLabel) :
            0 < a.A.pass φ t b θ r.1 r.2 (a.S r.2) j :=
          (hp j).trans_eq (hpass j r hr)
        refine ⟨?_, fun x => ?_⟩
        · have hχ : ∀ Y, t.χ r.2 Y ≠ 0 := fun Y =>
            (show 0 < t.χ r.2 Y from hpos (Sum.inr (Sum.inr (Sum.inl Y)))).ne'
          exact (ecut_le_of_cut hg₂ hχ).trans_lt (by linarith)
        · have h : 0 < t.ξ (residualChord r.1 (a.S r.2) x) :=
            hpos (Sum.inr (Sum.inr (Sum.inr x)))
          unfold Tests.ξ at h
          split_ifs at h with hlt
          · nlinarith
          · exact (lt_irrefl _ h).elim
      labelsAt := fun x => by
        refine le_trans ?_ (hKC K₁ (by omega))
        refine Nat.cast_le.mpr ((Finset.card_le_card fun j hj => ?_).trans
          ((card_labels a.g hlegal x).trans_eq (by rw [haL])))
        have h : (rules j).centre = a.g.testCentre j := (hfam.2.1 j).2.2.2.2.2.2.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h.symm.trans (Finset.mem_filter.mp hj).2⟩
      blockSize := fun x => by
        refine le_trans ?_ (hKC K₂ (by omega))
        exact Nat.cast_le.mpr ((card_blockSize a.g hlegal x).trans_eq (by rw [haL]))
      fineCutoff := fun _ _ _ _ => rfl
      cutoffCount := fun j => by
        refine le_trans ?_ (hKC K₃ (by omega))
        have hm : (rules j).moving.card ≤ (2 * k + 1) ^ 2 :=
          (Finset.card_le_card (hfam.2.1 j).2.2.2.2.2.2.2.2.1).trans (ball_card _ _)
        have h := card_cutoffs a.g hlegal t.rcut (rules j).moving
        rw [haL] at h
        simp only [hpatch]
        refine Nat.cast_le.mpr (h.trans ?_)
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)) hm
      cutoffLocal := fun z r r' h => by
        rw [hcut]
        rw [hpatch] at h
        exact obsCutoff_local z r r' h
      cutoff := fun z => by
        rw [hcut]
        exact ⟨(obsCutoff_continuous hv z).measurable, obsCutoff_smoothOn hv z,
          obsCutoff_bounds z⟩
      cutoffCentre := fun z => by
        rw [hpatch]
        cases z with
        | inl x =>
          exact Finset.mem_image_of_mem _ (ball_of_dist (by simp [siteDist]))
        | inr Y => exact Finset.mem_singleton_self _
      cutoffJets := fun m I v r _ h9 hvn z => by
        have hunit : ∀ i, ‖(joinState r i : Amb n)‖ = 1 := fun _ => by simp
        obtain ⟨hf, hc⟩ := hjets a.g φ hlegal s.ten hφ _ hunit
        refine (abs_jointJet_le _ _ (hread z) r I v hvn ?_).trans hJC
        cases z with
        | inl x => exact (hf x).norm_le m h9
        | inr Y => exact (hc Y).norm_le m h9
      cutoffOrders := fun m => by
        have h (z : a.g.X ⊕ a.g.Y) := jointJet_bounded _ _ (hread z)
          (fun w hw => ambCutoff_smooth hv z w hw) m
        choose K hK hb using h
        refine ⟨1 + ∑ z, K z, add_pos_of_pos_of_nonneg one_pos
          (Finset.sum_nonneg fun z _ => (hK z).le), fun I v r hvn z => ?_⟩
        refine (hb z I v r hvn).trans (le_add_of_nonneg_of_le zero_le_one ?_)
        exact Finset.single_le_sum (fun z _ => (hK z).le) (Finset.mem_univ z) }
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hin,
      fun q hq Y => lt_trans (by norm_num) (s.mean q hq Y), fun _ _ _ => rfl,
      fun y r hr => ?_, hsub, fun V hV q hq => ?_, fun j r hr => hpass j r hr⟩
    · rw [hcut]
      exact noiseCutoff_of_mean (s.mean r.1 hr y)
    · obtain ⟨h1, h2, -⟩ := hmarg.2 V hV q hq
      exact ⟨h1, h2⟩

end SigmaModel
