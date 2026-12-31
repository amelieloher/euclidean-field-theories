module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.GapIntegrand
public import KPZ.Proofs.SHF.Polymer.FixedGaps
public import KPZ.Proofs.SHF.TheoremE.JointPieces
import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Polymer.PiecesMean
import KPZ.Proofs.SHF.Polymer.Chain
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Theorem E(a), Step 1: Lemma 7.1 jointly for several time vectors

Source: `paper-shf/sections/07-polymer.tex:35-45` (Lemma 7.1 and its proof) and `07:47-51`
(Step 1 of Theorem E(a)).

`fddTendsto_gapIntegral` (`Polymer/FixedGaps.lean`) gives the joint convergence in law of the gap
integrals `N^ς(ψ)` for a fixed vector of times `t`. Step 1 of Theorem E(a) uses them jointly with
the kernel `K^1_{0,T}(0,0)`, which is the gap integral for the one interval `[1, T-1]`
(`KernelPiece.lean`). This file repeats the proof of `fddTendsto_gapIntegral` for the index
`GapIndex = Σ m, Σ t, GapTest t` (any number of intervals, any strictly increasing times), with the
joint convergence of the products of pieces of `JointPieces.lean`. The private helpers of
`FixedGaps.lean` are copied, not moved.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof

section Fatou

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E]
  {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ωk k → E} {Y : Ω' → E}

/-- **Fatou under convergence in law**, for a continuous `f ≥ 0` (a copy of the private lemma of
`Polymer/CM1/Limit.lean`). -/
public theorem lintegral_le_liminf_of_tendsto' (h : TendstoInDistribution X atTop Y Pk Q)
    {f : E → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂Q ≤
      liminf (fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂Pk k) atTop := by
  have hmY := h.aemeasurable_limit
  have hmX := h.forall_aemeasurable
  have hfm : Measurable fun g => ENNReal.ofReal (f g) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Y) (μs := fun k => (Pk k).map (X k)) hf hf0 (fun G hG => by
      rw [Measure.map_apply_of_aemeasurable hmY hG.measurableSet]
      simp_rw [Measure.map_apply_of_aemeasurable (hmX _) hG.measurableSet]
      exact KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h hG)
  rw [lintegral_map' hfm.aemeasurable hmY] at key
  simpa only [lintegral_map' hfm.aemeasurable (hmX _)] using key

end Fatou

theorem ofReal_max_zero' (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- `ofReal (∫ f) ≤ ∫ ofReal f` for every `f`. -/
theorem ofReal_integral_le' {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : 0 ≤ f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

variable {η : Mollifier} {N : NoiseSequence} {d v : ℕ → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} {m : ℕ}

/-- The test `(I, g)` of `ProductLaw.lean`. -/
noncomputable abbrev jt' (I : Fin (m + 1) → TimeInterval)
    (g : (Fin (m + 1) → Plane × Plane) → ℝ) (hg : Continuous g ∧ HasCompactSupport g) :
    PiecesTest (m + 1) :=
  (I, ⟨g, hg⟩)

/-- **The limit has a finite chain integral**: for a limit in law `Z` of the mollified flows,
almost surely `∫ chainWeight d(⊗_i Z_{I_i}) < ∞` (Fatou under convergence in law, from the mean
of the prelimit). -/
theorem ae_lintegral_chain_lt_top' (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 ≤ v k)
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (d k) (v k) (N.ξ k)) P Z)
    (hZ : IsRandomFlow Z) {I : Fin (m + 1) → TimeInterval} (hI : DisjointIntervals I)
    {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς) :
    ∀ᵐ ω ∂P, ∫⁻ z, chainWeight m b b ς 0 0 z ∂(piecesMeasure Z I ω) < ⊤ := by
  have hA := fddTendsto_piecesIntegral (r := m + 1) hconv hZ.locallyFinite
    (fun k s t hst => LimitPointsProof.ae_locallyFinite (hd k) (hv k) (N.white k).toIsWhiteNoise
      hst)
  set C := ∫⁻ z, chainWeight m b b ς 0 0 z
    ∂(Measure.pi fun i => heatMeasure ((I i).1.2 - (I i).1.1))
    with hCdef
  have hC : C ≠ ⊤ := by
    rw [hCdef, lintegral_chainWeight m _ (fun i => sub_pos.2 (I i).2) hb hb hς]
    exact ENNReal.ofReal_ne_top
  have hchm := measurable_chainWeight m b b ς 0 0
  -- The truncated chains `G R = chainR · cut R`.
  let G : ℕ → (Fin (m + 1) → Plane × Plane) → ℝ := fun R z => chainR b ς z * cut (R : ℝ) z
  have hG : ∀ R, Continuous (G R) ∧ HasCompactSupport (G R) := fun R =>
    ⟨(continuous_chainR b ς).mul (continuous_cut _).1, (continuous_cut _).2.mul_left⟩
  have hG0 : ∀ R z, 0 ≤ G R z := fun R z => mul_nonneg (chainR_nonneg hb hς z) (cut_mem _ z).1
  have hGle : ∀ R z, ENNReal.ofReal (G R z) ≤ chainWeight m b b ς 0 0 z := fun R z => by
    rw [← ofReal_chainR hb hς]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (chainR_nonneg hb hς z) (cut_mem _ z).2)
  have hlaw : ∀ R, TendstoInDistribution (fun k ω => piecesIntegral
      (kernelFlow η (d k) (v k) (N.ξ k)) (jt' I (G R) (hG R)) ω) atTop
      (fun ω => piecesIntegral Z (jt' I (G R) (hG R)) ω) N.P P := fun R =>
    (hA 1 fun _ => jt' I (G R) (hG R)).continuous_comp (g := fun x : Fin 1 → ℝ => x 0)
      (continuous_apply 0)
  -- The means of the truncated limit integrals are at most `C`.
  have hbound : ∀ R, ∫⁻ ω, ENNReal.ofReal (piecesIntegral Z (jt' I (G R) (hG R)) ω) ∂P ≤ C := by
    intro R
    have h1 := lintegral_le_liminf_of_tendsto' (hlaw R) (f := fun x => max x 0)
      (continuous_id.max continuous_const) (fun x => le_max_right x 0)
    simp only [ofReal_max_zero'] at h1
    refine h1.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [hCdef, ← lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k) hI hchm]
    refine lintegral_mono fun ω => (ofReal_integral_le' (hG0 R)).trans ?_
    exact lintegral_mono fun z => hGle R z
  -- Fatou in the cut-off and in the sample point.
  have hpt : ∀ ω, ∫⁻ z, chainWeight m b b ς 0 0 z ∂(piecesMeasure Z I ω) ≤
      liminf (fun R : ℕ => ENNReal.ofReal (piecesIntegral Z (jt' I (G R) (hG R)) ω)) atTop := by
    intro ω
    have : ∀ i, IsLocallyFiniteMeasure (Z (I i).1.1 (I i).1.2 ω) := fun i =>
      hZ.locallyFinite _ _ (I i).2 ω
    have : IsFiniteMeasureOnCompacts (piecesMeasure Z I ω) := by
      unfold piecesMeasure
      exact @Measure.pi.isFiniteMeasureOnCompacts _ _ _ _ _ _ (fun _ => inferInstance)
        (fun _ => inferInstance)
    have he : ∀ R : ℕ, ENNReal.ofReal (piecesIntegral Z (jt' I (G R) (hG R)) ω) =
        ∫⁻ z, ENNReal.ofReal (G R z) ∂(piecesMeasure Z I ω) :=
      fun R => ofReal_integral_eq_lintegral_ofReal
        ((hG R).1.integrable_of_hasCompactSupport (hG R).2) (Eventually.of_forall (hG0 R))
    simp_rw [he]
    refine le_trans (lintegral_mono fun z => le_of_eq ?_) (lintegral_liminf_le' fun R =>
      (ENNReal.measurable_ofReal.comp (hG R).1.measurable).aemeasurable)
    refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [eventually_cut_eq_one z] with R hR
    simp only [G, hR, mul_one, ofReal_chainR hb hς]
  have hmeas : ∀ R : ℕ, AEMeasurable
      (fun ω => ENNReal.ofReal (piecesIntegral Z (jt' I (G R) (hG R)) ω)) P := fun R =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hlaw R).aemeasurable_limit
  have hL : ∫⁻ ω, liminf (fun R : ℕ => ENNReal.ofReal
      (piecesIntegral Z (jt' I (G R) (hG R)) ω)) atTop ∂P ≤ C :=
    (lintegral_liminf_le' hmeas).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hmeas) (ne_top_of_le_ne_top hC hL)]
    with ω hω
  exact (hpt ω).trans_lt hω


/-- The indices of Lemma 7.1 for all numbers of intervals and all times at once: `m`, strictly
increasing times `t_0 < … < t_{m+1}`, a gap `0 < ς <` every gap of `t`, and a bounded continuous
`ψ`. -/
public abbrev GapIndex := Σ m : ℕ, Σ t : {t : Fin (m + 2) → ℝ // StrictMono t}, GapTest t.1

/-- `N^ς(ψ)` at the index `j`. -/
@[expose] public noncomputable def gapIntegralSigma {Ω₀ : Type*} (Z₀ : Flow Ω₀) (b : ℝ)
    (j : GapIndex) (ω : Ω₀) : ℝ :=
  gapIntegral Z₀ b j.2.2.1.1 j.2.1.1 j.2.2.2 ω

/-- The intervals of the pieces at the index `j`. -/
noncomputable abbrev idxIntervals (j : GapIndex) : Fin (j.1 + 1) → TimeInterval :=
  gapIntervals j.2.2.1.1 j.2.1.1 j.2.2.1.2.2 j.2.2.1.2.1

/-- **Lemma 7.1, jointly for all numbers of intervals, all times, all gaps and all bounded
continuous `ψ`**, for any smoothing time `b > 0` (the proof of `fddTendsto_gapIntegral`, with
`fddTendsto_piecesIntegralSigma`). -/
public theorem fddTendsto_gapIntegralSigma (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 ≤ v k)
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (d k) (v k) (N.ξ k)) P Z)
    (hZ : IsRandomFlow Z) {b : ℝ} (hb : 0 < b) :
    FddTendsto N.P
      (fun k j ω => gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) b j ω) P
      (fun j ω => gapIntegralSigma Z b j ω) := by
  have hI : ∀ j : GapIndex, DisjointIntervals (idxIntervals j) := fun j =>
    disjoint_gapIntervals j.2.2.1.1 j.2.1.1 j.2.2.1.2.2 j.2.2.1.2.1 j.2.1.2
  have hA := fddTendsto_piecesIntegralSigma hconv hZ.locallyFinite
    (fun k s t hst => LimitPointsProof.ae_locallyFinite (hd k) (hv k) (N.white k).toIsWhiteNoise
      hst)
  have hchm : ∀ j : GapIndex, Measurable (chainWeight j.1 b b j.2.2.1.1 0 0) := fun j =>
    measurable_chainWeight j.1 b b _ 0 0
  have hC : ∀ j : GapIndex, ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z
      ∂(Measure.pi fun i => heatMeasure ((idxIntervals j i).1.2 - (idxIntervals j i).1.1)) ≠ ⊤ := by
    intro j
    rw [lintegral_chainWeight j.1 _ (fun i => sub_pos.2 (idxIntervals j i).2) hb hb j.2.2.1.2.1]
    exact ENNReal.ofReal_ne_top
  have hfinZ := fun j : GapIndex =>
    ae_lintegral_chain_lt_top' hd hv hconv hZ (hI j) hb j.2.2.1.2.1
  have hfink : ∀ (j : GapIndex) k, ∀ᵐ ω ∂N.P k, ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z
      ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (idxIntervals j) ω) < ⊤ := fun j k =>
    ae_lt_top' (aemeasurable_lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k)
      (hchm j))
      (by rw [lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k) (hI j) (hchm j)]
          exact hC j)
  let F : (j : GapIndex) → ℕ → (Fin (j.1 + 1) → Plane × Plane) → ℝ :=
    fun j R z => gapIntegrand b j.2.2.1.1 j.2.2.2 z * cut (R : ℝ) z
  have hF : ∀ j R, Continuous (F j R) ∧ HasCompactSupport (F j R) := fun j R =>
    ⟨(continuous_gapIntegrand b j.2.2.1.1 j.2.2.2.continuous).mul (continuous_cut _).1,
      (continuous_cut _).2.mul_left⟩
  let jj : GapIndex → ℕ → Σ r, PiecesTest r := fun j R =>
    ⟨j.1 + 1, jt' (idxIntervals j) (F j R) (hF j R)⟩
  have aemX : ∀ R k j, AEMeasurable (fun ω => piecesIntegralSigma
      (kernelFlow η (d k) (v k) (N.ξ k)) (jj j R) ω) (N.P k) := fun R k j =>
    (measurable_pi_apply 0).comp_aemeasurable ((hA 1 fun _ => jj j R).forall_aemeasurable k)
  have aemX' : ∀ R j, AEMeasurable (fun ω => piecesIntegralSigma Z (jj j R) ω) P :=
    fun R j => (measurable_pi_apply 0).comp_aemeasurable (hA 1 fun _ => jj j R).aemeasurable_limit
  refine fddTendsto_of_approx
    (fun R k j ω => piecesIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) (jj j R) ω)
    (fun R j ω => piecesIntegralSigma Z (jj j R) ω) _ _
    (fun R => FddTendsto.comp_index hA fun j => jj j R) ?_ ?_ ?_
  · refine fddTendsto_of_ae_tendsto aemX' fun j => ?_
    filter_upwards [hfinZ j] with ω hω
    exact (gap_pathwise hb j.2.2.1.2.1 hω j.2.2.2).2.2
  · intro j δ hδ ε hε
    set E : ℕ → ℝ≥0∞ := fun R => ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z *
      ENNReal.ofReal (1 - cut R z) ∂(Measure.pi fun i =>
        heatMeasure ((idxIntervals j i).1.2 - (idxIntervals j i).1.1)) with hEdef
    have hE : Tendsto E atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence
        (μ := Measure.pi fun i => heatMeasure ((idxIntervals j i).1.2 - (idxIntervals j i).1.1))
        (F := fun (R : ℕ) z => chainWeight j.1 b b j.2.2.1.1 0 0 z *
          ENNReal.ofReal (1 - cut (R : ℝ) z))
        (f := fun _ => 0) (chainWeight j.1 b b j.2.2.1.1 0 0)
        (fun R => (hchm j).mul (ENNReal.measurable_ofReal.comp
          (measurable_const.sub (continuous_cut _).1.measurable)))
        (fun R => Eventually.of_forall fun z => by
          refine mul_le_of_le_one_right zero_le ?_
          exact ENNReal.ofReal_le_one.2 (by linarith [(cut_mem (R : ℝ) z).1]))
        (hC j) (Eventually.of_forall fun z => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_cut_eq_one z] with R hR
          rw [hR, sub_self, ENNReal.ofReal_zero, mul_zero]))
      simpa only [lintegral_zero] using h
    have hlim : Tendsto (fun R => ENNReal.ofReal ‖j.2.2.2‖ * E R / ENNReal.ofReal δ) atTop
        (𝓝 0) := by
      have h := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal ‖j.2.2.2‖) hE (Or.inr ENNReal.ofReal_ne_top))
        (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')
      simpa only [mul_zero, ENNReal.zero_div] using h
    filter_upwards [(tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hε)] with R hR
    refine Eventually.of_forall fun k => ?_
    have hAm : AEMeasurable (fun ω => ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z *
        ENNReal.ofReal (1 - cut (R : ℝ) z)
          ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (idxIntervals j) ω)) (N.P k) :=
      aemeasurable_lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k)
        ((hchm j).mul (ENNReal.measurable_ofReal.comp
          (measurable_const.sub (continuous_cut _).1.measurable)))
    calc N.P k {ω | δ ≤ |piecesIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) (jj j R) ω -
              gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) b j ω|}
        ≤ N.P k {ω | ENNReal.ofReal δ ≤ ENNReal.ofReal ‖j.2.2.2‖ *
            ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z * ENNReal.ofReal (1 - cut (R : ℝ) z)
              ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (idxIntervals j) ω)} := by
          refine measure_mono_ae ?_
          filter_upwards [hfink j k] with ω hω hmem
          exact (ENNReal.ofReal_le_ofReal hmem).trans
            ((gap_pathwise hb j.2.2.1.2.1 hω j.2.2.2).2.1 (R : ℝ))
      _ ≤ (∫⁻ ω, ENNReal.ofReal ‖j.2.2.2‖ * ∫⁻ z, chainWeight j.1 b b j.2.2.1.1 0 0 z *
            ENNReal.ofReal (1 - cut (R : ℝ) z)
              ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (idxIntervals j) ω) ∂N.P k) /
            ENNReal.ofReal δ :=
          meas_ge_le_lintegral_div (hAm.const_mul _) (ENNReal.ofReal_pos.2 hδ).ne'
            ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ‖j.2.2.2‖ * E R / ENNReal.ofReal δ := by
          rw [lintegral_const_mul'' _ hAm, lintegral_piecesMeasure_kernelFlow η (N.white k)
            (hd k) (hv k) (hI j) (g := fun z => chainWeight j.1 b b j.2.2.1.1 0 0 z *
              ENNReal.ofReal (1 - cut (R : ℝ) z)) ((hchm j).mul (ENNReal.measurable_ofReal.comp
              (measurable_const.sub (continuous_cut _).1.measurable)))]
      _ ≤ ENNReal.ofReal ε := hR.le
  · intro k j
    refine aemeasurable_of_tendsto_metrizable_ae' (fun R => aemX R k j) ?_
    filter_upwards [hfink j k] with ω hω
    exact (gap_pathwise hb j.2.2.1.2.1 hω j.2.2.2).2.2

end KPZ.SHF.TheoremEProof
