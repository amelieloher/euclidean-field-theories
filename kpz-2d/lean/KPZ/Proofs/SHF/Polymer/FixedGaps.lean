module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.GapIntegrand
import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Polymer.PiecesMean
import KPZ.Proofs.SHF.Polymer.Chain
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Lemma 7.1 of the SHF paper (fixed gaps)

Source: `paper-shf/sections/07-polymer.tex:35-37` (Lemma 7.1 `l.gaps`), proof at
`07-polymer.tex:39-45`:

"By (T.conv) the `m` random measures `𝒵_{t_0,t_1} dx dy` and `𝒵_{t_{i-1}+ς,t_i} dx dy`, `2 ≤ i ≤ m`,
converge jointly in law, for the vague topology on `ℝ⁴`, to the corresponding measures of
`Z^{θ_*}`. For each `v` they are independent, so they are independent in the limit, and the
product measure on `(ℝ⁴)^m` converges in law for the vague topology. By (e.ZP) and (e.flow.gaps),
`N^ς(ψ)` and `N^{*,ς}(ψ)` are the integrals against these product measures of the bounded
continuous function `Φ'` … So the claim holds for `Φ'h` in place of `Φ'`, for every continuous `h`
of compact support with `0 ≤ h ≤ 1`. The mean of the product measure has, for every `v` and in the
limit, the density `p_{t_1-t_0}(x_1-x_0) ∏_{i≥2} p_{t_i-t_{i-1}-ς}(x_i-x_i')`, against which
`|Φ'|` is integrable. So for every `λ > 0` there is such an `h` for which the integral of
`|Φ'|(1-h)` has a mean of at most `λ`, for every `v` and in the limit, and the claim follows by
[Billingsley, Theorem 3.2]."

The proof follows print, in the limit-point reading:
* the convergence of the product measures against `Φ'h` is `fddTendsto_piecesIntegral`
  (`ProductLaw.lean`); independence is not needed for it (the joint convergence of the pairings
  is the hypothesis `FlowTendsto`, and products of pairings converge by continuous mapping);
* the mean of the prelimit product measure is `lintegral_piecesMeasure_kernelFlow`
  (independence of the noise on disjoint time intervals); in the limit only the upper bound
  `E[∫ chain d(⊗ Z)] ≤ ∫ chain d(⊗ p)` is used, and it follows from the prelimit by Fatou under
  convergence in law (`ae_lintegral_chain_lt_top`), so `LimitMean` and `LimitIndependence` are
  not needed;
* `|Φ'| ≤ ‖ψ‖ chain` with the chain of heat kernels of `Chain.lean`, whose integral against the
  mean is finite (`lintegral_chainWeight`).
The result is proved for any `b > 0` in place of the smoothing time `1` and any sequence of
cut-offs and strengths (`fddTendsto_gapIntegral`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerProof

section Fatou

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ωk k → ℝ} {Y : Ω' → ℝ}

/-- **Fatou under convergence in law.** -/
theorem lintegral_le_liminf_of_tendsto (h : TendstoInDistribution X atTop Y Pk Q) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : 0 ≤ f) :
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

theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- `ofReal (∫ f) ≤ ∫ ofReal f` for every `f`. -/
theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : 0 ≤ f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

variable {η : Mollifier} {N : NoiseSequence} {d v : ℕ → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} {m : ℕ}

/-- The test `(I, g)` of `ProductLaw.lean`. -/
noncomputable abbrev jt (I : Fin (m + 1) → TimeInterval)
    (g : (Fin (m + 1) → Plane × Plane) → ℝ) (hg : Continuous g ∧ HasCompactSupport g) :
    PiecesTest (m + 1) :=
  (I, ⟨g, hg⟩)

/-- **The limit has a finite chain integral**: for a limit in law `Z` of the mollified flows,
almost surely `∫ chainWeight d(⊗_i Z_{I_i}) < ∞` (Fatou under convergence in law, from the mean
of the prelimit). -/
theorem ae_lintegral_chain_lt_top (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 ≤ v k)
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
      (kernelFlow η (d k) (v k) (N.ξ k)) (jt I (G R) (hG R)) ω) atTop
      (fun ω => piecesIntegral Z (jt I (G R) (hG R)) ω) N.P P := fun R =>
    (hA 1 fun _ => jt I (G R) (hG R)).continuous_comp (g := fun x : Fin 1 → ℝ => x 0)
      (continuous_apply 0)
  -- The means of the truncated limit integrals are at most `C`.
  have hbound : ∀ R, ∫⁻ ω, ENNReal.ofReal (piecesIntegral Z (jt I (G R) (hG R)) ω) ∂P ≤ C := by
    intro R
    have h1 := lintegral_le_liminf_of_tendsto (hlaw R) (f := fun x => max x 0)
      (continuous_id.max continuous_const) (fun x => le_max_right x 0)
    simp only [ofReal_max_zero] at h1
    refine h1.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [hCdef, ← lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k) hI hchm]
    refine lintegral_mono fun ω => (ofReal_integral_le (hG0 R)).trans ?_
    exact lintegral_mono fun z => hGle R z
  -- Fatou in the cut-off and in the sample point.
  have hpt : ∀ ω, ∫⁻ z, chainWeight m b b ς 0 0 z ∂(piecesMeasure Z I ω) ≤
      liminf (fun R : ℕ => ENNReal.ofReal (piecesIntegral Z (jt I (G R) (hG R)) ω)) atTop := by
    intro ω
    have : ∀ i, IsLocallyFiniteMeasure (Z (I i).1.1 (I i).1.2 ω) := fun i =>
      hZ.locallyFinite _ _ (I i).2 ω
    have : IsFiniteMeasureOnCompacts (piecesMeasure Z I ω) := by
      unfold piecesMeasure
      exact @Measure.pi.isFiniteMeasureOnCompacts _ _ _ _ _ _ (fun _ => inferInstance)
        (fun _ => inferInstance)
    have he : ∀ R : ℕ, ENNReal.ofReal (piecesIntegral Z (jt I (G R) (hG R)) ω) =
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
      (fun ω => ENNReal.ofReal (piecesIntegral Z (jt I (G R) (hG R)) ω)) P := fun R =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hlaw R).aemeasurable_limit
  have hL : ∫⁻ ω, liminf (fun R : ℕ => ENNReal.ofReal
      (piecesIntegral Z (jt I (G R) (hG R)) ω)) atTop ∂P ≤ C :=
    (lintegral_liminf_le' hmeas).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hmeas) (ne_top_of_le_ne_top hC hL)]
    with ω hω
  exact (hpt ω).trans_lt hω

/-- The indices of the joint version of Lemma 7.1: a gap `0 < ς < Δ₀` and a bounded continuous
`ψ`. -/
public abbrev GapTest (t : Fin (m + 2) → ℝ) :=
  {ς : ℝ // 0 < ς ∧ ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc} ×
    ((Fin (m + 2) → Plane) →ᵇ ℝ)

/-- **Lemma 7.1, jointly for several gaps and for any smoothing time `b > 0`**: along flows of
the mollified equation that converge in law to a random flow `Z`, the integrals
`Z^ς_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` of (e.flow.gaps) converge in finite-dimensional law, indexed
by the gaps `ς` and the bounded continuous `ψ` (two gaps are used at once for (CM1)). -/
public theorem fddTendsto_gapIntegral (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 ≤ v k)
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (d k) (v k) (N.ξ k)) P Z)
    (hZ : IsRandomFlow Z) {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) {b : ℝ} (hb : 0 < b) :
    FddTendsto N.P
      (fun k (j : GapTest t) ω =>
        gapIntegral (kernelFlow η (d k) (v k) (N.ξ k)) b j.1.1 t j.2 ω) P
      (fun j ω => gapIntegral Z b j.1.1 t j.2 ω) := by
  let I : GapTest t → Fin (m + 1) → TimeInterval := fun j =>
    gapIntervals j.1.1 t j.1.2.2 j.1.2.1
  have hI : ∀ j, DisjointIntervals (I j) := fun j =>
    disjoint_gapIntervals j.1.1 t j.1.2.2 j.1.2.1 hmono
  have hA := fddTendsto_piecesIntegral (r := m + 1) hconv hZ.locallyFinite
    (fun k s t hst => LimitPointsProof.ae_locallyFinite (hd k) (hv k) (N.white k).toIsWhiteNoise
      hst)
  have hchm : ∀ j : GapTest t, Measurable (chainWeight m b b j.1.1 0 0) := fun j =>
    measurable_chainWeight m b b _ 0 0
  have hC : ∀ j : GapTest t, ∫⁻ z, chainWeight m b b j.1.1 0 0 z
      ∂(Measure.pi fun i => heatMeasure ((I j i).1.2 - (I j i).1.1)) ≠ ⊤ := by
    intro j
    rw [lintegral_chainWeight m _ (fun i => sub_pos.2 (I j i).2) hb hb j.1.2.1]
    exact ENNReal.ofReal_ne_top
  have hfinZ := fun j : GapTest t => ae_lintegral_chain_lt_top hd hv hconv hZ (hI j) hb j.1.2.1
  have hfink : ∀ (j : GapTest t) k, ∀ᵐ ω ∂N.P k, ∫⁻ z, chainWeight m b b j.1.1 0 0 z
      ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (I j) ω) < ⊤ := fun j k =>
    ae_lt_top' (aemeasurable_lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k)
      (hchm j))
      (by rw [lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k) (hI j) (hchm j)]
          exact hC j)
  let F : GapTest t → ℕ → (Fin (m + 1) → Plane × Plane) → ℝ :=
    fun j R z => gapIntegrand b j.1.1 j.2 z * cut (R : ℝ) z
  have hF : ∀ j R, Continuous (F j R) ∧ HasCompactSupport (F j R) := fun j R =>
    ⟨(continuous_gapIntegrand b j.1.1 j.2.continuous).mul (continuous_cut _).1,
      (continuous_cut _).2.mul_left⟩
  have aemX : ∀ R k ψ, AEMeasurable (fun ω => piecesIntegral (kernelFlow η (d k) (v k) (N.ξ k))
      (jt (I ψ) (F ψ R) (hF ψ R)) ω) (N.P k) := fun R k ψ =>
    (measurable_pi_apply 0).comp_aemeasurable
      ((hA 1 fun _ => jt (I ψ) (F ψ R) (hF ψ R)).forall_aemeasurable k)
  have aemX' : ∀ R ψ, AEMeasurable (fun ω => piecesIntegral Z (jt (I ψ) (F ψ R) (hF ψ R)) ω) P :=
    fun R ψ => (measurable_pi_apply 0).comp_aemeasurable
      (hA 1 fun _ => jt (I ψ) (F ψ R) (hF ψ R)).aemeasurable_limit
  refine fddTendsto_of_approx
    (fun R k ψ ω => piecesIntegral (kernelFlow η (d k) (v k) (N.ξ k)) (jt (I ψ) (F ψ R) (hF ψ R)) ω)
    (fun R ψ ω => piecesIntegral Z (jt (I ψ) (F ψ R) (hF ψ R)) ω) _ _
    (fun R => FddTendsto.comp_index hA fun ψ => jt (I ψ) (F ψ R) (hF ψ R)) ?_ ?_ ?_
  · refine fddTendsto_of_ae_tendsto aemX' fun ψ => ?_
    filter_upwards [hfinZ ψ] with ω hω
    exact (gap_pathwise hb ψ.1.2.1 hω ψ.2).2.2
  · intro ψ δ hδ ε hε
    set E : ℕ → ℝ≥0∞ := fun R => ∫⁻ z, chainWeight m b b ψ.1.1 0 0 z *
      ENNReal.ofReal (1 - cut R z) ∂(Measure.pi fun i => heatMeasure ((I ψ i).1.2 - (I ψ i).1.1))
      with hEdef
    have hE : Tendsto E atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence
        (μ := Measure.pi fun i => heatMeasure ((I ψ i).1.2 - (I ψ i).1.1))
        (F := fun (R : ℕ) z => chainWeight m b b ψ.1.1 0 0 z * ENNReal.ofReal (1 - cut (R : ℝ) z))
        (f := fun _ => 0) (chainWeight m b b ψ.1.1 0 0)
        (fun R => (hchm ψ).mul (ENNReal.measurable_ofReal.comp
          (measurable_const.sub (continuous_cut _).1.measurable)))
        (fun R => Eventually.of_forall fun z => by
          refine mul_le_of_le_one_right zero_le ?_
          exact ENNReal.ofReal_le_one.2 (by linarith [(cut_mem (R : ℝ) z).1]))
        (hC ψ) (Eventually.of_forall fun z => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_cut_eq_one z] with R hR
          rw [hR, sub_self, ENNReal.ofReal_zero, mul_zero]))
      simpa only [lintegral_zero] using h
    have hlim : Tendsto (fun R => ENNReal.ofReal ‖ψ.2‖ * E R / ENNReal.ofReal δ) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖ψ.2‖) hE
        (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')
      simpa only [mul_zero, ENNReal.zero_div] using h
    filter_upwards [(tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hε)] with R hR
    refine Eventually.of_forall fun k => ?_
    have hAm : AEMeasurable (fun ω => ∫⁻ z, chainWeight m b b ψ.1.1 0 0 z *
        ENNReal.ofReal (1 - cut (R : ℝ) z)
          ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (I ψ) ω)) (N.P k) :=
      aemeasurable_lintegral_piecesMeasure_kernelFlow η (N.white k) (hd k) (hv k)
        ((hchm ψ).mul (ENNReal.measurable_ofReal.comp
          (measurable_const.sub (continuous_cut _).1.measurable)))
    calc N.P k {ω | δ ≤ |piecesIntegral (kernelFlow η (d k) (v k) (N.ξ k))
            (jt (I ψ) (F ψ R) (hF ψ R)) ω -
              gapIntegral (kernelFlow η (d k) (v k) (N.ξ k)) b ψ.1.1 t ψ.2 ω|}
        ≤ N.P k {ω | ENNReal.ofReal δ ≤ ENNReal.ofReal ‖ψ.2‖ * ∫⁻ z, chainWeight m b b ψ.1.1 0 0 z *
            ENNReal.ofReal (1 - cut (R : ℝ) z)
              ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (I ψ) ω)} := by
          refine measure_mono_ae ?_
          filter_upwards [hfink ψ k] with ω hω hmem
          exact (ENNReal.ofReal_le_ofReal hmem).trans ((gap_pathwise hb ψ.1.2.1 hω ψ.2).2.1 (R : ℝ))
      _ ≤ (∫⁻ ω, ENNReal.ofReal ‖ψ.2‖ * ∫⁻ z, chainWeight m b b ψ.1.1 0 0 z *
            ENNReal.ofReal (1 - cut (R : ℝ) z)
              ∂(piecesMeasure (kernelFlow η (d k) (v k) (N.ξ k)) (I ψ) ω) ∂N.P k) /
            ENNReal.ofReal δ :=
          meas_ge_le_lintegral_div (hAm.const_mul _) (ENNReal.ofReal_pos.2 hδ).ne'
            ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ‖ψ.2‖ * E R / ENNReal.ofReal δ := by
          rw [lintegral_const_mul'' _ hAm, lintegral_piecesMeasure_kernelFlow η (N.white k)
            (hd k) (hv k) (hI ψ) (g := fun z => chainWeight m b b ψ.1.1 0 0 z *
              ENNReal.ofReal (1 - cut (R : ℝ) z)) ((hchm ψ).mul (ENNReal.measurable_ofReal.comp
              (measurable_const.sub (continuous_cut _).1.measurable)))]
      _ ≤ ENNReal.ofReal ε := hR.le
  · intro k ψ
    refine aemeasurable_of_tendsto_metrizable_ae' (fun R => aemX R k ψ) ?_
    filter_upwards [hfink ψ k] with ω hω
    exact (gap_pathwise hb ψ.1.2.1 hω ψ.2).2.2

end KPZ.SHF.PolymerProof

namespace KPZ.SHF

open PolymerProof

/-- **Lemma 7.1 (Fixed gaps)** of the SHF paper (`paper-shf/sections/07-polymer.tex:35-37`). -/
public theorem fixedGaps : FixedGaps.Stmt := by
  intro η v hv _ N Ω _ P _ Z₀ hZ₀ hconv T m t hmono _ _ ς hς hgap n ψ
  exact fddTendsto_gapIntegral (d := fun k => refCutoff (v k)) (fun k => Real.exp_pos _)
    (fun k => (hv k).le) hconv hZ₀.1 hmono one_pos n fun i => (⟨ς, hς, hgap⟩, ψ i)

end KPZ.SHF
