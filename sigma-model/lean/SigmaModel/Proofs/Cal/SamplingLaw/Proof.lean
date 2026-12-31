module

public import SigmaModel.Proofs.Cal.SamplingLaw.Steps

/-!
# CalSamplingLaw: l.cal.sampling/fill, law, P2:L4585–4607

The vertex draws are split into corners, side seeds and face seeds. The face normalisers cancel
for fixed sides, then the side normalisers cancel for fixed corners. What remains is the
integral over uniform corners, sides and faces, which glue to the uniform spin field, and the
product of all piece weights is the product of the terminal cuts.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Cal CalSamplingLaw

namespace CalSamplingLaw

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

attribute [local instance] isProbabilityMeasure_productUnif

private theorem lintegral_vertex [NeZero R] [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)]
    (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hcK : 0 < cK) (hS : S.PiecesValid K a₂ cut cK)
    (g : Config (Site R R) n → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (sideNorm a₂ cut (corners ω) *
          faceNorm a₂ cut (corners ω) (sideOutput S ω)) * g (output S ω) ∂vertexProduct R K n =
      ∫⁻ q, g q * ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut q e)
        ∂productUnif (Site R R) n := by
  have hK0 : 0 < K := by omega
  have mG : Measurable fun q : Config (Site R R) n =>
      g q * ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut q e) := by
    refine hg.mul (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun e _ => ?_))
    have := cut.smooth.continuous
    have h : Continuous fun q : Config (Site R R) n => terminalPass K 8 a₂ cut q e := by
      unfold terminalPass chord
      fun_prop
    exact h.measurable
  set H : (Site (R / K) (R / K) → Sph n) × ((Site (R / K) (R / K) → Fin 2 → unitInterval) ×
      (Site (R / K) (R / K) → unitInterval)) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (sideNorm a₂ cut z.1 * faceNorm a₂ cut z.1 (sideDraw S z.1 z.2.1)) *
      g (outF z.1 (faceDraw S z.1 (sideDraw S z.1 z.2.1) z.2.2)) with hH
  have mds : Measurable fun z : (Site (R / K) (R / K) → Sph n) ×
      ((Site (R / K) (R / K) → Fin 2 → unitInterval) × (Site (R / K) (R / K) → unitInterval)) =>
      sideDraw S z.1 z.2.1 :=
    (measurable_sideDraw hK0 hS).comp (measurable_fst.prodMk measurable_snd.fst)
  have mZs : Measurable fun c : Site (R / K) (R / K) → Sph n => sideNorm a₂ cut c :=
    Finset.measurable_prod _ fun y _ => Finset.measurable_prod _ fun i _ =>
      measurable_pieceZ.comp (measurable_sideBd y i)
  have mZf : Measurable fun p : (Site (R / K) (R / K) → Sph n) × Sides R K n =>
      faceNorm a₂ cut p.1 p.2 :=
    Finset.measurable_prod _ fun y _ => measurable_pieceZ.comp (measurable_faceBd y)
  have mout : Measurable fun z : (Site (R / K) (R / K) → Sph n) ×
      ((Site (R / K) (R / K) → Fin 2 → unitInterval) × (Site (R / K) (R / K) → unitInterval)) =>
      (outF z.1 (faceDraw S z.1 (sideDraw S z.1 z.2.1) z.2.2) : Config (Site R R) n) :=
    measurable_outF.comp (measurable_fst.prodMk ((measurable_faceDraw hK0 hS).comp
      ((measurable_fst.prodMk mds).prodMk measurable_snd.snd)))
  have mH : Measurable H :=
    (Measurable.ennreal_ofReal ((mZs.comp measurable_fst).mul
      (mZf.comp (measurable_fst.prodMk mds)))).mul (hg.comp mout)
  have split := (split_preserving (n := n) (Site (R / K) (R / K))).lintegral_comp mH
  refine Eq.trans (show _ = ∫⁻ ω, H ((fun y => (ω y).1), ((fun y (i : Fin 2) =>
    (ω y).2 i.castSucc), (fun y => (ω y).2 2))) ∂vertexProduct R K n from rfl) (split.trans ?_)
  have mGg : Measurable fun z : (Site (R / K) (R / K) → Sph n) × (Sides R K n × Faces R K n) =>
      g (glue z.1 z.2.1 z.2.2) *
        ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut (glue z.1 z.2.1 z.2.2) e) :=
    mG.comp measurable_glue
  rw [← map_glue (K := K) hK, lintegral_map mG measurable_glue,
    lintegral_prod _ mGg.aemeasurable, lintegral_prod _ mH.aemeasurable]
  refine lintegral_congr fun c => ?_
  have m1 : Measurable fun z : (Site (R / K) (R / K) → Fin 2 → unitInterval) ×
      (Site (R / K) (R / K) → unitInterval) => H (c, z) := mH.comp measurable_prodMk_left
  have m2 : Measurable fun z : Sides R K n × Faces R K n =>
      g (glue c z.1 z.2) *
        ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut (glue c z.1 z.2) e) :=
    mGg.comp measurable_prodMk_left
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
  exact lintegral_draws hK hW hcK hS hg c

end CalSamplingLaw

/-- l.cal.sampling/fill, law (P2:L4585–4607). -/
theorem CalSamplingLaw.proof : CalSamplingLaw.Stmt := by
  intro n hn K R hK hW _ _ a₂ cut ha cK hcK S hS W hW' hB
  have hK0 : 0 < K := by omega
  have hW2 : 2 ≤ R / K := by omega
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have mo : Measurable (output S : Vertices R K n → Config (Site R R) n) :=
    measurable_vertexOutput hK0 hS
  have me : Measurable (energy (K := K) S W a₂ cut) := by
    unfold energy
    exact ((hW'.comp mo).sub (Finset.measurable_sum _ fun y _ =>
      Finset.measurable_sum _ fun i _ => (measurable_sideZ y i).log)).sub
      (Finset.measurable_sum _ fun y _ => (measurable_faceZ hK0 hS y).log)
  set D : Vertices R K n → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (-energy S W a₂ cut ω)) with hD
  set E : Config (Site R R) n → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-W q) * ∏ e : Bond R, terminalPass K 8 a₂ cut q e) with hE
  have weight (ω : Vertices R K n) : D ω = ENNReal.ofReal (sideNorm a₂ cut (corners ω) *
      faceNorm a₂ cut (corners ω) (sideOutput S ω)) *
      ENNReal.ofReal (Real.exp (-W (output S ω))) := by
    have zs (y : Site (R / K) (R / K)) (i : Fin 2) :
        0 < pieceZ K a₂ cut (sideBoundary ω y i) :=
      hcK.trans_le (side_facts hK hS ω y i).2.2.1
    have zf (y : Site (R / K) (R / K)) : 0 < pieceZ K a₂ cut (faceBoundary S ω y) :=
      hcK.trans_le (face_facts hK hW2 hS ω y).2.2.1
    have es : Real.exp (∑ y : Site (R / K) (R / K), ∑ i : Fin 2,
        Real.log (pieceZ K a₂ cut (sideBoundary ω y i))) =
        sideNorm a₂ cut (corners ω) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => Real.exp_log (zs y i)
    have ef : Real.exp (∑ y : Site (R / K) (R / K),
        Real.log (pieceZ K a₂ cut (faceBoundary S ω y))) =
        faceNorm a₂ cut (corners ω) (sideOutput S ω) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun y _ => Real.exp_log (zf y)
    have pos : 0 ≤ sideNorm a₂ cut (corners ω) *
        faceNorm a₂ cut (corners ω) (sideOutput S ω) := by
      rw [← es, ← ef]
      positivity
    have eq : Real.exp (-energy S W a₂ cut ω) = sideNorm a₂ cut (corners ω) *
        faceNorm a₂ cut (corners ω) (sideOutput S ω) * Real.exp (-W (output S ω)) := by
      rw [← es, ← ef, ← Real.exp_add, ← Real.exp_add]
      unfold energy
      congr 1
      ring
    change ENNReal.ofReal _ = _
    rw [eq, ENNReal.ofReal_mul pos]
  have push : ((vertexProduct R K n).withDensity D).map (output S) =
      (productUnif (Site R R) n).withDensity E := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply mo hA, withDensity_apply _ (mo hA), withDensity_apply _ hA,
      ← lintegral_indicator (mo hA), ← lintegral_indicator hA]
    set g : Config (Site R R) n → ℝ≥0∞ :=
      A.indicator fun q => ENNReal.ofReal (Real.exp (-W q)) with hg
    have mg : Measurable g := (hW'.neg.exp.ennreal_ofReal).indicator hA
    have left (ω : Vertices R K n) : (output S ⁻¹' A).indicator D ω =
        ENNReal.ofReal (sideNorm a₂ cut (corners ω) *
          faceNorm a₂ cut (corners ω) (sideOutput S ω)) * g (output S ω) := by
      by_cases h : output S ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ output S ⁻¹' A from h), hg,
          Set.indicator_of_mem h, weight]
      · rw [Set.indicator_of_notMem (show ω ∉ output S ⁻¹' A from h), hg,
          Set.indicator_of_notMem h, mul_zero]
    have right (q : Config (Site R R) n) : A.indicator E q =
        g q * ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut q e) := by
      by_cases h : q ∈ A
      · rw [Set.indicator_of_mem h, hg, Set.indicator_of_mem h, hE]
        exact ENNReal.ofReal_mul (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem h, hg, Set.indicator_of_notMem h, zero_mul]
    rw [lintegral_congr left, lintegral_congr right]
    exact lintegral_vertex hK hW2 hcK hS g mg
  have mass : ((vertexProduct R K n).withDensity D) Set.univ =
      ((productUnif (Site R R) n).withDensity E) Set.univ := by
    rw [← push, Measure.map_apply mo MeasurableSet.univ, Set.preimage_univ]
  have pv : IsProbabilityMeasure (vertexProduct R K n) := by
    unfold vertexProduct
    infer_instance
  have pu : IsProbabilityMeasure (productUnif (Site R R) n) :=
    isProbabilityMeasure_productUnif n _
  have mass_ne : ((vertexProduct R K n).withDensity D) Set.univ ≠ 0 := by
    have mD : Measurable D := me.neg.exp.ennreal_ofReal
    have supp : Function.support D = Set.univ :=
      Set.eq_univ_of_forall fun ω => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((lintegral_pos_iff_support mD).2 (by rw [supp, measure_univ]; exact one_pos)).ne'
  have mass_top : ((vertexProduct R K n).withDensity D) Set.univ ≠ ∞ := by
    obtain ⟨B, hB⟩ := hB
    have bound (q : Config (Site R R) n) : E q ≤ ENNReal.ofReal (Real.exp B) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have pass (e : Bond R) : 0 ≤ terminalPass K 8 a₂ cut q e ∧
          terminalPass K 8 a₂ cut q e ≤ 1 := cut.bounds _
      by_cases h : ∀ e : Bond R, terminalPass K 8 a₂ cut q e ≠ 0
      · have hq := hB q (admissible_of_pass hK0 ha q h)
        have h1 : ∏ e : Bond R, terminalPass K 8 a₂ cut q e ≤ 1 :=
          Finset.prod_le_one₀ (fun e _ => (pass e).1) fun e _ => (pass e).2
        calc _ ≤ Real.exp (-W q) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ Real.exp B := by
            rw [mul_one]
            exact Real.exp_le_exp.2 ((neg_le_abs _).trans hq)
      · push Not at h
        obtain ⟨e, he⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ e) he, mul_zero]
        exact (Real.exp_pos _).le
    have le : ∫⁻ q, E q ∂productUnif (Site R R) n ≤ ENNReal.ofReal (Real.exp B) := by
      refine (lintegral_mono bound).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨mo, me, isProbabilityMeasure_normalize mass_ne mass_top, ?_, fun ω => ?_,
    fun D' ω ω' h x hx => output_local hK0 D' ω ω' h x hx⟩
  · change (normalize ((vertexProduct R K n).withDensity D)).map (output S) =
      normalize ((productUnif (Site R R) n).withDensity E)
    rw [normalize, normalize, Measure.map_smul _ mo.aemeasurable, push, mass]
  · exact ⟨admissible_of_pass hK0 ha _ fun e => (pass_pos hK hW2 hS ω e).ne',
      pass_pos hK hW2 hS ω,
      fun y i => (side_facts hK hS ω y i).2.2,
      fun y => (face_facts hK hW2 hS ω y).2.2⟩

end SigmaModel
