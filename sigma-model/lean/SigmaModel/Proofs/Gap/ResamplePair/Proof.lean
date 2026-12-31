module

public import SigmaModel.Proofs.Gap.ResamplePair.TerminalLaw
public import SigmaModel.Proofs.Gap.ResamplePair.VertexPair

/-!
# GapResamplePair, P2:L6184–6187
Prescribe the other vertices, draw the two arrays independently, and apply the Cal spin readout.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapResamplePair

open Gap Compact Stiff Del

private theorem norm_sq_eq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

private theorem varL2_eq_real_variances {ι : Type*} {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] {g : Config ι n → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ q, ‖g q‖ ≤ B) :
    varL2 μ g = variance (fun q => (g q).re) μ + variance (fun q => (g q).im) μ := by
  have h₂ : MemLp g 2 μ := .of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hi := h₂.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hre : MemLp (fun q => (g q).re) 2 μ := by
    refine .of_bound (Complex.continuous_re.measurable.comp hg).aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall fun q => (Complex.abs_re_le_norm (g q)).trans (hB q)
  have him : MemLp (fun q => (g q).im) 2 μ := by
    refine .of_bound (Complex.continuous_im.measurable.comp hg).aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall fun q => (Complex.abs_im_le_norm (g q)).trans (hB q)
  have hreal := Complex.reCLM.integral_comp_comm hi
  have himag := Complex.imCLM.integral_comp_comm hi
  change (∫ q, (g q).re ∂μ) = (∫ q, g q ∂μ).re at hreal
  change (∫ q, (g q).im ∂μ) = (∫ q, g q ∂μ).im at himag
  rw [variance_eq_integral hre.aemeasurable, variance_eq_integral him.aemeasurable]
  simp only [varL2, norm_sq_eq_re_add_im, Complex.sub_re, Complex.sub_im, ← hreal, ← himag]
  exact integral_add (hre.sub (memLp_const _)).integrable_sq
    (him.sub (memLp_const _)).integrable_sq

private theorem resample_complex {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {v : VertexLaw X} {C : ℝ} (hres : v.resamples C) (hb : GapAnnulus.Bounded v)
    {f : v.Array → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ q, ‖f q‖ ≤ B) :
    variance (fun q => (f q).re) v.law + variance (fun q => (f q).im) v.law ≤
      C * ∑ z, (∫ p, ‖f p.1 - f p.2‖ ^ 2 ∂kernelPair v.law (vertexKernel hb z)) / 2 := by
  let := hb.isProbability_law
  let F : v.Array → ℝ := fun q => (f q).re
  let G : v.Array → ℝ := fun q => (f q).im
  have hF : Measurable F := Complex.continuous_re.measurable.comp hf
  have hG : Measurable G := Complex.continuous_im.measurable.comp hf
  have hFB q : ‖F q‖ ≤ B := (Complex.abs_re_le_norm (f q)).trans (hB q)
  have hGB q : ‖G q‖ ≤ B := (Complex.abs_im_le_norm (f q)).trans (hB q)
  have hF₂ : MemLp F 2 v.law := .of_bound hF.aestronglyMeasurable B (.of_forall hFB)
  have hG₂ : MemLp G 2 v.law := .of_bound hG.aestronglyMeasurable B (.of_forall hGB)
  have hs (z : Site v.w v.w) : v.siteVariance v.law F z + v.siteVariance v.law G z =
      (∫ p, ‖f p.1 - f p.2‖ ^ 2 ∂kernelPair v.law (vertexKernel hb z)) / 2 := by
    let P := kernelPair v.law (vertexKernel hb z)
    have : IsProbabilityMeasure P := by
      unfold P kernelPair
      infer_instance
    have hFdiff : MemLp (fun p : v.Array × v.Array => F p.1 - F p.2) 2 P :=
      .of_bound ((hF.comp measurable_fst).sub (hF.comp measurable_snd)).aestronglyMeasurable
        (B + B) (.of_forall fun p => (norm_sub_le _ _).trans (add_le_add (hFB _) (hFB _)))
    have hGdiff : MemLp (fun p : v.Array × v.Array => G p.1 - G p.2) 2 P :=
      .of_bound ((hG.comp measurable_fst).sub (hG.comp measurable_snd)).aestronglyMeasurable
        (B + B) (.of_forall fun p => (norm_sub_le _ _).trans (add_le_add (hGB _) (hGB _)))
    rw [siteVariance_eq_pair hb z hF hF₂, siteVariance_eq_pair hb z hG hG₂, ← add_div]
    congr 1
    simp only [norm_sq_eq_re_add_im, Complex.sub_re, Complex.sub_im]
    exact (integral_add hFdiff.integrable_sq hGdiff.integrable_sq).symm
  calc
    _ ≤ C * (∑ z, v.siteVariance v.law F z) + C * ∑ z, v.siteVariance v.law G z :=
      add_le_add (hres F hF₂) (hres G hG₂)
    _ = _ := by rw [← mul_add, ← Finset.sum_add_distrib]; simp_rw [hs]

private theorem resample_output {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {R n : ℕ} [NeZero R] {v : VertexLaw X} {C : ℝ} (hC : 0 ≤ C)
    (hres : v.resamples C) (hb : GapAnnulus.Bounded v)
    {out : v.Array → Spins R n} (ho : Measurable out) {ν : Measure (Spins R n)}
    (hν : v.law.map out = ν) {g : Spins R n → ℂ} (hg : Measurable g)
    (hB : ∃ B, ∀ q, ‖g q‖ ≤ B) :
    ENNReal.ofReal (varL2 ν g) ≤ ENNReal.ofReal C *
      ∑ z, pairCost g ((kernelPair v.law (vertexKernel hb z)).map (Prod.map out out)) := by
  let := hb.isProbability_law
  have : IsProbabilityMeasure ν := by
    rw [← hν]
    exact (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  obtain ⟨B, hB⟩ := hB
  let f : v.Array → ℂ := g ∘ out
  have hf : Measurable f := hg.comp ho
  have hvr : variance (fun q => (g q).re) ν = variance (fun q => (f q).re) v.law := by
    rw [← hν]
    exact variance_map (Complex.continuous_re.measurable.comp hg).aemeasurable ho.aemeasurable
  have hvi : variance (fun q => (g q).im) ν = variance (fun q => (f q).im) v.law := by
    rw [← hν]
    exact variance_map (Complex.continuous_im.measurable.comp hg).aemeasurable ho.aemeasurable
  let E (z : Site v.w v.w) := ∫ p, ‖f p.1 - f p.2‖ ^ 2 ∂kernelPair v.law (vertexKernel hb z)
  have hE (z) : 0 ≤ E z := integral_nonneg fun _ => sq_nonneg _
  have hle : varL2 ν g ≤ C * ∑ z, E z := by
    rw [varL2_eq_real_variances ν hg hB, hvr, hvi]
    refine (resample_complex hres hb hf (fun q => hB (out q))).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
      (div_le_self (hE z) (by norm_num))) hC
  have hcost (z : Site v.w v.w) :
      ENNReal.ofReal (E z) =
        pairCost g ((kernelPair v.law (vertexKernel hb z)).map (Prod.map out out)) := by
    let P := kernelPair v.law (vertexKernel hb z)
    have : IsProbabilityMeasure P := by unfold P kernelPair; infer_instance
    have hfDiff := (hf.comp measurable_fst).sub (hf.comp measurable_snd)
    have hi : MemLp (fun p : v.Array × v.Array => f p.1 - f p.2) 2 P :=
      .of_bound hfDiff.aestronglyMeasurable (B + B) (.of_forall fun p =>
        (norm_sub_le _ _).trans (add_le_add (hB (out p.1)) (hB (out p.2))))
    dsimp only [E]
    have hm : Measurable (fun p : Spins R n × Spins R n =>
        ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2)) :=
      (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
    rw [pairCost, lintegral_map hm (ho.prodMap ho)]
    exact ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
      (.of_forall fun _ => sq_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun z _ => hE z)]
  simp_rw [hcost]

private theorem measurable_agreesOff {R n : ℕ} [NeZero R] (I : Finset (Site R R)) :
    MeasurableSet {p : Spins R n × Spins R n | agreesOff I p.1 p.2} := by
  have he : {p : Spins R n × Spins R n | agreesOff I p.1 p.2} =
      ⋂ x : {x : Site R R // x ∉ I}, {p | p.1 x.val = p.2 x.val} := by
    ext p
    simp only [agreesOff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter fun x => measurableSet_eq_fun
    ((measurable_pi_apply x.val).comp measurable_fst)
    ((measurable_pi_apply x.val).comp measurable_snd)

end SigmaModel.GapResamplePair

namespace SigmaModel

open Gap Compact Stiff Del GapResamplePair

/-- The two spin readouts of the conditional vertex draws, P2:L6184–6187. -/
theorem GapResamplePair.proof_of (sampling : CalSamplingLaw.Stmt)
    (interior : GapOutputInterior.Stmt) : GapResamplePair.Stmt := by
  classical
  intro n L r hr a₃ ha₃ cK hcK S hS a ha
  refine ⟨1, le_rfl, fun H hH => ⟨H, le_rfl, ?_⟩⟩
  intro β hβ R hR hs D hD hmarg s i hne hm C₀ hC₀ hres
  let W := s.sideAt false s.J
  let : NeZero W := s.levelNeZero hs false i
  let : NeZero (W / r.t.mesh) := hne
  let v := terminalVertex D r.t false S r.a₂ r.cut hm
  let out : v.Array → Spins W n := Cal.output S
  let ν := finalLaw D r.t r.a₂ r.cut ∅
  obtain ⟨ho, hν, hadm, hb⟩ := terminalSampler sampling hr D hD ha₃ hmarg hcK S hS hm
  change Measurable out at ho
  change v.law.map out = ν at hν
  change ∀ ω, Cal.outputAdmissible (K := r.t.mesh) r.a₂ (out ω) at hadm
  change GapAnnulus.Bounded v at hb
  change v.resamples C₀ at hres
  let P (z : Site v.w v.w) := kernelPair v.law (vertexKernel hb z)
  let pair (z : Site v.w v.w) := (P z).map (Prod.map out out)
  have hpair : Measurable (Prod.map out out) := ho.prodMap ho
  have hmesh := hmarg.1
  have hside := (hmarg.2 false).1
  have hcells : 3 ≤ W / r.t.mesh := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    change _ < W at hside
    omega
  have ha₂ : 8 ≤ r.a₂ := by
    have : 8 < r.a₂ := by unfold Rules.Valid at hr; tauto
    exact this.le
  have hfst (z : Site v.w v.w) : (pair z).map Prod.fst = ν := by
    have hP : (P z).map Prod.fst = v.law :=
      (kernelPair_map_fst _ _).trans (vertexKernel_stationary hb z)
    change ((P z).map (Prod.map out out)).map Prod.fst = ν
    rw [Measure.map_map measurable_fst hpair]
    change (P z).map (out ∘ Prod.fst) = ν
    rw [← Measure.map_map ho measurable_fst, hP, hν]
  have hsnd (z : Site v.w v.w) : (pair z).map Prod.snd = ν := by
    have hP : (P z).map Prod.snd = v.law :=
      (kernelPair_map_snd _ _).trans (vertexKernel_stationary hb z)
    change ((P z).map (Prod.map out out)).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hpair]
    change (P z).map (out ∘ Prod.snd) = ν
    rw [← Measure.map_map ho measurable_snd, hP, hν]
  refine ⟨pair, fun z => ⟨hfst z, hsnd z, ?_⟩, fun g hg hB => ?_⟩
  · let I := incidentInterior (R := W) (K := r.t.mesh) z
    have hAdm : MeasurableSet {q : Spins W n | Cal.outputAdmissible (K := r.t.mesh) r.a₂ q} :=
      (outputAdmissible_closed r.a₂).measurableSet
    have hSet : MeasurableSet {p : Spins W n × Spins W n |
        Cal.outputAdmissible (K := r.t.mesh) r.a₂ p.1 ∧
        Cal.outputAdmissible (K := r.t.mesh) r.a₂ p.2 ∧ agreesOff I p.1 p.2} :=
      (measurable_fst hAdm).inter ((measurable_snd hAdm).inter (measurable_agreesOff I))
    apply (ae_map_iff hpair.aemeasurable hSet).mpr
    exact (vertexPair_agrees hb z).mono fun p hp => ⟨hadm p.1, hadm p.2,
      interior n hr.1 r.t.mesh W hmesh hcells r.a₂ r.cut ha₂ cK hcK S hS z p.1 p.2 hp⟩
  · exact resample_output hC₀.le hres hb ho hν hg hB

end SigmaModel
