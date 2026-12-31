module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.SplitVariance.Correlation
import SigmaModel.Proofs.Gap.SplitVariance.CondVarKernel
import SigmaModel.Proofs.Gap.SplitVariance.Slice
import SigmaModel.Proofs.Prob.Prescribed.Kernel
import SigmaModel.Proofs.Prob.Prescribed.Tower
import SigmaModel.Proofs.Prob.Schur.TwoBlockVariance

/-!
# `GapSplitVariance`, P2:L6117–6135

One split: if the law on `Q` given `P` and the law on `P` given `Q` depend on the values by at
most `ε` in total variation, the two conditional expectations have correlation at most `2 ε`
(the fibre `L¹` norm is twice the variation), and `ProbTwoBlockVariance` bounds the variance by
the two conditional variances. These are the variances under the finer prescribed laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapSplitVariance

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- The integral under the law with the coordinates outside `A` prescribed. -/
private theorem integral_given (A : v.Sites) (q : v.Array) {f : v.Array → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂v.given (Finset.univ \ A) q) =
      (∫ w, extWeight v A q w * f (probPatch (Finset.univ \ A) q w) ∂baseArray v) /
        ∫ w, extWeight v A q w ∂baseArray v := by
  have hm := Prescribed.measurable_patch_right (Finset.univ \ A) q
  have hw : Measurable fun w => v.weight (probPatch (Finset.univ \ A) q w) :=
    ((v.measurable_energy.neg.exp).ennreal_ofReal).comp hm
  have htop : ∀ᵐ w ∂baseArray v, v.weight (probPatch (Finset.univ \ A) q w) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmass : (∫⁻ w, v.weight (probPatch (Finset.univ \ A) q w) ∂baseArray v).toReal =
      ∫ w, extWeight v A q w ∂baseArray v :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (extWeight_pos v A q w).le)
      (measurable_extWeight v A q).aestronglyMeasurable).symm
  rw [VertexLaw.given, probPrescribedLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    normalize, integral_smul_measure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, integral_withDensity_eq_integral_toReal_smul hw htop,
    ENNReal.toReal_inv, hmass, smul_eq_mul, div_eq_inv_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun w => ?_))
  change (ENNReal.ofReal (extWeight v A q w)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (extWeight_pos v A q w).le]

/-- The joint law of the coordinates in `P` and in `Q` has the density `sliceDensity`. -/
private theorem integral_sliceDensity_mul {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B)
    (A P Q : v.Sites) (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q) (q : v.Array)
    {G : v.Array × v.Array → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ t, |G t| ≤ M) :
    (∫ p, sliceDensity v A P Q q p * G (probPatch P p.1 q, probPatch Q p.2 q)
        ∂(baseArray v).prod (baseArray v)) =
      ∫ z, G (probPatch P z q, probPatch Q z q) ∂v.given (Finset.univ \ A) q := by
  have hrP : Measurable fun z : v.Array => probPatch P z q :=
    (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) P).comp
      (measurable_id.prodMk measurable_const)
  have hrQ : Measurable fun z : v.Array => probPatch Q z q :=
    (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) Q).comp
      (measurable_id.prodMk measurable_const)
  have hG' : Measurable fun z => G (probPatch P z q, probPatch Q z q) :=
    hG.comp (hrP.prodMk hrQ)
  let H : v.Array → ℝ := fun w => extWeight v A q w * G (probPatch P w q, probPatch Q w q)
  have hH : Integrable H (baseArray v) :=
    integrable_extWeight_mul v hB _ A q measurable_id hG' fun _ => hM _
  have hagree : ∀ (R : v.Sites), R ⊆ A → ∀ w : v.Array,
      probPatch R (probPatch (Finset.univ \ A) q w) q = probPatch R w q := by
    intro R hR w
    funext i
    by_cases hi : i ∈ R
    · simp [probPatch, hi, hR hi]
    · simp [probPatch, hi]
  have hrhs : (∫ z, G (probPatch P z q, probPatch Q z q) ∂v.given (Finset.univ \ A) q) =
      (∫ w, H w ∂baseArray v) / ∫ w, extWeight v A q w ∂baseArray v := by
    rw [integral_given v A q hG']
    simp only [hagree P hP, hagree Q hQ, H]
  have hsplit : (∫ w, H w ∂baseArray v) =
      ∫ x, ∫ y, (∫ z, extWeight v A q (probPatch P x (probPatch Q y z)) ∂baseArray v) *
        G (probPatch P x q, probPatch Q y q) ∂baseArray v ∂baseArray v := by
    rw [integral_resample v P hH]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hm := Prescribed.measurable_patch_right P x
    have hHx : Integrable (fun w => H (probPatch P x w)) (baseArray v) :=
      integrable_extWeight_mul v hB _ A q hm (hG'.comp hm) fun _ => hM _
    change (∫ w, H (probPatch P x w) ∂baseArray v) = _
    rw [integral_resample v Q hHx]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 : ∀ z : v.Array, probPatch P (probPatch P x (probPatch Q y z)) q = probPatch P x q := by
      intro z
      funext i
      by_cases hi : i ∈ P <;> simp [probPatch, hi]
    have h2 : ∀ z : v.Array, probPatch Q (probPatch P x (probPatch Q y z)) q = probPatch Q y q := by
      intro z
      funext i
      by_cases hi : i ∈ Q
      · simp [probPatch, hi, Finset.disjoint_right.mp hPQ hi]
      · simp [probPatch, hi]
    simp only [H, h1, h2]
    exact integral_mul_const _ _
  have hint : Integrable
      (fun p => sliceDensity v A P Q q p * G (probPatch P p.1 q, probPatch Q p.2 q))
      ((baseArray v).prod (baseArray v)) := by
    refine (Integrable.of_bound (C := M)
      (hG.comp ((hrP.comp measurable_fst).prodMk (hrQ.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hM _))).bdd_mul
      (c := Real.exp B / Real.exp (-B))
      (measurable_sliceDensity v A P Q q).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have h := sliceDensity_mem v hB A P Q q p
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans h.1)]
    exact h.2
  rw [hrhs, hsplit, integral_prod _ hint, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ = (∫ y, _ ∂baseArray v) / _
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact div_mul_eq_mul_div _ _ _

/-- A function measurable for the coordinates in `S` has equal values where these agree. -/
private theorem eq_of_agree (S : v.Sites) [MeasurableSingletonClass ℝ] {u : v.Array → ℝ}
    (hu : StronglyMeasurable[MeasurableSpace.comap (fun (z : v.Array) (i : S) => z i)
      inferInstance] u) {z z' : v.Array} (h : ∀ i ∈ S, z i = z' i) : u z = u z' := by
  obtain ⟨E, _, hE⟩ := MeasurableSpace.measurableSet_comap.mp
    (hu.measurable (measurableSet_singleton (u z')))
  have hz' : z' ∈ u ⁻¹' {u z'} := rfl
  rw [← hE] at hz'
  have hr : (fun i : S => z i) = fun i : S => z' i := funext fun i => h i i.2
  have hz : z ∈ (fun (z : v.Array) (i : S) => z i) ⁻¹' E := by
    change (fun i : S => z i) ∈ E
    rw [hr]
    exact hz'
  rw [hE] at hz
  exact hz

/-- Correlation of functions of the two sets of coordinates, P2:L6117–6131. -/
private theorem abs_integral_mul_le [MeasurableSingletonClass X] {B : ℝ}
    (hB : ∀ q : v.Array, |v.energy q| ≤ B) (A P Q : v.Sites) (hP : P ⊆ A) (hQ : Q ⊆ A)
    (hPQ : Disjoint P Q) (q : v.Array) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z z' : v.Array, (∀ x ∉ A, z x = z' x) →
      Bg.tv (marginal (v.given (Finset.univ \ A ∪ P) z) Q)
        (marginal (v.given (Finset.univ \ A ∪ P) z') Q) ≤ ENNReal.ofReal ε ∧
      Bg.tv (marginal (v.given (Finset.univ \ A ∪ Q) z) P)
        (marginal (v.given (Finset.univ \ A ∪ Q) z') P) ≤ ENNReal.ofReal ε)
    [IsProbabilityMeasure (v.given (Finset.univ \ A) q)]
    {u t : v.Array → ℝ}
    (hu : StronglyMeasurable[MeasurableSpace.comap
      (fun (z : v.Array) (i : (Finset.univ \ A ∪ P : v.Sites)) => z i) inferInstance] u)
    (ht : StronglyMeasurable[MeasurableSpace.comap
      (fun (z : v.Array) (i : (Finset.univ \ A ∪ Q : v.Sites)) => z i) inferInstance] t)
    (hu2 : MemLp u 2 (v.given (Finset.univ \ A) q))
    (ht2 : MemLp t 2 (v.given (Finset.univ \ A) q))
    (hu0 : (∫ z, u z ∂v.given (Finset.univ \ A) q) = 0) :
    |∫ z, u z * t z ∂v.given (Finset.univ \ A) q| ≤
      2 * ε * Real.sqrt (∫ z, u z ^ 2 ∂v.given (Finset.univ \ A) q) *
        Real.sqrt (∫ z, t z ^ 2 ∂v.given (Finset.univ \ A) q) := by
  set μ := v.given (Finset.univ \ A) q with hμ
  set rP : v.Array → v.Array := fun z => probPatch P z q with hrPdef
  set rQ : v.Array → v.Array := fun z => probPatch Q z q with hrQdef
  have hrP : Measurable rP :=
    (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) P).comp
      (measurable_id.prodMk measurable_const)
  have hrQ : Measurable rQ :=
    (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) Q).comp
      (measurable_id.prodMk measurable_const)
  have hread : ∀ S : v.Sites, Measurable fun (z : v.Array) (i : S) => z i := fun _ =>
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hum : Measurable u := (hu.mono (hread _).comap_le).measurable
  have htm : Measurable t := (ht.mono (hread _).comap_le).measurable
  -- Under `μ` the exterior is `q`, so `u` and `t` are functions of `P` and of `Q`.
  have hext : ∀ᵐ z ∂μ, ∀ i ∉ A, z i = q i := by
    have hm := Prescribed.measurable_patch_right (Finset.univ \ A) q
    have hset : MeasurableSet {z : v.Array | ∀ i ∉ A, z i = q i} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
      exact (show Measurable fun z : v.Array => z i from measurable_pi_apply i)
        (measurableSet_singleton (q i))
    rw [hμ, VertexLaw.given, probPrescribedLaw, ae_map_iff hm.aemeasurable hset]
    exact ae_of_all _ fun w i hi => by simp [probPatch, hi]
  have hfactor : ∀ R : v.Sites, ∀ g : v.Array → ℝ,
      StronglyMeasurable[MeasurableSpace.comap
        (fun (z : v.Array) (i : (Finset.univ \ A ∪ R : v.Sites)) => z i) inferInstance] g →
      g =ᵐ[μ] fun z => g (probPatch R z q) := by
    intro R g hg
    filter_upwards [hext] with z hz
    refine eq_of_agree v _ hg fun i hi => ?_
    by_cases hiR : i ∈ R
    · simp [probPatch, hiR]
    · have hiA : i ∉ A := by simpa [hiR] using hi
      simp [probPatch, hiR, hz i hiA]
  have huf : u =ᵐ[μ] fun z => u (rP z) := hfactor P u hu
  have htf : t =ᵐ[μ] fun z => t (rQ z) := hfactor Q t ht
  -- The joint law.
  set r := sliceDensity v A P Q q with hr
  have hrm : Measurable r := measurable_sliceDensity v A P Q q
  set lam := ((baseArray v).prod (baseArray v)).withDensity fun p => ENNReal.ofReal (r p)
    with hlam
  have hr0 : ∀ p, 0 ≤ r p := fun p =>
    (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans (sliceDensity_mem v hB A P Q q p).1
  have hlamint : ∀ g : v.Array × v.Array → ℝ,
      (∫ p, g p ∂lam) = ∫ p, r p * g p ∂(baseArray v).prod (baseArray v) := by
    intro g
    rw [hlam, integral_withDensity_eq_integral_toReal_smul hrm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change (ENNReal.ofReal (r p)).toReal * g p = r p * g p
    rw [ENNReal.toReal_ofReal (hr0 p)]
  have h1 : (∫ p, r p ∂(baseArray v).prod (baseArray v)) = 1 := by
    have h2 := integral_sliceDensity_mul v hB A P Q hP hQ hPQ q (G := fun _ => 1)
      measurable_const (M := 1) (fun _ => by simp)
    simpa only [mul_one, integral_const, probReal_univ, one_smul, ← hμ, ← hr] using h2
  have hri : Integrable r ((baseArray v).prod (baseArray v)) := by
    by_contra hc
    rw [integral_undef hc] at h1
    exact zero_ne_one h1
  have : IsProbabilityMeasure lam :=
    ⟨by
      rw [hlam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hri (ae_of_all _ hr0), h1, ENNReal.ofReal_one]⟩
  have hjoint : μ.map (fun z => (rP z, rQ z)) = lam.map (Prod.map rP rQ) := by
    have hm1 := hrP.prodMk hrQ
    have hm2 := hrP.prodMap hrQ
    refine Measure.ext fun E hE => ?_
    have : IsProbabilityMeasure (μ.map fun z => (rP z, rQ z)) :=
      (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (lam.map (Prod.map rP rQ)) :=
      (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).mpr inferInstance
    refine (measureReal_eq_measureReal_iff).mp ?_
    have hG : Measurable (E.indicator (1 : v.Array × v.Array → ℝ)) := measurable_one.indicator hE
    have hG1 : ∀ s, |E.indicator (1 : v.Array × v.Array → ℝ) s| ≤ 1 := by
      intro s
      classical
      rw [Set.indicator_apply]
      split_ifs <;> simp
    rw [← integral_indicator_one hE, ← integral_indicator_one hE,
      integral_map hm1.aemeasurable hG.aestronglyMeasurable,
      integral_map hm2.aemeasurable hG.aestronglyMeasurable, hlamint]
    exact (integral_sliceDensity_mul v hB A P Q hP hQ hPQ q hG hG1).symm
  have hfst : lam.fst.map rP = μ.map rP := by
    have h2 := congrArg (Measure.map Prod.fst) hjoint
    rw [Measure.map_map measurable_fst (hrP.prodMk hrQ),
      Measure.map_map measurable_fst (hrP.prodMap hrQ)] at h2
    rw [Measure.fst, Measure.map_map hrP measurable_fst]
    exact h2.symm
  have hsnd : lam.snd.map rQ = μ.map rQ := by
    have h2 := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hrP.prodMk hrQ),
      Measure.map_map measurable_snd (hrP.prodMap hrQ)] at h2
    rw [Measure.snd, Measure.map_map hrQ measurable_snd]
    exact h2.symm
  -- Transfer of one function to its marginal.
  have htransfer : ∀ (ν : Measure v.Array) (rR : v.Array → v.Array), Measurable rR →
      ν.map rR = μ.map rR → ∀ g : v.Array → ℝ, Measurable g → MemLp g 2 μ →
      g =ᵐ[μ] (fun z => g (rR z)) →
      MemLp (fun z => g (rR z)) 2 ν ∧ (∫ z, g (rR z) ∂ν) = (∫ z, g z ∂μ) ∧
        (∫ z, g (rR z) ^ 2 ∂ν) = ∫ z, g z ^ 2 ∂μ := by
    intro ν rR hrR hmap g hg hg2 hgf
    have hmap2 : MemLp g 2 (μ.map rR) :=
      (memLp_map_measure_iff hg.aestronglyMeasurable hrR.aemeasurable).mpr (hg2.ae_eq hgf)
    have hint : ∀ k : v.Array → ℝ, Measurable k → (∫ z, k (rR z) ∂ν) = ∫ z, k (rR z) ∂μ := by
      intro k hk
      rw [← integral_map hrR.aemeasurable hk.aestronglyMeasurable, hmap,
        integral_map hrR.aemeasurable hk.aestronglyMeasurable]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmap] at hmap2
      exact (memLp_map_measure_iff hg.aestronglyMeasurable hrR.aemeasurable).mp hmap2
    · exact (hint g hg).trans (integral_congr_ae hgf.symm)
    · refine (hint (fun z => g z ^ 2) (hg.pow_const 2)).trans (integral_congr_ae ?_)
      filter_upwards [hgf] with z hz
      rw [← hz]
  obtain ⟨hU2, hU1, hUs⟩ := htransfer lam.fst rP hrP hfst u hum hu2 huf
  obtain ⟨hV2, _, hVs⟩ := htransfer lam.snd rQ hrQ hsnd t htm ht2 htf
  have hcross : (∫ z, u z * t z ∂μ) = ∫ p, u (rP p.1) * t (rQ p.2) ∂lam := by
    have hm : Measurable fun s : v.Array × v.Array => u s.1 * t s.2 :=
      (hum.comp measurable_fst).mul (htm.comp measurable_snd)
    calc (∫ z, u z * t z ∂μ) = ∫ z, u (rP z) * t (rQ z) ∂μ := integral_congr_ae (huf.mul htf)
      _ = ∫ s, u s.1 * t s.2 ∂μ.map (fun z => (rP z, rQ z)) :=
          (integral_map (hrP.prodMk hrQ).aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ p, u (rP p.1) * t (rQ p.2) ∂lam := by
          rw [hjoint, integral_map (hrP.prodMap hrQ).aemeasurable hm.aestronglyMeasurable]
          rfl
  have hrow := integral_abs_row_sub_le v hB A P Q hP hQ hPQ q hε fun z z' hz => (h z z' hz).1
  have hcol : ∀ y y', (∫ x, |r (x, y) / (∫ s, r (s, y) ∂baseArray v) -
      r (x, y') / (∫ s, r (s, y') ∂baseArray v)| ∂baseArray v) ≤ 2 * ε := by
    intro y y'
    simp only [hr, sliceDensity_swap v A hPQ]
    exact integral_abs_row_sub_le v hB A Q P hQ hP hPQ.symm q hε (fun z z' hz => (h z z' hz).2) y y'
  have hmain := abs_correlation_le_of_fibre_L1 (baseArray v) (baseArray v) r hrm
    (div_pos (Real.exp_pos (-B)) (Real.exp_pos B)) (fun p => sliceDensity_mem v hB A P Q q p) h1
    (mul_nonneg zero_le_two hε) hrow hcol (fun z => u (rP z)) (fun z => t (rQ z))
    (hum.comp hrP) (htm.comp hrQ) hU2 hV2 (hU1.trans hu0)
  rw [← hlam, hUs, hVs, ← hcross] at hmain
  exact hmain

end SigmaModel.GapSplitVariance

namespace SigmaModel

open Gap GapSplitVariance

/-- `u.gap.tensor`, one split, P2:L6117–6135. -/
theorem GapSplitVariance.proof : GapSplitVariance.Stmt := by
  intro X _ _ v C c _ _ hinc A P Q hP hQ hPQ q ε hε h μ f hf
  obtain ⟨B, hB⟩ := energy_bounded v hinc.1
  have hwm : Measurable v.weight := (v.measurable_energy.neg.exp).ennreal_ofReal
  have hwb : ∀ z : v.Array, ENNReal.ofReal (Real.exp (-B)) ≤ v.weight z ∧
      v.weight z ≤ ENNReal.ofReal (Real.exp B) := by
    intro z
    have h2 := abs_le.mp (hB z)
    constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;>
      linarith [h2.1, h2.2]
  have hlo : 0 < ENNReal.ofReal (Real.exp (-B)) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hhi : ENNReal.ofReal (Real.exp B) < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨K, hK, hKe⟩ := ProbPrescribedKernel.proof (Site v.w v.w) (fun _ => X) (fun _ => v.base)
    v.weight _ _ hlo hhi hwm hwb
  have hprob : IsProbabilityMeasure μ := by
    have h2 : K (Finset.univ \ A) q = μ := hKe _ _
    rw [← h2]
    infer_instance
  have hread : ∀ S : v.Sites, Measurable fun (z : v.Array) (i : S) => z i := fun _ =>
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  -- The conditional variances are the variances under the finer prescribed laws.
  have hvar : ∀ R : v.Sites, R ⊆ A →
      condVar (MeasurableSpace.comap
          (fun (z : v.Array) (i : (Finset.univ \ A ∪ R : v.Sites)) => z i) inferInstance) f μ
        =ᵐ[μ] fun y => variance f (v.given (Finset.univ \ (A \ R)) y) := by
    intro R hR
    set S : v.Sites := Finset.univ \ A ∪ R with hS
    have hset : Finset.univ \ (A \ R) = S := by
      ext i
      by_cases hiR : i ∈ R
      · simp [hS, hiR]
      · simp [hS, hiR]
    rw [hset]
    let ext : (S → X) → v.Array := fun b i => if hi : i ∈ S then b ⟨i, hi⟩ else q i
    have hext : Measurable ext := by
      refine measurable_pi_iff.mpr fun i => ?_
      by_cases hi : i ∈ S
      · simpa only [ext, dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : S)
      · simp only [ext, dite_eq_right hi, measurable_const]
    have hinv : K S ∘ₘ μ = μ :=
      ProbPrescribedTower.proof (Site v.w v.w) (fun _ => X) (fun _ => v.base) v.weight _ _ hlo hhi
        hwm hwb (Finset.univ \ A) S Finset.subset_union_left q (K S) (fun y => hKe S y)
    have he : ∀ x : v.Array, K S x = (K S).comap ext hext (fun i : S => x i) := by
      intro x
      rw [Kernel.comap_apply, hKe, hKe]
      have h2 : probPatch S x = probPatch S (ext fun i : S => x i) :=
        Prescribed.patch_eq_of_agree S fun i hi => by simp [ext, hi]
      unfold probPrescribedLaw
      rw [h2]
    have hs : ∀ x : v.Array, ∀ᵐ y ∂K S x, (fun i : S => y i) = fun i : S => x i := by
      intro x
      have hm := Prescribed.measurable_patch_right S x
      rw [hKe, probPrescribedLaw,
        ae_map_iff (p := fun y : v.Array => (fun i : S => y i) = fun i : S => x i)
          hm.aemeasurable (hread S (measurableSet_singleton _))]
      exact ae_of_all _ fun w => funext fun i => by simp [probPatch, i.2]
    have hmain := condVar_ae_eq_variance_kernel (μ := μ) (K S) ((K S).comap ext hext)
      (hread S) hinv he hs hf
    simpa only [hKe, VertexLaw.given] using hmain
  have htwo := ProbTwoBlockVariance.proof v.Array μ
    (MeasurableSpace.comap
      (fun (z : v.Array) (i : (Finset.univ \ A ∪ P : v.Sites)) => z i) inferInstance)
    (MeasurableSpace.comap
      (fun (z : v.Array) (i : (Finset.univ \ A ∪ Q : v.Sites)) => z i) inferInstance)
    (2 * ε) (hread _).comap_le (hread _).comap_le (mul_nonneg zero_le_two hε)
    (fun u t hu ht hu2 ht2 hu0 _ =>
      abs_integral_mul_le v hB A P Q hP hQ hPQ q hε h hu ht hu2 ht2 hu0) f hf
  refine htwo.trans_eq (integral_congr_ae ?_)
  exact (hvar P hP).add (hvar Q hQ)

end SigmaModel
