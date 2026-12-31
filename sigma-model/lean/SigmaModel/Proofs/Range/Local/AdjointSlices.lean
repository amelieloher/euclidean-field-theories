module

public import SigmaModel.Proofs.FormCalc.PartialFibre.Proof
import all SigmaModel.Proofs.FormCalc.PartialFibre.Proof

/-!
# Conditional slices of the divergence (P2:L6526–L6528)

If `h = δ_Q Y` in the ambient law, then almost every slice at fixed spins off `Q` has the divergence
`h` in the conditional law. The tests are products of a smooth function in `Q` from one countable
core and a polynomial in the spins off `Q`, as in `FormCalc.PartialFibre`.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.RangeLocal

open Bg FormCalc FormCalc.PartialFibre ConditionalWave

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (Q : Finset (Site t w))

omit [IsProbabilityMeasure μ] in
private theorem fibreRep_neg (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (Y : FormL2 μ) (h : FunL2 μ) :
    ∀ᵐ η ∂μ, ∀ (y : FormSp ℂ (condLaw β Q η) 1) (k : FormSp ℂ (condLaw β Q η) 0),
      IsClass y (fun q => oneArr fun (x : Q) i => Y (glue Q q η, (x : Site t w)) i) →
      IsClass k (fun q => funArr (h (glue Q q η))) →
      FibreRep Q (WithLp.toLp 2 (h, -Y)) η (WithLp.toLp 2 (k, -y)) := by
  have hneg := ConditionalWave.ae_glue hn Q hμ
    ((Measure.ae_ae_of_ae_prod (Lp.coeFn_neg Y)).mono fun q hq => Measure.ae_count_iff.mp hq)
  filter_upwards [hneg] with η hnegη
  intro y k hy hk
  let r : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (h, -Y)
  refine ⟨hk, ?_⟩
  filter_upwards [Lp.coeFn_neg y.val, hy, hnegη] with q hq hyq hYq
  change (-y.val) q = arr (gradientRead Q r η q)
  rw [hq, Pi.neg_apply, show y.val q = _ from hyq]
  apply PiLp.ext
  intro I
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v (I 0).2) (hYq (I 0).1)
  change (-Y) (glue Q q η, ((I 0).1 : Site t w)) (I 0).2 = -Y (glue Q q η, ((I 0).1 : Site t w)) (I 0).2 at h1
  change -(arr _ I) = _ * (-Y) (glue Q q η, ((I 0).1 : Site t w)) (I 0).2
  rw [h1, mul_neg]
  rfl

theorem slice_adjoint (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) {Y : FormL2 μ} {h : FunL2 μ}
    (hadj : GraphAdjoint (partialGraph μ (Q : Set (Site t w))) Y h) :
    ∀ᵐ η ∂μ, ∀ (y : FormSp ℂ (condLaw β Q η) 1) (k : FormSp ℂ (condLaw β Q η) 0),
      IsClass y (fun q => oneArr fun (x : Q) i => Y (glue Q q η, (x : Site t w)) i) →
      IsClass k (fun q => funArr (h (glue Q q η))) →
      GraphAdjoint (extGraph ℂ (condLaw β Q η) (fun _ => 1) 0) y k := by
  let r : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (h, -Y)
  have hr : r ∈ (partialGraph μ (Q : Set (Site t w)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    have h1 := hadj u hu
    rw [WithLp.prod_inner_apply]
    change ⟪h, u.fst⟫_ℂ + ⟪-Y, u.snd⟫_ℂ = 0
    rw [inner_neg_left, h1, add_neg_cancel]
  obtain ⟨a, ha⟩ := FibreFields.exists_common_core
    (𝕜 := ℂ) (ι := Q) (n := n) (p := 0) (fun _ => 1)
  have hzero := ae_all_iff.2 fun k =>
    conditional_integral_zero_of_exterior_polynomials Q hn β hμ
      (testPairing Q (Penalty.fullLocal (a k)) r)
      (measurable_testPairing Q _ _) (testPairing_memLp Q _ _)
      (integral_polynomial_pairing_zero Q _ r hr)
  filter_upwards [hzero, fibreRep_neg Q hn hμ Y h] with η hη hneg
  intro y k hy hk v hv
  let := isProbabilityMeasure_condLaw hn β Q η
  let u : WithLp 2 (FormSp ℂ (condLaw β Q η) 0 × FormSp ℂ (condLaw β Q η) 1) := WithLp.toLp 2 (k, -y)
  have hu : FibreRep Q r η u := hneg y k hy hk
  have hclosed : IsClosed {v | ⟪v, u⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hz : ⟪v, u⟫_ℂ = 0 := by
    refine closure_minimal ?_ hclosed (ha (condLaw β Q η) hv)
    rintro _ ⟨k, rfl⟩
    exact (fibre_inner Q hn (a k) η r u hu).trans (hη k)
  rw [WithLp.prod_inner_apply] at hz
  change ⟪v.fst, k⟫_ℂ + ⟪v.snd, -y⟫_ℂ = 0 at hz
  rw [inner_neg_right, ← sub_eq_add_neg, sub_eq_zero] at hz
  have hz' := congrArg (starRingEnd ℂ) hz
  rwa [inner_conj_symm, inner_conj_symm] at hz'

omit [IsProbabilityMeasure μ] in
private theorem pairing_test (F : LocalFun (Site t w) n) (r : WithLp 2 (FunL2 μ × FormL2 μ))
    (η : Config (Site t w) n) (q : Config Q n) :
    testPairing Q (Penalty.fullLocal (Penalty.localSmooth (PointDual.restrictTest Q η F))) r (glue Q q η) =
      ⟪F.val (glue Q q η), r.fst (glue Q q η)⟫_ℂ +
        ∑ x : Q, ⟪F.grad (glue Q q η) x, r.snd (glue Q q η, (x : Site t w))⟫_ℂ := by
  have hrestrict : Q.restrict (glue Q q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  have he : Penalty.extendLocal (Penalty.fullLocal (Penalty.localSmooth (PointDual.restrictTest Q η F))) =
      Penalty.extendLocal (PointDual.restrictTest Q η F) := by
    rw [Penalty.fullLocal_scalar, Penalty.localSmooth_scalar]
  have hv : (Penalty.fullLocal (Penalty.localSmooth (PointDual.restrictTest Q η F))).val q =
      F.val (glue Q q η) := by
    rw [← Penalty.extendLocal_val, he, Penalty.extendLocal_val, PointDual.restrictTest_val]
  have hg (x : Q) : (Penalty.fullLocal (Penalty.localSmooth (PointDual.restrictTest Q η F))).grad q x =
      F.grad (glue Q q η) x := by
    apply PiLp.ext
    intro i
    rw [← Penalty.extendLocal_grad, he, Penalty.extendLocal_grad, PointDual.restrictTest_grad]
  unfold testPairing
  rw [hrestrict, hv]
  simp_rw [hg]

/-- The converse: conditional divergences on almost all slices give the ambient divergence. -/
theorem adjoint_of_slices (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) {Y : FormL2 μ} {h : FunL2 μ}
    (hY : WaveLayer.siteMask (Q : Set (Site t w)) Y = Y)
    (hs : ∀ᵐ η ∂μ, ∃ (y : FormSp ℂ (condLaw β Q η) 1) (k : FormSp ℂ (condLaw β Q η) 0),
      IsClass y (fun q => oneArr fun (x : Q) i => Y (glue Q q η, (x : Site t w)) i) ∧
      IsClass k (fun q => funArr (h (glue Q q η))) ∧
      GraphAdjoint (extGraph ℂ (condLaw β Q η) (fun _ => 1) 0) y k) :
    GraphAdjoint (gradGraph μ) Y h := by
  classical
  refine WaveLayer.partial_adjoint_full (Q : Set (Site t w)) Y h hY ?_
  let r : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (h, -Y)
  have hr : partialGraph μ (Q : Set (Site t w)) ≤ (ℂ ∙ r)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_orthogonal _)
    rintro b ⟨F, hF, hD⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    let Θ (q : Config (Site t w) n) : ℂ := ⟪F.val q, r.fst q⟫_ℂ +
      ∑ x : Q, ⟪F.grad q x, r.snd (q, (x : Site t w))⟫_ℂ
    have hi := L2.integrable_inner (𝕜 := ℂ) b.snd r.snd
    have hsum : (fun q => ⟪b.fst q, r.fst q⟫_ℂ + ∫ x, ⟪b.snd (q, x), r.snd (q, x)⟫_ℂ ∂Measure.count) =ᵐ[μ] Θ := by
      filter_upwards [hF, Measure.ae_ae_of_ae_prod hD, hi.prod_right_ae] with q hq hdq hqi
      have hdq' := Measure.ae_count_iff.mp hdq
      rw [hq, integral_countable hqi]
      simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, Θ]
      congr 1
      have hsupport : Function.support (fun x : Site t w => ⟪b.snd (q, x), r.snd (q, x)⟫_ℂ) ⊆
          (Q : Set (Site t w)) := by
        intro x hx
        by_contra hn
        exact hx (by simp [hdq' x, hn])
      rw [← tsum_subtype_eq_of_support_subset hsupport, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : (x : Site t w) ∈ (Q : Set (Site t w)) := x.property
      rw [hdq' x, ite_eq_left hx]
    have hint : Integrable Θ μ :=
      ((L2.integrable_inner b.fst r.fst).add hi.integral_prod_left).congr hsum
    have he : ⟪b, r⟫_ℂ = ∫ q, Θ q ∂μ := by
      rw [WithLp.prod_inner_apply]
      change ⟪b.fst, r.fst⟫_ℂ + ⟪b.snd, r.snd⟫_ℂ = _
      rw [L2.inner_def, L2.inner_def, integral_prod _ hi,
        ← integral_add (L2.integrable_inner b.fst r.fst) hi.integral_prod_left]
      exact integral_congr_ae hsum
    rw [he, ← (CondLawFubini.proof n t w hn β μ Q hμ ℂ Θ hint).2.2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs, fibreRep_neg Q hn hμ Y h] with η hη hneg
    obtain ⟨y, k, hy, hk, hadj⟩ := hη
    let := isProbabilityMeasure_condLaw hn β Q η
    let a := Penalty.localSmooth (PointDual.restrictTest Q η F)
    have h1 := fibre_inner Q hn a η r _ (hneg y k hy hk)
    have h2 := hadj _ (FibreFields.testPair_class (condLaw β Q η) (fun _ => 1) a).2.2
    have h3 : ∫ q, Θ (glue Q q η) ∂condLaw β Q η =
        ⟪FibreFields.testPair (condLaw β Q η) (fun _ => 1) a,
          (WithLp.toLp 2 (k, -y) : WithLp 2 (FormSp ℂ (condLaw β Q η) 0 × FormSp ℂ (condLaw β Q η) 1))⟫_ℂ := by
      rw [h1]
      exact integral_congr_ae (.of_forall fun q => (pairing_test Q F r η q).symm)
    change ∫ q, Θ (glue Q q η) ∂condLaw β Q η = 0
    rw [h3, WithLp.prod_inner_apply]
    change ⟪(FibreFields.testPair (condLaw β Q η) (fun _ => 1) a).fst, k⟫_ℂ +
      ⟪(FibreFields.testPair (condLaw β Q η) (fun _ => 1) a).snd, -y⟫_ℂ = 0
    have h4 := congrArg (starRingEnd ℂ) h2
    rw [inner_conj_symm, inner_conj_symm] at h4
    rw [inner_neg_right, h4, add_neg_cancel]
  intro b hb
  have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hr hb)
  rw [WithLp.prod_inner_apply] at h1
  change ⟪h, b.fst⟫_ℂ + ⟪-Y, b.snd⟫_ℂ = 0 at h1
  rwa [inner_neg_left, ← sub_eq_add_neg, sub_eq_zero] at h1

end SigmaModel.RangeLocal
