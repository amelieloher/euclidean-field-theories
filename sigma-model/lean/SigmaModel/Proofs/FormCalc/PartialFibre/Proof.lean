module

public import SigmaModel.Proofs.FormCalc.PartialFibre.Forward
public import SigmaModel.Proofs.FormCalc.PartialFibre.Pairings
public import SigmaModel.Proofs.FormCalc.PartialFibre.ExteriorDensity
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions

/-!
# PartialFibre (L7407–L7412)

The partial graph agrees with the conditional degree-zero graphs. The converse
uses orthogonality to smooth interior tests with exterior coefficients, and a
common countable graph core for all conditional laws.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

namespace SigmaModel.FormCalc.PartialFibre

open Bg FormCalc ConditionalWave

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "V" => WithLp 2 (FunL2 μ × FormL2 μ)
local notation "ν" => condLaw β Q
local notation "G" => partialGraph μ (Q : Set (Site t w))
local notation "C" => fun η => WithLp 2
  (FormSp ℂ (condLaw β Q η) 0 × FormSp ℂ (condLaw β Q η) 1)

private noncomputable def scalarRead (r : V) (η : Ω) (q : Config Q n) : Idx Q n 0 → ℂ :=
  funArr (r.fst (glue Q q η))

private noncomputable def gradientRead (r : V) (η : Ω) (q : Config Q n) : Idx Q n 1 → ℂ :=
  oneArr fun x i => r.snd (glue Q q η, (x : Site t w)) i

private def FibreRep (r : V) (η : Ω) (u : C η) : Prop :=
  IsClass u.fst (scalarRead Q r η) ∧ IsClass u.snd (gradientRead Q r η)

private theorem inner_zero_arr (a : Smooth ℂ Q n 0) (q : Config Q n) (z : ℂ) :
    ⟪arr (a.val q), arr (funArr z)⟫_ℂ = ⟪(Penalty.fullLocal a).val q, z⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [Penalty.smoothScalar_val, ← Penalty.fullLocal_scalar, Penalty.extendLocal_val]
  simp [arr, funArr]

private theorem inner_one_arr (a : Smooth ℂ Q n 0) (q : Config Q n)
    (d : Q → EuclideanSpace ℂ (Fin n)) :
    ⟪arr (a.ext (fun _ => 1) q), arr (oneArr fun x i => d x i)⟫_ℂ =
      ∑ x : Q, ⟪(Penalty.fullLocal a).grad q x, d x⟫_ℂ := by
  rw [PiLp.inner_apply]
  let e : Idx Q n 1 ≃ Q × Fin n :=
    { toFun := fun I => I 0
      invFun := fun j _ => j
      left_inv := fun I => funext fun k => congrArg I (Subsingleton.elim 0 k)
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  let J : Idx Q n 1 := fun _ => (x, i)
  change ⟪arr (a.ext (fun _ => 1) q) J, arr (oneArr fun x i => d x i) J⟫_ℂ = _
  rw [Penalty.smoothScalar_ext, ← Penalty.fullLocal_scalar]
  change ⟪fderiv ℝ (Penalty.extendLocal (Penalty.fullLocal a)) (ambient q) (frame q (x, i)),
    arr (oneArr fun x i => d x i) J⟫_ℂ = _
  rw [Penalty.extendLocal_grad]
  simp [arr, oneArr, J]

omit [IsProbabilityMeasure μ] in
private theorem fibre_inner (hn : 0 < n) (a : Smooth ℂ Q n 0) (η : Ω) (r : V)
    (u : C η) (hu : FibreRep Q r η u) :
    ⟪FibreFields.testPair (ν η) (fun _ => 1) a, u⟫_ℂ =
      ∫ q, testPairing Q (Penalty.fullLocal a) r (glue Q q η) ∂ν η := by
  let := isProbabilityMeasure_condLaw hn β Q η
  let b := FibreFields.testPair (ν η) (fun _ => 1) a
  obtain ⟨hba, hbd, _⟩ := FibreFields.testPair_class (ν η) (fun _ => 1) a
  rw [WithLp.prod_inner_apply]
  change ⟪b.fst.val, u.fst.val⟫_ℂ + ⟪b.snd.val, u.snd.val⟫_ℂ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hba, hbd, hu.1, hu.2] with q hq hqd hf hd
  change b.fst.val q = arr (a.val q) at hq
  change b.snd.val q = arr (a.ext (fun _ => 1) q) at hqd
  change u.fst.val q = arr (funArr (r.fst (glue Q q η))) at hf
  change u.snd.val q = arr (oneArr fun (x : Q) i => r.snd (glue Q q η, (x : Site t w)) i) at hd
  rw [hq, hqd, hf, hd, inner_zero_arr, inner_one_arr]
  have hrestrict : Q.restrict (glue Q q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  unfold testPairing
  rw [hrestrict]

private theorem fibre_orthogonal_zero (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ) (r : V) (hr : r ∈ Gᗮ) :
    ∀ᵐ η ∂μ, ∀ u : C η, FibreRep Q r η u →
      u ∈ extGraph ℂ (ν η) (fun _ => 1) 0 → u = 0 := by
  obtain ⟨a, ha⟩ := FibreFields.exists_common_core
    (𝕜 := ℂ) (ι := Q) (n := n) (p := 0) (fun _ => 1)
  have hzero := ae_all_iff.2 fun k =>
    conditional_integral_zero_of_exterior_polynomials Q hn β hμ
      (testPairing Q (Penalty.fullLocal (a k)) r)
      (measurable_testPairing Q _ _) (testPairing_memLp Q _ _)
      (integral_polynomial_pairing_zero Q _ r hr)
  filter_upwards [hzero] with η hη
  intro u hu hug
  let := isProbabilityMeasure_condLaw hn β Q η
  have hclosed : IsClosed {v : C η | ⟪v, u⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hz : ⟪u, u⟫_ℂ = 0 := by
    refine closure_minimal ?_ hclosed (ha (ν η) hug)
    rintro _ ⟨k, rfl⟩
    exact (fibre_inner Q hn (a k) η r u hu).trans (hη k)
  exact inner_self_eq_zero.mp hz

omit [IsProbabilityMeasure μ] in
private theorem fibre_sub (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (r s : V) :
    ∀ᵐ η ∂μ, ∀ u z : C η, FibreRep Q r η u → FibreRep Q s η z →
      FibreRep Q (r - s) η (u - z) := by
  have hf := ae_glue hn Q hμ (Lp.coeFn_sub r.fst s.fst)
  have hd := ae_glue hn Q hμ
    ((Measure.ae_ae_of_ae_prod (Lp.coeFn_sub r.snd s.snd)).mono
      fun q hq => Measure.ae_count_iff.mp hq)
  filter_upwards [hf, hd] with η hF hD
  intro u z hu hz
  constructor
  · filter_upwards [Lp.coeFn_sub u.fst.val z.fst.val, hu.1, hz.1, hF]
      with q hsub hU hZ hq
    change (u.fst.val - z.fst.val) q = arr (scalarRead Q (r - s) η q)
    rw [hsub, Pi.sub_apply, show u.fst.val q = arr (scalarRead Q r η q) from hU,
      show z.fst.val q = arr (scalarRead Q s η q) from hZ]
    apply PiLp.ext
    intro I
    simp [arr, scalarRead, funArr]
    exact hq.symm
  · filter_upwards [Lp.coeFn_sub u.snd.val z.snd.val, hu.2, hz.2, hD]
      with q hsub hU hZ hq
    change (u.snd.val - z.snd.val) q = arr (gradientRead Q (r - s) η q)
    rw [hsub, Pi.sub_apply, show u.snd.val q = arr (gradientRead Q r η q) from hU,
      show z.snd.val q = arr (gradientRead Q s η q) from hZ]
    apply PiLp.ext
    intro I
    simp [arr, gradientRead, oneArr, PiLp.sub_apply]
    exact congrArg (fun v : EuclideanSpace ℂ (Fin n) => v (I 0).2)
      (hq (I 0).1).symm

private theorem zero_of_zero_fibres (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (r : V) (hs : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → r.snd z = 0)
    (h : ∀ᵐ η ∂μ, FibreRep Q r η (0 : C η)) : r = 0 := by
  have hF : ENNReal.ofReal (‖r.fst‖ ^ 2) = 0 := by
    rw [lp_lintegral_sq, ← CostAdjoint.lintegral_cond Q hn hμ _
      ((Lp.stronglyMeasurable r.fst).measurable.norm.pow_const 2).ennreal_ofReal]
    calc
      _ = ∫⁻ η : Ω, (0 : ENNReal) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [h] with η hη
        have he := class_lintegral_sq hη.1
        simpa [scalarRead, scalarArray_norm_sq_raw] using he.symm
      _ = 0 := by simp
  have hD : ENNReal.ofReal (‖r.snd‖ ^ 2) = 0 := by
    rw [supported_array_norm Q r.snd hs, ← CostAdjoint.lintegral_cond Q hn hμ _
      ((GradientFibre.measurable_gradientArray Q r.snd).norm.pow_const 2).ennreal_ofReal]
    calc
      _ = ∫⁻ η : Ω, (0 : ENNReal) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [h] with η hη
        have he := class_lintegral_sq hη.2
        have e (q : Config Q n) : GradientFibre.gradientArray Q r.snd (glue Q q η) =
            arr (gradientRead Q r η q) := by
          apply PiLp.ext
          intro I
          simp [GradientFibre.gradientArray_apply, gradientRead, arr, oneArr]
        simp_rw [e]
        simpa using he.symm
      _ = 0 := by simp
  have hF₀ : r.fst = 0 := by
    rw [ENNReal.ofReal_eq_zero] at hF
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg r.fst])
  have hD₀ : r.snd = 0 := by
    rw [ENNReal.ofReal_eq_zero] at hD
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg r.snd])
  apply WithLp.ofLp_injective 2
  exact Prod.ext hF₀ hD₀

private theorem supported_of_partial (r : V) (hr : r ∈ G) :
    ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → r.snd z = 0 := by
  have hm := WaveLayer.partial_supported (Q : Set (Site t w)) r hr
  filter_upwards [WaveLayer.siteMask_ae (Q : Set (Site t w)) r.snd] with z hz hzn
  rw [hm] at hz
  have h' : z.2 ∉ (Q : Set (Site t w)) := hzn
  simpa [h'] using hz

private theorem partial_of_fibres (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (v : V) (hs : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → v.snd z = 0)
    (hv : ∀ᵐ η ∂μ, ∃ u : C η, FibreRep Q v η u ∧
      u ∈ extGraph ℂ (ν η) (fun _ => 1) 0) : v ∈ G := by
  let P := G
  let : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p := P.starProjection v
  have hp : p ∈ G := P.starProjection_apply_mem v
  let r := v - p
  have hr : r ∈ Gᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hps := supported_of_partial Q p hp
  have hrs : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → r.snd z = 0 := by
    filter_upwards [hs, hps, Lp.coeFn_sub v.snd p.snd] with z hz hpz hsub hzn
    change (v.snd - p.snd) z = 0
    rw [hsub, Pi.sub_apply, hz hzn, hpz hzn, sub_zero]
  have hpf : ∀ᵐ η ∂μ, ∃ u : C η, FibreRep Q p η u ∧
      u ∈ extGraph ℂ (ν η) (fun _ => 1) 0 := by
    filter_upwards [restrict_partial hn β Q hμ p.fst p.snd
      (show WithLp.toLp 2 (p.fst, p.snd) ∈ G from hp)] with η hη
    exact ⟨WithLp.toLp 2 (cls (ν η) (scalarRead Q p η),
      cls (ν η) (gradientRead Q p η)), ⟨hη.1, hη.2.1⟩, hη.2.2⟩
  have hzero : ∀ᵐ η ∂μ, FibreRep Q r η (0 : C η) := by
    filter_upwards [hv, hpf, fibre_sub Q hn hμ v p, fibre_orthogonal_zero Q hn hμ r hr]
      with η hV hP hsub horth
    obtain ⟨u, hu, hug⟩ := hV
    obtain ⟨z, hz, hzg⟩ := hP
    have he := hsub u z hu hz
    have hZ := horth (u - z) he (Submodule.sub_mem _ hug hzg)
    simpa only [hZ] using he
  have hrzero := zero_of_zero_fibres Q hn hμ r hrs hzero
  have hvp : v = p := sub_eq_zero.mp hrzero
  exact hvp.symm ▸ hp

end SigmaModel.FormCalc.PartialFibre

namespace SigmaModel.FormCalc

open Bg PartialFibre

theorem PartialFibre.proof : PartialFibre.Stmt := by
  intro n t w hn β μ _ Q hμ F d
  constructor
  · intro h
    exact ⟨supported_of_partial Q (WithLp.toLp 2 (F, d)) h,
      restrict_partial hn β Q hμ F d h⟩
  · rintro ⟨hs, hF⟩
    let v : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (F, d)
    apply partial_of_fibres Q hn hμ v hs
    filter_upwards [hF] with η hη
    exact ⟨WithLp.toLp 2 (cls (condLaw β Q η) (scalarRead Q v η),
      cls (condLaw β Q η) (gradientRead Q v η)), ⟨hη.1, hη.2.1⟩, hη.2.2⟩

end SigmaModel.FormCalc
