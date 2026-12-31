module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Defs.SHF.Measurements
public import KPZ.Proofs.SHF.Measurements.CovIdentity
import KPZ.Proofs.SHF.Measurements.SpreadPath
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# `κ_T` as a mean conditional covariance (Step 2 of Proposition 5.3, the limit identity)

Source: `paper-shf/sections/05-coupling.tex:91` (Step 2 of the proof of Proposition 5.3): "By
Corollary 4.2, given `ν_0` the pairs `(F_T(ν^i_T,0), F_T(ν^i_T,y))`, `i = 1,2`, are independent
with the same law, and they are square integrable. So `½E[U(0)U(y) | ν_0]` is the conditional
covariance."

For two futures (`IsTwoFutures`) with an evolution map `Ψ` (`IsEvolutionMap`), and
`F_b(ν^1_T, 0), F_b(ν^1_T, y)` square integrable,
`κ = ½E[(F_b(ν^1_T,0) - F_b(ν^2_T,0))(F_b(ν^1_T,y) - F_b(ν^2_T,y))]
   = E[(X_0 - E[X_0|ν_0])(X_y - E[X_y|ν_0])]` with `X_x = F_b(ν^1_T, x)`
(`futureCovariance_eq_condCov`).

Auxiliary facts: the pairings of a random flow are measurable (`measurable_flowPairings`); equal
finite-dimensional laws give equal laws on `ℝ^J` (`map_eq_of_sameFddLaw`); the law of
`(ν_0, Z^1, Z^2)` is the product of the laws (`map_eq_prod_of_isTwoFutures`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.MeasurementsProof

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The pairings of a random flow are measurable. -/
theorem measurable_flowPairings {Z : Flow Ω} (hZ : IsRandomFlow Z) (q : FlowTest) :
    Measurable (flowPairings Z q) := by
  have hlt : q.1.1 < q.1.2.1 := q.2
  set f : C_c(Plane × Plane, ℝ) := q.1.2.2
  have hf : Continuous f := f.continuous
  have hpos : Measurable fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂(Z q.1.1 q.1.2.1 ω)).toReal :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.measurable)).comp
      (hZ.measurable _ _)).ennreal_toReal
  have hneg : Measurable fun ω => (∫⁻ z, ENNReal.ofReal (-f z) ∂(Z q.1.1 q.1.2.1 ω)).toReal :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg.measurable)).comp
      (hZ.measurable _ _)).ennreal_toReal
  have heq : flowPairings Z q = fun ω =>
      (∫⁻ z, ENNReal.ofReal (f z) ∂(Z q.1.1 q.1.2.1 ω)).toReal -
        (∫⁻ z, ENNReal.ofReal (-f z) ∂(Z q.1.1 q.1.2.1 ω)).toReal := by
    funext ω
    have := hZ.locallyFinite _ _ hlt ω
    have hi : Integrable f (Z q.1.1 q.1.2.1 ω) :=
      hf.integrable_of_hasCompactSupport f.hasCompactSupport
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [heq]
  exact hpos.sub hneg

/-- All pairings of a random flow, as one random element of `ℝ^FlowTest`. -/
theorem measurable_flowPairings_pi {Z : Flow Ω} (hZ : IsRandomFlow Z) :
    Measurable fun ω (q : FlowTest) => flowPairings Z q ω :=
  measurable_pi_iff.2 fun q => measurable_flowPairings hZ q

/-- Equal finite-dimensional laws give equal laws on the product `ℝ^J`. -/
theorem map_eq_of_sameFddLaw {J Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : J → Ω₁ → ℝ} {X₂ : J → Ω₂ → ℝ} (h₁ : ∀ j, Measurable (X₁ j))
    (h₂ : ∀ j, Measurable (X₂ j)) (h : SameFddLaw P₁ X₁ P₂ X₂) :
    P₁.map (fun ω j => X₁ j ω) = P₂.map (fun ω j => X₂ j ω) := by
  have hm₁ : Measurable fun ω j => X₁ j ω := measurable_pi_iff.2 h₁
  have hm₂ : Measurable fun ω j => X₂ j ω := measurable_pi_iff.2 h₂
  have : IsProbabilityMeasure (P₁.map fun ω j => X₁ j ω) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P₂.map fun ω j => X₂ j ω) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).2 inferInstance
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : J => ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hC
  set e := s.equivFin
  have hj := h s.card (fun i => (e.symm i : J))
  set r : (Fin s.card → ℝ) → (s → ℝ) := fun g i => g (e i) with hr
  have hrm : Measurable r := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hpre₁ : (fun ω j => X₁ j ω) ⁻¹' cylinder s S =
      (fun ω (i : Fin s.card) => X₁ (e.symm i) ω) ⁻¹' (r ⁻¹' S) := by
    ext ω; simp only [cylinder, r, mem_preimage, Equiv.symm_apply_apply]; rfl
  have hpre₂ : (fun ω j => X₂ j ω) ⁻¹' cylinder s S =
      (fun ω (i : Fin s.card) => X₂ (e.symm i) ω) ⁻¹' (r ⁻¹' S) := by
    ext ω; simp only [cylinder, r, mem_preimage, Equiv.symm_apply_apply]; rfl
  have hf₁ : Measurable fun ω (i : Fin s.card) => X₁ (e.symm i) ω :=
    measurable_pi_iff.2 fun i => h₁ _
  have hf₂ : Measurable fun ω (i : Fin s.card) => X₂ (e.symm i) ω :=
    measurable_pi_iff.2 fun i => h₂ _
  rw [Measure.map_apply hm₁ (hS.cylinder), Measure.map_apply hm₂ (hS.cylinder), hpre₁, hpre₂,
    ← Measure.map_apply hf₁ (hrm hS), ← Measure.map_apply hf₂ (hrm hS), hj]

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The law of two futures.** For `IsTwoFutures` on `(Ω, P)` with starting measure `μ₀`, the
law of `(μ₀, Z^1, Z^2)` (the flows as elements of `ℝ^FlowTest`) is `m ⊗ λ ⊗ λ`, `λ` the law of
`Z^1`. -/
theorem map_eq_prod_of_isTwoFutures {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ν₀ : Ω₀ → Measure Plane} {Z : Flow Ω₀}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    {μ₀ : Ω → Measure Plane} {Z1 Z2 : Flow Ω} {ν1 ν2 : ℝ≥0 → Ω → Measure Plane}
    [IsProbabilityMeasure P₀] (hZ : IsRandomFlow Z)
    (h : IsTwoFutures P₀ ν₀ Z Ψ P μ₀ Z1 Z2 ν1 ν2) :
    P.map (fun ω => (μ₀ ω, ((fun q => flowPairings Z1 q ω), (fun q => flowPairings Z2 q ω)))) =
      (P.map μ₀).prod ((P.map fun ω q => flowPairings Z1 q ω).prod
        (P.map fun ω q => flowPairings Z1 q ω)) := by
  set W₁ : Ω → FlowTest → ℝ := fun ω q => flowPairings Z1 q ω
  set W₂ : Ω → FlowTest → ℝ := fun ω q => flowPairings Z2 q ω
  have hW₁ : Measurable W₁ := measurable_flowPairings_pi h.random_one
  have hW₂ : Measurable W₂ := measurable_flowPairings_pi h.random_two
  have hW₁σ : Measurable[flowSigma Z1 univ] W₁ := by
    let : MeasurableSpace Ω := flowSigma Z1 univ
    exact measurable_pi_iff.2 fun q =>
      (comap_measurable (flowPairings Z1 q)).mono (le_iSup₂ (f := fun q (_ : q ∈ univ) =>
        MeasurableSpace.comap (flowPairings Z1 q) inferInstance) q (mem_univ q)) le_rfl
  have hW₂σ : Measurable[flowSigma Z2 univ] W₂ := by
    let : MeasurableSpace Ω := flowSigma Z2 univ
    exact measurable_pi_iff.2 fun q =>
      (comap_measurable (flowPairings Z2 q)).mono (le_iSup₂ (f := fun q (_ : q ∈ univ) =>
        MeasurableSpace.comap (flowPairings Z2 q) inferInstance) q (mem_univ q)) le_rfl
  -- `W₁` and `W₂` have the same law (both have the law of `Z`)
  have hlaw : P.map W₂ = P.map W₁ :=
    (map_eq_of_sameFddLaw (measurable_flowPairings h.random_two)
      (measurable_flowPairings hZ) h.law_two).trans
    (map_eq_of_sameFddLaw (measurable_flowPairings h.random_one)
      (measurable_flowPairings hZ) h.law_one).symm
  -- `W₁ ⊥ W₂`
  have hind₁₂ : IndepFun W₁ W₂ P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h.indep_flows
      hW₁σ.comap_le) hW₂σ.comap_le
  -- `μ₀ ⊥ (W₁, W₂)`
  have hind₀ : IndepFun μ₀ (fun ω => (W₁ ω, W₂ ω)) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right h.indep_start ?_
    have h1 : Measurable[flowSigma Z1 univ ⊔ flowSigma Z2 univ] W₁ :=
      hW₁σ.mono le_sup_left le_rfl
    have h2 : Measurable[flowSigma Z1 univ ⊔ flowSigma Z2 univ] W₂ :=
      hW₂σ.mono le_sup_right le_rfl
    exact (h1.prodMk h2).comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map h.measurable_start.aemeasurable
      (hW₁.prodMk hW₂).aemeasurable).1 hind₀,
    (indepFun_iff_map_prod_eq_prod_map_map hW₁.aemeasurable hW₂.aemeasurable).1 hind₁₂, hlaw]

/-- `F_b(ν, y)` is a measurable function of the measure. -/
theorem measurable_measureHeight_fun (b : ℝ) (y : Plane) :
    Measurable fun ν : Measure Plane => measureHeight b ν y :=
  Real.measurable_log.comp (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    ((continuous_heatKernel_space b).comp
      (continuous_const.sub continuous_id)).measurable)).ennreal_toReal

/-- **(e.kappa.id), the identity** (Step 2 of Proposition 5.3): for two futures with an evolution
map, if `X_x = F_b(ν^1_t, x)` is square integrable at `x = 0` and `x = y`, then
`κ = ½E[(F_b(ν^1_t,0) - F_b(ν^2_t,0))(F_b(ν^1_t,y) - F_b(ν^2_t,y))]` is the mean conditional
covariance `E[(X_0 - E[X_0|ν_0])(X_y - E[X_y|ν_0])]`, and `F_b(ν^2_t, x)` is square integrable. -/
theorem futureCovariance_eq_condCov {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ν₀ : Ω₀ → Measure Plane} {Z : Flow Ω₀}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    {μ₀ : Ω → Measure Plane} {Z1 Z2 : Flow Ω} {ν1 ν2 : ℝ≥0 → Ω → Measure Plane}
    (hZ : IsRandomFlow Z) (h : IsTwoFutures P₀ ν₀ Z Ψ P μ₀ Z1 Z2 ν1 ν2) (hΨ : IsEvolutionMap Ψ)
    (t : ℝ≥0) (b : ℝ) (y : Plane)
    (h0 : MemLp (fun ω => measureHeight b (ν1 t ω) 0) 2 P)
    (hy : MemLp (fun ω => measureHeight b (ν1 t ω) y) 2 P) :
    MemLp (fun ω => measureHeight b (ν2 t ω) 0) 2 P ∧
    MemLp (fun ω => measureHeight b (ν2 t ω) y) 2 P ∧
    futureCovariance P (ν1 t) (ν2 t) b y =
      ∫ ω, (measureHeight b (ν1 t ω) 0 -
          P[fun ω => measureHeight b (ν1 t ω) 0 | MeasurableSpace.comap μ₀ inferInstance] ω) *
        (measureHeight b (ν1 t ω) y -
          P[fun ω => measureHeight b (ν1 t ω) y | MeasurableSpace.comap μ₀ inferInstance] ω)
        ∂P := by
  set W₁ : Ω → FlowTest → ℝ := fun ω q => flowPairings Z1 q ω
  set W₂ : Ω → FlowTest → ℝ := fun ω q => flowPairings Z2 q ω
  have hW₁ : Measurable W₁ := measurable_flowPairings_pi h.random_one
  have hW₂ : Measurable W₂ := measurable_flowPairings_pi h.random_two
  set Φ : Measure Plane × (FlowTest → ℝ) → ℝ := fun p => measureHeight b (Ψ t p) 0
  set Φ' : Measure Plane × (FlowTest → ℝ) → ℝ := fun p => measureHeight b (Ψ t p) y
  have hΦ : Measurable Φ := (measurable_measureHeight_fun b 0).comp (hΨ.measurable t)
  have hΦ' : Measurable Φ' := (measurable_measureHeight_fun b y).comp (hΨ.measurable t)
  -- the futures as functions of `(μ₀, W^i)`
  have e₁ : ∀ x, (fun ω => measureHeight b (ν1 t ω) x) =ᵐ[P]
      fun ω => measureHeight b (Ψ t (μ₀ ω, W₁ ω)) x := fun x =>
    (h.future_one t).mono fun ω hω => by simp only [hω, W₁]
  have e₂ : ∀ x, (fun ω => measureHeight b (ν2 t ω) x) =ᵐ[P]
      fun ω => measureHeight b (Ψ t (μ₀ ω, W₂ ω)) x := fun x =>
    (h.future_two t).mono fun ω hω => by simp only [hω, W₂]
  obtain ⟨hX₂, hY₂, hcov⟩ := twoFutures_cov h.measurable_start hW₁ hW₂
    (map_eq_prod_of_isTwoFutures hZ h) hΦ hΦ' (h0.ae_eq (e₁ 0)) (hy.ae_eq (e₁ y))
  refine ⟨hX₂.ae_eq (e₂ 0).symm, hY₂.ae_eq (e₂ y).symm, ?_⟩
  rw [futureCovariance]
  convert hcov using 1
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [e₁ 0, e₁ y, e₂ 0, e₂ y] with ω h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Φ, Φ']
  · refine integral_congr_ae ?_
    filter_upwards [e₁ 0, e₁ y, condExp_congr_ae (m := MeasurableSpace.comap μ₀ inferInstance)
      (e₁ 0), condExp_congr_ae (m := MeasurableSpace.comap μ₀ inferInstance) (e₁ y)]
      with ω h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Φ, Φ']

end KPZ.SHF.MeasurementsProof
