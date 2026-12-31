module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Smooth averages with locally bounded integrated jets
Used for the scalar heat equation (P2:L2616, L2635).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.EuclidHeatTools

section Measurability

variable {Ω E G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

omit [FiniteDimensional ℝ E] in
private theorem measurable_fderiv_apply_family {F : E → Ω → G}
    (hm : ∀ x, Measurable (F x)) (hd : ∀ ξ, Differentiable ℝ (F · ξ))
    (x v : E) : Measurable (fun ξ => fderiv ℝ (F · ξ) x v) := by
  let c (n : ℕ) := (n : ℝ) + 1
  have hcn (n : ℕ) : ‖c n‖ = (n : ℝ) + 1 := Real.norm_of_nonneg (by positivity)
  have hct : Tendsto (fun n => ‖c n‖) atTop atTop := by
    simp_rw [hcn]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply measurable_of_tendsto_metrizable
    (f := fun n ξ => c n • (F (x + (c n)⁻¹ • v) ξ - F x ξ))
  · intro n
    exact ((hm _).sub (hm _)).const_smul _
  · exact tendsto_pi_nhds.mpr fun ξ => (hd ξ x).hasFDerivAt.lim v hct

theorem measurable_fderiv_family {F : E → Ω → G}
    (hm : ∀ x, Measurable (F x)) (hd : ∀ ξ, Differentiable ℝ (F · ξ))
    (x : E) : Measurable (fun ξ => fderiv ℝ (F · ξ) x) := by
  let basis := Module.finBasis ℝ E
  have he : (fun ξ => fderiv ℝ (F · ξ) x) = fun ξ => ∑ i,
      ContinuousLinearMap.smulRightL ℝ E G (LinearMap.toContinuousLinearMap (basis.coord i))
        (fderiv ℝ (F · ξ) x (basis i)) := by
    funext ξ
    refine ContinuousLinearMap.coe_injective (basis.ext fun k => ?_)
    simp [Finsupp.single_apply]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E G _).continuous.measurable.comp
      (measurable_fderiv_apply_family hm hd x (basis i))

end Measurability

section FiniteMeasurability

variable {Ω E G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]

/-- Sectionwise measurability of all jets of smooth random maps in finite dimensions. -/
theorem stronglyMeasurable_jet_family {F : E → Ω → G} (hm : ∀ x, Measurable (F x))
    (hs : ∀ ξ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (F · ξ)) (r : ℕ) (x : E) :
    StronglyMeasurable (fun ξ => iteratedFDeriv ℝ r (F · ξ) x) := by
  induction r generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp_stronglyMeasurable
      (hm x).stronglyMeasurable
  | succ r ih =>
    let M := E [×r]→L[ℝ] G
    let _ : FiniteDimensional ℝ M := FiniteDimensional.of_injective
      ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
    borelize M
    have hM : ∀ y, Measurable (fun ξ => iteratedFDeriv ℝ r (F · ξ) y) :=
      fun y => (ih y).measurable
    have hd (ξ : Ω) : Differentiable ℝ (iteratedFDeriv ℝ r (F · ξ)) :=
      (hs ξ).differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top r)
    have he := measurable_fderiv_family hM hd x
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let c := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) G).symm
    exact c.continuous.comp_stronglyMeasurable he.stronglyMeasurable

end FiniteMeasurability

section Integral

variable {Ω E G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integral_line {F : E → Ω → G} {D : E → Ω → E →L[ℝ] G}
    (hf : ∀ ξ x, HasFDerivAt (F · ξ) (D x ξ) x)
    (hc : ∀ ξ, Continuous (D · ξ))
    (hm : ∀ x, StronglyMeasurable (D x))
    {x y : E} (hF : Integrable (F x) μ) (hG : Integrable (F y) μ)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, Integrable (D (x + u • (y-x))) μ)
    {C : ℝ}
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, (∫ ξ, ‖D (x + u • (y-x)) ξ‖ ∂μ) ≤ C) :
    (∫ ξ, F y ξ ∂μ) - (∫ ξ, F x ξ ∂μ) =
      ∫ u in (0 : ℝ)..1, (∫ ξ, D (x + u • (y-x)) ξ ∂μ) (y-x) := by
  let v := y-x
  let K (u : ℝ) ξ := D (x + u • v) ξ v
  have hkc ξ : Continuous (K · ξ) :=
    Continuous.clm_apply ((hc ξ).comp (continuous_const.add (continuous_id.smul
      continuous_const))) continuous_const
  have hkm u : StronglyMeasurable (K u) :=
    (ContinuousLinearMap.apply ℝ G v).continuous.comp_stronglyMeasurable (hm _)
  have hj := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hkc hkm
  have hki u (hu : u ∈ Icc (0 : ℝ) 1) : Integrable (K u) μ :=
    (hD u hu).apply_continuousLinearMap v
  have hkb u (hu : u ∈ Icc (0 : ℝ) 1) : (∫ ξ, ‖K u ξ‖ ∂μ) ≤ C * ‖v‖ := by
    calc
      _ ≤ ∫ ξ, ‖D (x + u • v) ξ‖ * ‖v‖ ∂μ :=
        integral_mono (hki u hu).norm ((hD u hu).norm.mul_const _)
          (fun ξ => (D (x + u • v) ξ).le_opNorm v)
      _ ≤ _ := by rw [integral_mul_const]; gcongr; exact hb u hu
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hint : Integrable (Function.uncurry K) (ν.prod μ) := by
    apply (integrable_prod_iff hj.aestronglyMeasurable).mpr
    have hae : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) 1 :=
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
        (fun _ hu => Ioc_subset_Icc_self hu)
    refine ⟨hae.mono hki, Integrable.of_bound hj.norm.integral_prod_right.aestronglyMeasurable
      (C * ‖v‖) (hae.mono fun u hu => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hkb u hu
  have hpath (ξ : Ω) : (∫ u in (0 : ℝ)..1, K u ξ) = F y ξ - F x ξ := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => F (x + u • v) ξ) (f' := fun u => K u ξ)
      (a := 0) (b := 1) (fun u _ => (hf ξ _).comp_hasDerivAt u
        (by simpa only [id_eq, one_smul] using
          ((hasDerivAt_id u).smul_const v).const_add x)) ((hkc ξ).intervalIntegrable 0 1)
    simpa [v, K] using he
  rw [← integral_sub hG hF]
  simp_rw [← hpath, intervalIntegral.integral_of_le zero_le_one]
  change (∫ ξ, ∫ u, K u ξ ∂ν ∂μ) = ∫ u, (∫ ξ, D (x+u • v) ξ ∂μ) v ∂ν
  have hs : Integrable (Function.uncurry fun ξ u => K u ξ) (μ.prod ν) := hint.swap
  rw [integral_integral_swap hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
  exact (ContinuousLinearMap.integral_apply (hD u (Ioc_subset_Icc_self hu)) v).symm

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem average_lipschitz {F : E → Ω → G} {D : E → Ω → E →L[ℝ] G}
    (hf : ∀ ξ x, HasFDerivAt (F · ξ) (D x ξ) x)
    (hc : ∀ ξ, Continuous (D · ξ))
    (hm : ∀ x, StronglyMeasurable (D x))
    (hF : ∀ x, Integrable (F x) μ) (hD : ∀ x, Integrable (D x) μ)
    {x y : E} {C : ℝ}
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, (∫ ξ, ‖D (x+u • (y-x)) ξ‖ ∂μ) ≤ C) :
    ‖(∫ ξ, F y ξ ∂μ) - ∫ ξ, F x ξ ∂μ‖ ≤ C * ‖y-x‖ := by
  rw [integral_line hf hc hm
    (hF x) (hF y) (fun u _ => hD _) hb]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ‖y-x‖) ?_).trans_eq (by simp)
  intro u hu
  rw [uIoc_of_le zero_le_one] at hu
  exact ((∫ ξ, D (x + u • (y-x)) ξ ∂μ : E →L[ℝ] G).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans
      (hb u (Ioc_subset_Icc_self hu))) (norm_nonneg _))

private structure AverageData (F : E → Ω → G) (D : E → Ω → E →L[ℝ] G) where
  derivative : ∀ ξ x, HasFDerivAt (F · ξ) (D x ξ) x
  continuous : ∀ ξ, Continuous (D · ξ)
  measurable : ∀ x, StronglyMeasurable (D x)
  integrable_fun : ∀ x, Integrable (F x) μ
  integrable_deriv : ∀ x, Integrable (D x) μ
  bound : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖y-x‖ ≤ 1 → (∫ ξ, ‖D y ξ‖ ∂μ) ≤ C

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem averageData_lipschitz {F : E → Ω → G} {D : E → Ω → E →L[ℝ] G}
    (H : AverageData (μ := μ) F D) (x : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖y-x‖ ≤ 1 →
      ‖(∫ ξ, F y ξ ∂μ) - ∫ ξ, F x ξ ∂μ‖ ≤ C * ‖y-x‖ := by
  obtain ⟨C,hC,hb⟩ := H.bound x
  refine ⟨C,hC,fun y hy => average_lipschitz H.derivative H.continuous H.measurable
    H.integrable_fun H.integrable_deriv (C := C) (fun u hu => hb _ ?_)⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1]
  exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans (by simpa using hy)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem averageData_continuous {F : E → Ω → G} {D : E → Ω → E →L[ℝ] G}
    (H : AverageData (μ := μ) F D) : Continuous (fun x => ∫ ξ, F x ξ ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C,hC,hb⟩ := averageData_lipschitz H x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (C+1)), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  refine (hb y ((lt_min_iff.mp hy).1.le)).trans_lt ?_
  have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (lt_min_iff.mp hy).2
  nlinarith [norm_nonneg (y-x)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem averageData_hasFDerivAt {F : E → Ω → G}
    {D : E → Ω → E →L[ℝ] G}
    (H : AverageData (μ := μ) F D) (hc : Continuous (fun y => ∫ ξ, D y ξ ∂μ))
    (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, ‖y-x‖ ≤ 1 → ‖(∫ ξ, D y ξ ∂μ) - ∫ ξ, D x ξ ∂μ‖ ≤ C * ‖y-x‖) :
    HasFDerivAt (fun y => ∫ ξ, F y ξ ∂μ) (∫ ξ, D x ξ ∂μ) x := by
  obtain ⟨A,hA,ha⟩ := H.bound x
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min 1 (ε/(C+1)), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hx : ‖y-x‖ ≤ 1 := (lt_min_iff.mp hy).1.le
  let v := y-x
  have hseg (u : ℝ) (hu : u ∈ Icc 0 1) : ‖x+u • v-x‖ ≤ ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1]
    simpa using mul_le_mul_of_nonneg_right hu.2 (norm_nonneg v)
  have hline := integral_line H.derivative H.continuous H.measurable
    (H.integrable_fun x) (H.integrable_fun y)
    (fun u _ => H.integrable_deriv _) (C := A)
    (fun u hu => ha _ ((hseg u hu).trans hx))
  rw [hline]
  have hcont : Continuous (fun u : ℝ => (∫ ξ, D (x+u • v) ξ ∂μ) v) :=
    Continuous.clm_apply (hc.comp (continuous_const.add
      (continuous_id.smul continuous_const))) continuous_const
  have he : (∫ ξ, D x ξ ∂μ) v = ∫ _u in (0 : ℝ)..1, (∫ ξ, D x ξ ∂μ) v := by simp
  change ‖(∫ u in (0 : ℝ)..1, (∫ ξ, D (x+u • v) ξ ∂μ) v) -
    (∫ ξ, D x ξ ∂μ) v‖ ≤ ε * ‖v‖
  rw [he, ← intervalIntegral.integral_sub (hcont.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε * ‖v‖) ?_).trans_eq (by simp)
  intro u hu
  rw [uIoc_of_le zero_le_one] at hu
  have hs := hseg u (Ioc_subset_Icc_self hu)
  have hb' := hb (x+u • v) (hs.trans hx)
  have hsmall : C * ‖v‖ ≤ ε := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (lt_min_iff.mp hy).2
    nlinarith [norm_nonneg v]
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hb'.trans
      ((mul_le_mul_of_nonneg_left hs hC).trans hsmall)) (norm_nonneg _))


end Integral

section Jets

variable {Ω E G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

private structure JetAverageData (F : E → Ω → G) where
  smooth : ∀ ξ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (F · ξ)
  measurable : ∀ r x, StronglyMeasurable (fun ξ => iteratedFDeriv ℝ r (F · ξ) x)
  integrable : ∀ r x, Integrable (fun ξ => iteratedFDeriv ℝ r (F · ξ) x) μ
  bound : ∀ r x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖y-x‖ ≤ 1 →
    (∫ ξ, ‖iteratedFDeriv ℝ r (F · ξ) y‖ ∂μ) ≤ C

private noncomputable def jetCurry (r : ℕ) :
    (E [×(r+1)]→L[ℝ] G) ≃ₗᵢ[ℝ] E →L[ℝ] (E [×r]→L[ℝ] G) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) G

omit [IsFiniteMeasure μ] [CompleteSpace G] in
private theorem jet_average_data {F : E → Ω → G}
    (H : JetAverageData (μ := μ) F) (r : ℕ) :
    AverageData (μ := μ) (fun x ξ => iteratedFDeriv ℝ r (F · ξ) x)
      (fun x ξ => (jetCurry (E := E) (G := G) r) (iteratedFDeriv ℝ (r+1) (F · ξ) x)) := by
  let L : (E [×(r+1)]→L[ℝ] G) →L[ℝ] E →L[ℝ] (E [×r]→L[ℝ] G) :=
    (jetCurry r).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_, ?_, H.integrable r, ?_, ?_⟩
  · intro ξ x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    change HasFDerivAt _ ((jetCurry (E := E) (G := G) r)
      ((jetCurry (E := E) (G := G) r).symm (fderiv ℝ (iteratedFDeriv ℝ r (F · ξ)) x))) x
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hr : (r : WithTop ENat) < ↑(⊤ : ENat) := by exact_mod_cast ENat.natCast_lt_top r
    exact ((H.smooth ξ).differentiable_iteratedFDeriv hr x).hasFDerivAt
  · intro ξ
    change Continuous (fun x => L (iteratedFDeriv ℝ (r+1) (F · ξ) x))
    exact L.continuous.comp ((H.smooth ξ).continuous_iteratedFDeriv (m := r+1) (by simp))
  · intro x
    change StronglyMeasurable (fun ξ => L (iteratedFDeriv ℝ (r+1) (F · ξ) x))
    exact L.continuous.comp_stronglyMeasurable (H.measurable (r+1) x)
  · intro x
    refine (H.integrable (r+1) x).norm.mono'
      ?_ (ae_of_all _ fun ξ => ?_)
    · exact (L.continuous.comp_stronglyMeasurable (H.measurable (r+1) x)).aestronglyMeasurable
    · exact ((jetCurry (E := E) (G := G) r).norm_map _).le
  · intro x
    obtain ⟨C,hC,hb⟩ := H.bound (r+1) x
    exact ⟨C,hC,fun y hy => by simpa only [(jetCurry r).norm_map] using hb y hy⟩

private theorem jet_average_deriv {F : E → Ω → G}
    (H : JetAverageData (μ := μ) F) (r : ℕ) (x : E) :
    HasFDerivAt (fun y => ∫ ξ, iteratedFDeriv ℝ r (F · ξ) y ∂μ)
      ((jetCurry (E := E) (G := G) r) (∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) x ∂μ)) x := by
  let L : (E [×(r+1)]→L[ℝ] G) →L[ℝ] E →L[ℝ] (E [×r]→L[ℝ] G) :=
    (jetCurry r).toContinuousLinearEquiv.toContinuousLinearMap
  have he (y : E) := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
    (F := E →L[ℝ] E [×r]→L[ℝ] G) (jetCurry (E := E) (G := G) r).toContinuousLinearEquiv
    (fun ξ => iteratedFDeriv ℝ (r+1) (F · ξ) y)
  change ∀ y, (∫ ξ, (jetCurry (E := E) (G := G) r)
      (iteratedFDeriv ℝ (r+1) (F · ξ) y) ∂μ) =
    (jetCurry (E := E) (G := G) r) (∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) y ∂μ) at he
  have hc : Continuous (fun y => ∫ ξ, (jetCurry (E := E) (G := G) r)
      (iteratedFDeriv ℝ (r+1) (F · ξ) y) ∂μ) := by
    simp_rw [he]
    exact L.continuous.comp (averageData_continuous (jet_average_data H (r+1)))
  obtain ⟨C,hC,hb⟩ := averageData_lipschitz (jet_average_data H (r+1)) x
  have h := averageData_hasFDerivAt (jet_average_data H r) hc x hC (fun y hy => by
    change ‖(∫ ξ, (jetCurry (E := E) (G := G) r)
      (iteratedFDeriv ℝ (r+1) (F · ξ) y) ∂μ) -
      (∫ ξ, (jetCurry (E := E) (G := G) r)
      (iteratedFDeriv ℝ (r+1) (F · ξ) x) ∂μ)‖ ≤ _
    rw [he y, he x]
    change ‖L (∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) y ∂μ) -
      L (∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) x ∂μ)‖ ≤ _
    rw [← L.map_sub]
    change ‖(jetCurry (E := E) (G := G) r)
      ((∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) y ∂μ) -
        ∫ ξ, iteratedFDeriv ℝ (r+1) (F · ξ) x ∂μ)‖ ≤ _
    rw [(jetCurry (E := E) (G := G) r).norm_map]
    exact hb y hy)
  rw [he] at h
  exact h

private theorem integral_jet_identity {F : E → Ω → G}
    (H : JetAverageData (μ := μ) F) (r : ℕ) (x : E) :
    iteratedFDeriv ℝ r (fun y => ∫ ξ, F y ξ ∂μ) x =
      ∫ ξ, iteratedFDeriv ℝ r (F · ξ) x ∂μ := by
  induction r generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let c := (continuousMultilinearCurryFin0 ℝ E G).symm
    let L := c.toContinuousLinearEquiv.toContinuousLinearMap
    have hi : Integrable (F x) μ := by
      let M := (continuousMultilinearCurryFin0 ℝ E G).toContinuousLinearEquiv.toContinuousLinearMap
      have h := M.integrable_comp (H.integrable 0 x)
      have he (ξ : Ω) : M (iteratedFDeriv ℝ 0 (F · ξ) x) = F x ξ := by
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact (continuousMultilinearCurryFin0 ℝ E G).apply_symm_apply _
      simp_rw [he] at h
      exact h
    exact (L.integral_comp_comm hi).symm
  | succ r ihr =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ihr]
    rw [(jet_average_deriv H r x).fderiv]
    exact (jetCurry r).symm_apply_apply _

/-- Smoothness and differentiation of the average of smooth functions when every
jet is integrable and its integral norm is locally bounded uniformly in the argument. -/
theorem smooth_integral_of_jet_bounds {F : E → Ω → G}
    (hs : ∀ ξ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (F · ξ))
    (hm : ∀ r x, StronglyMeasurable (fun ξ => iteratedFDeriv ℝ r (F · ξ) x))
    (hi : ∀ r x, Integrable (fun ξ => iteratedFDeriv ℝ r (F · ξ) x) μ)
    (hb : ∀ r x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖y-x‖ ≤ 1 →
      (∫ ξ, ‖iteratedFDeriv ℝ r (F · ξ) y‖ ∂μ) ≤ C) :
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun x => ∫ ξ, F x ξ ∂μ) ∧
      ∀ r x, iteratedFDeriv ℝ r (fun y => ∫ ξ, F y ξ ∂μ) x =
        ∫ ξ, iteratedFDeriv ℝ r (F · ξ) x ∂μ := by
  let H : JetAverageData (μ := μ) F := ⟨hs,hm,hi,hb⟩
  refine ⟨?_, integral_jet_identity H⟩
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨fun r _ => ?_,fun r _ => ?_⟩
  · simp_rw [integral_jet_identity H]
    exact averageData_continuous (jet_average_data H r)
  · simp_rw [integral_jet_identity H]
    exact fun x => (jet_average_deriv H r x).differentiableAt

end Jets

end SigmaModel.EuclidHeatTools


