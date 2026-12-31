module

public import KPZ.Proofs.SHF.TheoremE.NZero
public import KPZ.Proofs.SHF.TheoremE.Measurable
public import KPZ.Statements.Window
import KPZ.Proofs.SHF.JunctionMulti
import KPZ.Proofs.SHF.Polymer.MassPos.Prelimit
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The polymer of the mollified equation for a general cutoff, and (e.N), (e.N.junction)

Source: `paper-shf/sections/07-polymer.tex:21-33` ((e.N), (e.N.junction)), for the plane equation
with cutoff `d` and strength `v` in the window `𝔉(C₀)` (Corollary 3.5 holds there).

This file repeats the results of `TheoremE/PolymerSplit.lean`, `TheoremE/Measurable.lean` and
`TheoremE/NZero.lean`, which are stated for the cutoff `refCutoff v`, for a general cutoff `d > 0`
(their proofs use only `0 < refCutoff v`). The arguments are copied, not moved.

* `molPolymer η d v ξ T`: the law `𝐏^{[1,T-1]}_{0,T}[δ_0 ⊗ δ_0]` restricted to `[1, T-1]`;
  `molPolymer η (refCutoff v) v ξ T = mollifiedPolymer η v ξ T` by definition;
* `measurable_molPolymer`, `molPolymer_coe_ae`;
* `lintegral_molPolymer_eq` ((e.N) in `[0, ∞]`), `ae_multiZero_eq_molPolymer` ((e.N) for
  `ψ ≥ 0`), `ae_multiZero_eq_molPolymer'` ((e.N) for every bounded continuous `ψ`);
* `lintegral_sq_molPolymer_sub_le` ((e.N.junction)) for every number `m ≥ 0` of interior times
  (for `m = 0` there is no junction and the two sides agree almost surely).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerApprox

open TheoremEProof

/-- The polymer of the mollified equation with cutoff `d`: `SHF.pathLaw` with the active set
`[1, T-1]` and the ends `δ_0 ⊗ δ_0`, restricted to `[1, T-1]` (the Dirac mass at the zero path
where this is not a probability measure). -/
@[expose] public noncomputable def molPolymer (η : Mollifier) (d v : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    ProbabilityMeasure (PathOn 1 (T - 1)) :=
  toProb (ContinuousMap.const _ 0)
    ((pathLaw η d v ξ (Set.Icc 1 (T - 1)) 0 T
      (ProbabilityTheory.Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
      fun X : Path => X.restrict (Set.Icc 1 (T - 1)))

public theorem molPolymer_refCutoff (η : Mollifier) (v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) :
    molPolymer η (refCutoff v) v ξ T = mollifiedPolymer η v ξ T := rfl

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem coe_toProb_eqD {X : Type*} [MeasurableSpace X] (x₀ : X) (μ : Measure X) :
    (toProb x₀ μ : Measure X) =
      open Classical in if IsProbabilityMeasure μ then μ else Measure.dirac x₀ := by
  classical
  by_cases h : IsProbabilityMeasure μ
  · simp only [toProb, h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [toProb, h, ↓reduceDIte, ↓reduceIte]
    rfl

/-- **The polymer is a random probability measure.** -/
public theorem measurable_molPolymer (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) : Measurable (molPolymer η d v ξ T) := by
  classical
  set μ : Ω → Measure (PathOn 1 (T - 1)) := fun ω =>
    (pathLaw η d v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
      (fun X : Path => X.restrict (Icc 1 (T - 1))) with hμ
  have hres : Measurable fun X : Path => X.restrict (Icc (1 : ℝ) (T - 1)) :=
    (ContinuousMap.continuous_restrict _).measurable
  have hμm : Measurable μ := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [hμ, Measure.map_apply hres hE]
    exact measurable_pathLaw_apply hd hv hξ (by linarith) measurableSet_Icc _ (hres hE)
  have hemb := MeasurableEmbedding.subtype_coe
    (ProbabilityMeasure.measurableSet_isProbabilityMeasure (Ω := PathOn 1 (T - 1)))
  refine (hemb.measurable_comp_iff (f := molPolymer η d v ξ T)).1 ?_
  have hm : Measurable fun ω => if IsProbabilityMeasure (μ ω) then μ ω
      else Measure.dirac (ContinuousMap.const (Icc (1 : ℝ) (T - 1)) (0 : Plane)) :=
    Measurable.ite (hμm ProbabilityMeasure.measurableSet_isProbabilityMeasure) hμm
      measurable_const
  convert hm using 1
  funext ω
  exact coe_toProb_eqD _ _

theorem toProb_coeD {X : Type*} [MeasurableSpace X] {x₀ : X} {μ : Measure X}
    (h : IsProbabilityMeasure μ) : (toProb x₀ μ : Measure X) = μ := by
  simp only [toProb, h, ↓reduceDIte]
  rfl

omit [IsProbabilityMeasure P] in
/-- Almost surely the mass of the polymer is positive and finite, and the polymer is the restricted
path law. -/
public theorem molPolymer_coe_ae [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    ∀ᵐ ω ∂P, twoEndedMass η d v ξ 0 T 0 0 ω ≠ ⊤ ∧ twoEndedMass η d v ξ 0 T 0 0 ω ≠ 0 ∧
      (molPolymer η d v ξ T ω : Measure _) =
        (pathLaw η d v ξ (Icc 1 (T - 1)) 0 T
          (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map (restrictPath T) := by
  have hconv := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 T
    (by linarith)).1
  filter_upwards [hconv] with ω hω
  have hfin : mass η d v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ ⊤ := by
    have := hω 0 0
    simp only [twoEndedMass, zero_add] at this
    rw [this]
    exact ENNReal.ofReal_ne_top
  have hpos : mass η d v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ 0 :=
    ((Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc 1 (T - 1))
      measurableSet_Icc 0 T (by linarith) (Measure.dirac (0, 0)) inferInstance).1 ω).ne'
  have hprob : IsProbabilityMeasure (pathLaw η d v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω) := by
    constructor
    rw [pathLaw, Measure.smul_apply, multi_pathMeasure_univ η hd hv ENNReal.zero_lt_top
      hξ.measurable_uncurry measurableSet_Icc, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  have hmap : IsProbabilityMeasure ((pathLaw η d v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
        (fun X : Path => X.restrict (Icc 1 (T - 1)))) :=
    inferInstance
  refine ⟨by simpa only [twoEndedMass, zero_add] using hfin,
    by simpa only [twoEndedMass, zero_add] using hpos, ?_⟩
  rw [molPolymer, toProb_coeD hmap]
  rfl

omit [IsProbabilityMeasure P] in
/-- **(e.N), almost surely, in `[0, ∞]`**: for a measurable `G ≥ 0` and times
`1 = t_0 < … < t_{m+1} = T-1`,
`p_T(0) e^{𝔉_{0,T}(0,0)} ∫ G(X_{t_0}, …) d𝐏 = ∫ p_1(x_0) p_1(x_{m+1}) ∏_j K^I_{t_j,t_{j+1}} G dx`. -/
public theorem lintegral_molPolymer_eq [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) {G : (Fin (m + 2) → Plane) → ℝ≥0∞}
    (hG : Measurable G) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (heatKernel T 0) * twoEndedMass η d v ξ 0 T 0 0 ω *
        ∫⁻ X, G (fun i => evalPath h X (t i)) ∂(molPolymer η d v ξ T ω : Measure _) =
      ∫⁻ x : Fin (m + 2) → Plane, heatOne (x 0) * heatOne (x (Fin.last (m + 1))) *
        ((∏ j : Fin (m + 1), transitionKernel η d v ξ (Icc 1 (T - 1))
          (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) * G x) := by
  have he : t (Fin.last (m + 1)) - t 0 = T - 2 := by rw [ht0, htl]; ring
  have hβ := multiEnds_heatOne_univ hT
  have hβ0 : multiEnds heatOne heatOne (t (Fin.last (m + 1)) - t 0) univ ≠ 0 := by
    rw [he, hβ]
    exact (ENNReal.ofReal_pos.2 (Foundations.HeightHeat.kernel_pos (by linarith) _)).ne'
  have hβt : multiEnds heatOne heatOne (t (Fin.last (m + 1)) - t 0) univ ≠ ⊤ := by
    rw [he, hβ]; exact ENNReal.ofReal_ne_top
  filter_upwards [multi_lintegral_eq η hξ hd hv ENNReal.zero_lt_top measurableSet_Icc t hmono
    measurable_heatOne measurable_heatOne hβ0 hβt hG,
    molPolymer_coe_ae (η := η) hd hv hξ (T := T) (by linarith)] with ω h1 ⟨hfin, hpos, hcoe⟩
  rw [he, ht0, htl] at h1
  rw [h1]
  simp only [hcoe]
  have hGm : Measurable fun X : PathOn 1 (T - 1) => G (fun i => evalPath h X (t i)) :=
    hG.comp (continuous_pi fun i => continuous_eval_const _).measurable
  rw [lintegral_map hGm (continuous_restrictPath T).measurable]
  have hev : ∀ X : Path, (fun i => evalPath h (restrictPath T X) (t i)) = fun i => X (t i) := by
    intro X
    funext i
    simp only [evalPath, restrictPath_apply, Set.projIcc_of_mem h
      (mem_Icc_of_times hmono ht0 htl i)]
  simp_rw [hev]
  rw [pathLaw, lintegral_smul_measure, smul_eq_mul, ← lintegral_pathMeasure_split η hd hv
    hξ.measurable_uncurry hT hmono ht0 htl hG ω]
  have hm : twoEndedMass η d v ξ 0 T 0 0 ω = mass η d v ξ (Icc 1 (T - 1))
      0 T (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω := by
    simp only [twoEndedMass, zero_add]
  rw [← hm, mul_assoc, ← mul_assoc (twoEndedMass _ _ _ _ _ _ _ _ ω), ENNReal.mul_inv_cancel hpos
    hfin, one_mul]

theorem measurable_tkD (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) : Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Icc s t)
    measurableSet_Icc).2.1

omit [MeasurableSpace Ω] in
/-- The active set only enters through its intersection with `[s, t]`. -/
theorem transitionKernel_of_subsetD {I : Set ℝ} {s t : ℝ} (hsub : Icc s t ⊆ I) (x y : Plane)
    (ω : Ω) : transitionKernel η d v ξ I s t x y ω =
      transitionKernel η d v ξ (Icc s t) s t x y ω := by
  unfold transitionKernel
  rw [inter_eq_right.2 hsub, inter_self]

theorem ofReal_prod_toReal_mulD {ι : Type*} [Fintype ι] (K : ι → ℝ≥0∞) {a : ℝ≥0∞}
    (h : (∏ i, K i) * a ≠ ⊤) : ENNReal.ofReal (∏ i, (K i).toReal) * a = (∏ i, K i) * a := by
  rw [← ENNReal.toReal_prod]
  by_cases hK : (∏ i, K i) = ⊤
  · have ha : a = 0 := by
      by_contra ha
      exact h (by rw [hK, ENNReal.top_mul ha])
    rw [ha, mul_zero, mul_zero]
  · rw [ENNReal.ofReal_toReal hK]

omit [IsProbabilityMeasure P] in
/-- **(e.N), almost surely**, for `0 ≤ ψ` bounded continuous: `N^0(ψ) = K^1_{0,T}(0,0) ∫ ψ d𝐏`,
with `N^0(ψ) = 𝒵_{t_0,…,t_{m+1}}(p_1 ⊗ ψ ⊗ p_1)` as in Corollary 3.5. -/
public theorem ae_multiZero_eq_molPolymer [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) (hψ : 0 ≤ ψ) :
    ∀ᵐ ω ∂P, multiZero' η d v ξ t 1 ψ ω =
      heatKernel T 0 * (twoEndedMass η d v ξ 0 T 0 0 ω).toReal *
        ∫ X, ψ (fun i => evalPath h X (t i)) ∂(molPolymer η d v ξ T ω : Measure _) := by
  have hψ' : ∀ x, (0 : ℝ) ≤ ψ x := fun x => hψ x
  have hG : Measurable fun x : Fin (m + 2) → Plane => ENNReal.ofReal (ψ x) :=
    ENNReal.measurable_ofReal.comp ψ.continuous.measurable
  filter_upwards [lintegral_molPolymer_eq (η := η) hd hv hξ hT h hmono ht0 htl hG,
    molPolymer_coe_ae (η := η) hd hv hξ (T := T) (by linarith)] with ω h1 h2
  obtain ⟨hfin, -, -⟩ := h2
  set μ := (molPolymer η d v ξ T ω : Measure (PathOn 1 (T - 1)))
  have hψX : Measurable fun X : PathOn 1 (T - 1) => ψ (fun i => evalPath h X (t i)) :=
    ψ.continuous.measurable.comp (continuous_pi fun i => continuous_eval_const _).measurable
  have hint : ∫ X, ψ (fun i => evalPath h X (t i)) ∂μ =
      (∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => hψ' _)
      hψX.aestronglyMeasurable
  have hbound : ∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖ψ‖)) ?_
    calc ∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ‖ψ‖ ∂μ := lintegral_mono fun X =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _))
      _ = ENNReal.ofReal ‖ψ‖ := by simp [μ]
  set Q : (Fin (m + 2) → Plane) → ℝ≥0∞ := fun x => heatOne (x 0) * heatOne (x (Fin.last (m + 1))) *
    ((∏ j : Fin (m + 1), transitionKernel η d v ξ (Icc 1 (T - 1))
      (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) * ENNReal.ofReal (ψ x)) with hQ
  have hQfin : ∫⁻ x, Q x ≠ ⊤ := by
    rw [← h1]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbound
  have hsub : ∀ j : Fin (m + 1), Icc (t j.castSucc) (t j.succ) ⊆ Icc 1 (T - 1) := fun j =>
    Icc_subset_Icc (mem_Icc_of_times hmono ht0 htl _).1 (mem_Icc_of_times hmono ht0 htl _).2
  have hprod : Measurable fun x : Fin (m + 2) → Plane => ∏ j : Fin (m + 1),
      transitionKernel η d v ξ (Icc 1 (T - 1)) (t j.castSucc) (t j.succ)
        (x j.castSucc) (x j.succ) ω := by
    refine Finset.measurable_prod _ fun j _ => ?_
    simp_rw [transitionKernel_of_subsetD (hsub j)]
    exact (measurable_tkD hξ hd hv (hmono (Fin.castSucc_lt_succ (i := j)))).comp
      (f := fun x : Fin (m + 2) → Plane => ((x j.castSucc, x j.succ), ω))
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk measurable_const)
  have hQm : Measurable Q :=
    ((measurable_heatOne.comp (measurable_pi_apply (0 : Fin (m + 2)))).mul
      (measurable_heatOne.comp (measurable_pi_apply (Fin.last (m + 1))))).mul (hprod.mul hG)
  have hreal : ∀ᵐ x, ENNReal.ofReal ((∏ i : Fin (m + 1), (transitionKernel η d v ξ
      (Icc (t i.castSucc) (t i.succ)) (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ)
        ω).toReal) * (heatKernel 1 (x 0) * ψ x * heatKernel 1 (x (Fin.last (m + 1))))) = Q x := by
    filter_upwards [ae_lt_top hQm hQfin] with x hx
    simp only [hQ, transitionKernel_of_subsetD (hsub _)] at hx ⊢
    have h0 := Foundations.HeightHeat.kernel_pos one_pos (x 0)
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (mul_nonneg h0.le (hψ' x)), ENNReal.ofReal_mul h0.le]
    have hne : (∏ j : Fin (m + 1), transitionKernel η d v ξ
        (Icc (t j.castSucc) (t j.succ)) (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) *
          (heatOne (x 0) * ENNReal.ofReal (ψ x) * heatOne (x (Fin.last (m + 1)))) ≠ ⊤ := by
      refine ne_of_eq_of_ne ?_ hx.ne
      simp only [heatOne]
      ring
    have := ofReal_prod_toReal_mulD _ hne
    simp only [heatOne] at this
    rw [this]
    simp only [heatOne]
    ring
  have hmz : multiZero' η d v ξ t 1 ψ ω = (∫⁻ x, Q x).toReal := by
    rw [multiZero', integral_eq_lintegral_of_nonneg_ae, lintegral_congr_ae hreal]
    · exact Eventually.of_forall fun x => mul_nonneg
        (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg (Foundations.HeightHeat.kernel_pos one_pos _).le (hψ' x))
          (Foundations.HeightHeat.kernel_pos one_pos _).le)
    · refine AEStronglyMeasurable.mul ?_ (by
        unfold heatKernel; exact (Continuous.mul (by fun_prop) ψ.continuous |>.mul
          (by fun_prop)).aestronglyMeasurable)
      refine (Finset.measurable_prod _ fun j _ => ?_).aestronglyMeasurable
      exact ((measurable_tkD hξ hd hv (hmono (Fin.castSucc_lt_succ (i := j)))).comp
        (f := fun x : Fin (m + 2) → Plane => ((x j.castSucc, x j.succ), ω))
        (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk
          measurable_const)).ennreal_toReal
  rw [hmz, ← h1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Foundations.HeightHeat.kernel_pos (by linarith) _).le, hint]

omit [MeasurableSpace Ω] in
/-- With no interior time there is no junction: `N^ς = N^0`. -/
theorem multiGap'_zero (t : Fin 2 → ℝ) (b ς : ℝ) (ψ : (Fin 2 → Plane) → ℝ) (ω : Ω) :
    multiGap' η d v ξ t b ς ψ ω = multiZero' η d v ξ t b ψ ω := by
  unfold multiGap' multiZero'
  congr 1

omit [IsProbabilityMeasure P] in
/-- Almost surely the integrand of `N^0(ψ)` is integrable, for every bounded continuous `ψ`. -/
theorem ae_integrable_multiZero [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) :
    ∀ᵐ ω ∂P, ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ, Integrable (fun x : Fin (m + 2) → Plane =>
      (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
        (heatKernel 1 (x 0) * ψ x * heatKernel 1 (x (Fin.last (m + 1))))) := by
  have hsub : ∀ j : Fin (m + 1), Icc (t j.castSucc) (t j.succ) ⊆ Icc 1 (T - 1) := fun j =>
    Icc_subset_Icc (mem_Icc_of_times hmono ht0 htl _).1 (mem_Icc_of_times hmono ht0 htl _).2
  filter_upwards [lintegral_molPolymer_eq (η := η) hd hv hξ hT h hmono ht0 htl
      (G := fun _ => 1) measurable_const,
    molPolymer_coe_ae (η := η) hd hv hξ (T := T) (by linarith)] with ω h1 h2
  have hkm : ∀ j : Fin (m + 1), Measurable fun x : Fin (m + 2) → Plane =>
      transitionKernel η d v ξ (Icc (t j.castSucc) (t j.succ)) (t j.castSucc) (t j.succ)
        (x j.castSucc) (x j.succ) ω := fun j =>
    (measurable_tkD hξ hd hv (hmono (Fin.castSucc_lt_succ (i := j)))).comp
      (f := fun x : Fin (m + 2) → Plane => ((x j.castSucc, x j.succ), ω))
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk measurable_const)
  have hh : Measurable (heatKernel 1) := by unfold heatKernel; fun_prop
  set F : (Fin (m + 2) → Plane) → ℝ := fun x =>
    (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
      (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
      (heatKernel 1 (x 0) * heatKernel 1 (x (Fin.last (m + 1)))) with hF
  have hFm : Measurable F :=
    (Finset.measurable_prod _ fun j _ => (hkm j).ennreal_toReal).mul
      ((hh.comp (measurable_pi_apply 0)).mul (hh.comp (measurable_pi_apply (Fin.last (m + 1)))))
  have hp : ∀ x : Plane, 0 ≤ heatKernel 1 x := fun x =>
    (Foundations.HeightHeat.kernel_pos one_pos x).le
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    mul_nonneg (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg) (mul_nonneg (hp _) (hp _))
  have hFfin : ∫⁻ x, ENNReal.ofReal (F x) < ⊤ := by
    have hQ : ∫⁻ x : Fin (m + 2) → Plane, heatOne (x 0) * heatOne (x (Fin.last (m + 1))) *
        ((∏ j : Fin (m + 1), transitionKernel η d v ξ (Icc 1 (T - 1))
          (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) * 1) < ⊤ := by
      rw [← h1]
      have hprob : IsProbabilityMeasure (molPolymer η d v ξ T ω : Measure (PathOn 1 (T - 1))) :=
        inferInstance
      simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 h2.1)
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hQ
    simp only [hF, mul_one, transitionKernel_of_subsetD (hsub _), heatOne]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (hp _), ← ENNReal.toReal_prod, mul_comm]
    gcongr
    exact ENNReal.ofReal_toReal_le
  have hFint : Integrable F :=
    ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).2 hFfin⟩
  intro ψ
  refine (hFint.const_mul ‖ψ‖).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Finset.measurable_prod _ fun j _ => (hkm j).ennreal_toReal).mul
      (((hh.comp (measurable_pi_apply 0)).mul ψ.continuous.measurable).mul
        (hh.comp (measurable_pi_apply (Fin.last (m + 1)))))).aestronglyMeasurable
  · have hψx : |ψ x| ≤ ‖ψ‖ := by
      rw [← Real.norm_eq_abs]
      exact ψ.norm_coe_le_norm x
    have hP0 : 0 ≤ ∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal :=
      Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg (hp _),
      abs_of_nonneg (hp _)]
    simp only [hF]
    have h3 : 0 ≤ heatKernel 1 (x 0) * heatKernel 1 (x (Fin.last (m + 1))) :=
      mul_nonneg (hp _) (hp _)
    calc (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
          (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
          (heatKernel 1 (x 0) * |ψ x| * heatKernel 1 (x (Fin.last (m + 1))))
        = |ψ x| * ((∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
          (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
          (heatKernel 1 (x 0) * heatKernel 1 (x (Fin.last (m + 1))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hψx (mul_nonneg hP0 h3)

omit [IsProbabilityMeasure P] in
/-- **(e.N), almost surely, for every bounded continuous `ψ`**:
`N^0(ψ) = K^1_{0,T}(0,0) ∫ ψ d𝐏` (from the case `ψ ≥ 0`, applied to `ψ + ‖ψ‖` and `‖ψ‖`). -/
public theorem ae_multiZero_eq_molPolymer' [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, multiZero' η d v ξ t 1 ψ ω =
      heatKernel T 0 * (twoEndedMass η d v ξ 0 T 0 0 ω).toReal *
        ∫ X, ψ (fun i => evalPath h X (t i)) ∂(molPolymer η d v ξ T ω : Measure _) := by
  set ψc : (Fin (m + 2) → Plane) →ᵇ ℝ := BoundedContinuousFunction.const _ ‖ψ‖ with hψc
  set ψ' : (Fin (m + 2) → Plane) →ᵇ ℝ := ψ + ψc with hψ'
  have hc : 0 ≤ ψc := fun x => norm_nonneg ψ
  have hpos : 0 ≤ ψ' := fun x => by
    have hψx : |ψ x| ≤ ‖ψ‖ := by
      rw [← Real.norm_eq_abs]
      exact ψ.norm_coe_le_norm x
    have : ψ' x = ψ x + ‖ψ‖ := rfl
    show (0 : ℝ) ≤ ψ' x
    rw [this]
    linarith [neg_abs_le (ψ x)]
  filter_upwards [ae_multiZero_eq_molPolymer (η := η) hd hv hξ hT h hmono ht0 htl ψ' hpos,
    ae_multiZero_eq_molPolymer (η := η) hd hv hξ hT h hmono ht0 htl ψc hc,
    ae_integrable_multiZero (η := η) hd hv hξ hT h hmono ht0 htl] with ω h1 h2 hint
  have hlin : multiZero' η d v ξ t 1 ψ ω =
      multiZero' η d v ξ t 1 ψ' ω - multiZero' η d v ξ t 1 ψc ω := by
    rw [multiZero', multiZero', multiZero', ← integral_sub (hint ψ') (hint ψc)]
    congr 1
    funext x
    have : ψ' x = ψ x + ψc x := rfl
    rw [this]
    ring
  set μ := (molPolymer η d v ξ T ω : Measure (PathOn 1 (T - 1)))
  have hev : Continuous fun X : PathOn 1 (T - 1) => fun i => evalPath h X (t i) :=
    continuous_pi fun i => continuous_eval_const _
  have hI : ∀ g : (Fin (m + 2) → Plane) →ᵇ ℝ,
      Integrable (fun X : PathOn 1 (T - 1) => g (fun i => evalPath h X (t i))) μ := fun g =>
    (integrable_const ‖g‖).mono' (g.continuous.comp hev).aestronglyMeasurable
      (ae_of_all _ fun X => g.norm_coe_le_norm _)
  rw [hlin, h1, h2, ← mul_sub, ← integral_sub (hI ψ') (hI ψc)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have : ψ' (fun i => evalPath h X (t i)) =
      ψ (fun i => evalPath h X (t i)) + ψc (fun i => evalPath h X (t i)) := rfl
  simp only [this, add_sub_cancel_right]

/-- **(e.N.junction) for the polymer of the mollified equation, in the window `𝔉(C₀)`**: there is
`C > 0` such that for `(d, v) ∈ 𝔉(C₀)`, times `1 = t_0 < … < t_{m+1} = T - 1` (any `m ≥ 0`) with
gaps at least `Δ₀`, `0 < ς ≤ min(2Δ₀/3, 2)` and bounded continuous `ψ`,
`E[(K^1_{0,T}(0,0) ∫ ψ d𝐏 - N^ς(ψ))²] ≤ (C m e^{C(T-2)})² ‖p_1‖⁴_{L²} ‖ψ‖²/(1 + log(2/ς))`. -/
public theorem lintegral_sq_molPolymer_sub_le (η : Mollifier) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window C₀ d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (T : ℝ), 2 < T → ∀ (h : (1 : ℝ) ≤ T - 1) (m : ℕ),
    ∀ (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = 1 → t (Fin.last (m + 1)) = T - 1 →
    ∀ (Δ₀ : ℝ), 0 < Δ₀ → (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
    ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ,
      ∫⁻ ω, ENNReal.ofReal ((heatKernel T 0 * (twoEndedMass η d v ξ 0 T 0 0 ω).toReal *
          ∫ X, ψ (fun i => evalPath h X (t i)) ∂(molPolymer η d v ξ T ω : Measure _) -
          gapIntegral (kernelFlow η d v ξ) 1 ς t ψ ω) ^ 2) ∂P ≤
        ENNReal.ofReal (junctionBound C 1 m (T - 2) ς ‖ψ‖) := by
  obtain ⟨C, hC, hcor⟩ := multi_partPlane η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hW Ω _ P _ ξ hξ T hT h m t hmono ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2 ψ
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by
    linarith [hgapΔ i]
  have hA := ae_multiZero_eq_molPolymer' (η := η) hW.d_pos hW.v_pos.le hξ.toIsWhiteNoise hT h
    hmono ht0 htl ψ
  have hB := PolymerProof.MassPos.ae_gapIntegral_eq_multi (η := η) hξ hW.d_pos hW.v_pos.le hmono
    one_pos hς hgap ψ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no junction: the two sides agree almost surely
    have h0 : ∀ᵐ ω ∂P, ENNReal.ofReal ((heatKernel T 0 * (twoEndedMass η d v ξ 0 T 0 0 ω).toReal *
          ∫ X, ψ (fun i => evalPath h X (t i)) ∂(molPolymer η d v ξ T ω : Measure _) -
          gapIntegral (kernelFlow η d v ξ) 1 ς t ψ ω) ^ 2) = 0 := by
      filter_upwards [hA, hB] with ω ha hb
      have hb' : gapIntegral (kernelFlow η d v ξ) 1 ς t ψ ω = multiZero' η d v ξ t 1 ψ ω := by
        rw [hb, ← multiGap'_zero]
        rfl
      rw [hb', ← ha, sub_self]
      simp
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact zero_le
  have hψb : ∀ x, |ψ x| ≤ ‖ψ‖ := fun x => by
    rw [← Real.norm_eq_abs]
    exact ψ.norm_coe_le_norm x
  have h1 := hcor d v hW Ω P ξ hξ (m + 1) (by omega) t Δ₀ ς hΔ hgapΔ hς hς1 hς2
    (heatKernel 1) (heatKernel 1) ψ ‖ψ‖ (PolymerProof.CM1.memLp_heatKernel one_pos)
    (PolymerProof.CM1.memLp_heatKernel one_pos) ψ.continuous.measurable hψb
  rw [lintegral_congr_ae (hA.mp (hB.mono fun ω hb ha => by rw [← ha, hb]))]
  refine h1.trans (le_of_eq ?_)
  congr 1
  simp only [junctionBound, htl, ht0]
  push_cast
  ring_nf

end KPZ.SHF.PolymerApprox
