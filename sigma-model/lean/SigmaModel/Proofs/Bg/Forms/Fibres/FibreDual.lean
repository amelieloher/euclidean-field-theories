module

public import SigmaModel.Statements.Bg.Forms.Fibred
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Laws.Tests.KernelTestScores
import SigmaModel.Proofs.Bg.Laws.Tests.MeasurableTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# `Bg.FibreDual`

The dual square on a fibre (L4730–L4735) and the common smooth test family
(L4753–L4756, L7505–L7508) give the variational formula after exterior integration.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

open FormCalc

noncomputable section

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)} {w : ι → ℝ}

private abbrev GraphPair (ν : Measure (Config ι n)) (p : ℕ) :=
  WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))

private def zeroTest : Smooth 𝕜 ι n p :=
  ⟨fun _ => 0, contDiff_const⟩

private theorem zeroTest_val : (zeroTest : Smooth 𝕜 ι n p).val = 0 := by
  funext q I
  simp [zeroTest, Smooth.val, Smooth.coeff]

private theorem zeroTest_ext (w : ι → ℝ) : (zeroTest : Smooth 𝕜 ι n p).ext w = 0 := by
  funext q J
  simp [zeroTest, Smooth.ext, fderiv_const_apply]

private theorem class_zero : IsClass (0 : FormSp 𝕜 ν p) 0 := by
  filter_upwards [Lp.coeFn_zero (Arr 𝕜 ι n p) 2 ν] with q h
  change (0 : Lp (Arr 𝕜 ι n p) 2 ν) q = arr (0 : Idx ι n p → 𝕜)
  rw [h]
  apply PiLp.ext
  intro I
  simp [arr]

private theorem class_add {A B : Config ι n → Idx ι n p → 𝕜} {v z : FormSp 𝕜 ν p}
    (ha : IsClass v A) (hb : IsClass z B) : IsClass (v + z) (A + B) := by
  filter_upwards [Lp.coeFn_add v.val z.val, ha, hb] with q hadd ha hb
  change (v.val + z.val) q = arr ((A + B) q)
  rw [hadd]
  change v.val q + z.val q = arr ((A + B) q)
  rw [show v.val q = arr (A q) from ha, show z.val q = arr (B q) from hb]
  apply PiLp.ext
  intro I
  simp [arr, mul_add]

private theorem class_smul (c : 𝕜) {A : Config ι n → Idx ι n p → 𝕜} {v : FormSp 𝕜 ν p}
    (ha : IsClass v A) : IsClass (c • v) (c • A) := by
  filter_upwards [Lp.coeFn_smul c v.val, ha] with q hsmul ha
  change (c • v.val) q = arr ((c • A) q)
  rw [hsmul]
  change c • v.val q = arr ((c • A) q)
  rw [show v.val q = arr (A q) from ha]
  apply PiLp.ext
  intro I
  simp [arr, mul_left_comm]

private theorem class_unique {A : Config ι n → Idx ι n p → 𝕜} {v z : FormSp 𝕜 ν p}
    (hv : IsClass v A) (hz : IsClass z A) : v = z :=
  Subtype.ext (Lp.ext (hv.trans hz.symm))

private def addTest (a b : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨fun u => a.toFun u + b.toFun u, a.smooth.add b.smooth⟩

private theorem addTest_ext (a b : Smooth 𝕜 ι n p) (w : ι → ℝ) :
    (addTest a b).ext w = a.ext w + b.ext w := by
  funext q J
  have hd : fderiv ℝ (fun u => a.toFun u + b.toFun u) (ambient q) =
      fderiv ℝ a.toFun (ambient q) + fderiv ℝ b.toFun (ambient q) :=
    fderiv_add (a.smooth.differentiable (by simp) (ambient q))
      (b.smooth.differentiable (by simp) (ambient q))
  simp [Smooth.ext, addTest, hd, mul_add, Finset.sum_add_distrib]

private def smulTest (c : 𝕜) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨fun u => c • a.toFun u, a.smooth.const_smul c⟩

private theorem smulTest_ext (c : 𝕜) (a : Smooth 𝕜 ι n p) (w : ι → ℝ) :
    (smulTest c a).ext w = c • a.ext w := by
  funext q J
  have hd : fderiv ℝ (fun u => c • a.toFun u) (ambient q) =
      c • fderiv ℝ a.toFun (ambient q) :=
    fderiv_const_smul (a.smooth.differentiable (by simp) (ambient q)) c
  simp [Smooth.ext, smulTest, hd, Finset.mul_sum, mul_left_comm]

private def smoothCore (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    Submodule 𝕜 (GraphPair (𝕜 := 𝕜) ν p) where
  carrier := {P | ∃ a : Smooth 𝕜 ι n p, IsClass P.fst a.val ∧ IsClass P.snd (a.ext w)}
  zero_mem' := by
    refine ⟨zeroTest, ?_, ?_⟩
    · rw [zeroTest_val]
      exact class_zero
    · rw [zeroTest_ext]
      exact class_zero
  add_mem' := by
    rintro P Q ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    exact ⟨addTest a b, class_add ha hb, addTest_ext a b w ▸ class_add hda hdb⟩
  smul_mem' := by
    rintro c P ⟨a, ha, hda⟩
    exact ⟨smulTest c a, class_smul c ha, smulTest_ext c a w ▸ class_smul c hda⟩

private def testPair (ν : Measure (Config ι n)) (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    GraphPair (𝕜 := 𝕜) ν p :=
  WithLp.toLp 2 (cls ν a.val, cls ν (a.ext w))

private theorem core_eq_range [IsFiniteMeasure ν] :
    (smoothCore (𝕜 := 𝕜) ν w p : Set (GraphPair (𝕜 := 𝕜) ν p)) = Set.range (testPair ν w) := by
  ext P
  constructor
  · rintro ⟨a, hv, he⟩
    obtain ⟨hv', he', _⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
    exact ⟨a, WithLp.ofLp_injective 2 (Prod.ext (class_unique hv' hv) (class_unique he' he))⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨hv, he, _⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
    exact ⟨a, hv, he⟩

private theorem graph_eq_closure [IsFiniteMeasure ν] :
    (extGraph 𝕜 ν w p : Set (GraphPair (𝕜 := 𝕜) ν p)) = closure (Set.range (testPair ν w)) := by
  change closure ((Submodule.span 𝕜 (smoothCore (𝕜 := 𝕜) ν w p : Set _) :
    Submodule 𝕜 (GraphPair (𝕜 := 𝕜) ν p)) : Set (GraphPair (𝕜 := 𝕜) ν p)) = _
  rw [Submodule.span_eq, core_eq_range]

private def graphScore (U : FormSp 𝕜 ν p) (P : GraphPair (𝕜 := 𝕜) ν p) : ℝ :=
  2 * RCLike.re ⟪WithLp.toLp 2 (U, 0), P⟫_𝕜 - ‖P‖ ^ 2

private theorem graphScore_test (W : Config ι n → Idx ι n p → 𝕜) (a : Smooth 𝕜 ι n p) :
    graphScore (cls ν W) (testPair ν w a) = fibreDual ν w W a := by
  rw [graphScore, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [testPair, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left,
    add_zero, fibreDual]
  ring

private theorem graphScore_gap (U : FormSp 𝕜 ν p) {P : GraphPair (𝕜 := 𝕜) ν p}
    (hP : P ∈ extGraph 𝕜 ν w p) :
    graphScore U P = ‖minPair (extGraph 𝕜 ν w p) U‖ ^ 2 -
      ‖minPair (extGraph 𝕜 ν w p) U - P‖ ^ 2 := by
  have h := (extGraph 𝕜 ν w p).starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0)) P hP
  rw [inner_sub_left, sub_eq_zero] at h
  rw [graphScore, h, norm_sub_sq (𝕜 := 𝕜)]
  change 2 * RCLike.re ⟪minPair (extGraph 𝕜 ν w p) U, P⟫_𝕜 - ‖P‖ ^ 2 = _
  ring

private theorem testScore_le [IsFiniteMeasure ν] (W : Config ι n → Idx ι n p → 𝕜)
    (a : Smooth 𝕜 ι n p) :
    fibreDual ν w W a ≤ ‖minPair (extGraph 𝕜 ν w p) (cls ν W)‖ ^ 2 := by
  have ha : testPair ν w a ∈ extGraph 𝕜 ν w p :=
    ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.2
  rw [← graphScore_test (w := w), graphScore_gap _ ha]
  exact sub_le_self _ (sq_nonneg _)

private theorem pointwise_sup [IsFiniteMeasure ν] (W : Config ι n → Idx ι n p → 𝕜) :
    (⨆ a : Smooth 𝕜 ι n p, (fibreDual ν w W a : EReal)) =
      (↑(‖minPair (extGraph 𝕜 ν w p) (cls ν W)‖ ^ 2) : EReal) := by
  apply le_antisymm
  · exact iSup_le fun a => EReal.coe_le_coe_iff.mpr (testScore_le (w := w) W a)
  let U := cls ν W
  let P := minPair (extGraph 𝕜 ν w p) U
  let c := ⨆ a : Smooth 𝕜 ι n p, (fibreDual ν w W a : EReal)
  have hP : P ∈ extGraph 𝕜 ν w p := Submodule.starProjection_apply_mem _ _
  have hcont : Continuous (fun Q : GraphPair (𝕜 := 𝕜) ν p => graphScore U Q) := by
    unfold graphScore
    fun_prop
  have hclosed : IsClosed {Q | (graphScore U Q : EReal) ≤ c} :=
    isClosed_le (continuous_coe_real_ereal.comp hcont) continuous_const
  have hcore : Set.range (testPair ν w) ⊆ {Q | (graphScore U Q : EReal) ≤ c} := by
    rintro _ ⟨a, rfl⟩
    change (graphScore U (testPair ν w a) : EReal) ≤ c
    rw [graphScore_test]
    exact le_iSup (fun a => (fibreDual ν w W a : EReal)) a
  have hPc : P ∈ closure (Set.range (testPair (𝕜 := 𝕜) ν w)) := by
    rw [← graph_eq_closure]
    exact hP
  have h := closure_minimal hcore hclosed hPc
  change (graphScore U P : EReal) ≤ c at h
  rw [graphScore_gap U hP] at h
  simpa only [P, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using h

private theorem continuous_arr :
    Continuous (arr : (Idx ι n p → 𝕜) → Arr 𝕜 ι n p) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
    continuous_const.mul (continuous_apply I))

private theorem integrable_arr_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {W : Y → Idx ι n p → 𝕜} (hW : Measurable W)
    (h : Integrable (fun z => ∑ I, ‖W z I‖ ^ 2) μ) :
    MemLp (fun z => arr (W z)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (continuous_arr.measurable.comp hW).aestronglyMeasurable).mpr
  let c : 𝕜 := ((Real.sqrt p.factorial)⁻¹ : ℝ)
  convert h.const_mul (‖c‖ ^ 2) using 1
  funext z
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by
    change ‖c * W z I‖ ^ 2 = ‖c‖ ^ 2 * ‖W z I‖ ^ 2
    rw [norm_mul, mul_pow]

private theorem lpPairing {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {μ : Measure Y} {A B : Y → E}
    (u v : Lp E 2 μ) (hu : u =ᵐ[μ] A) (hv : v =ᵐ[μ] B) :
    Integrable (fun q => RCLike.re ⟪A q, B q⟫_𝕜) μ ∧
      (∫ q, RCLike.re ⟪A q, B q⟫_𝕜 ∂μ) = RCLike.re ⟪u, v⟫_𝕜 := by
  have he : (fun q => ⟪u q, v q⟫_𝕜) =ᵐ[μ] fun q => ⟪A q, B q⟫_𝕜 := by
    filter_upwards [hu, hv] with q hq hq'
    rw [hq, hq']
  have hi := (L2.integrable_inner u v).congr he
  refine ⟨RCLike.reCLM.integrable_comp hi, ?_⟩
  rw [integral_re hi, L2.inner_def, integral_congr_ae he]

private theorem lpNormSq {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {μ : Measure Y} {A : Y → E}
    (u : Lp E 2 μ) (hu : u =ᵐ[μ] A) :
    Integrable (fun q => ‖A q‖ ^ 2) μ ∧ (∫ q, ‖A q‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  simpa only [inner_self_eq_norm_sq] using (lpPairing (𝕜 := 𝕜) u u hu hu)

private theorem cost_le_integral (W : Config ι n → Idx ι n p → 𝕜)
    (h : MemLp (fun q => arr (W q)) 2 ν) :
    ‖minPair (extGraph 𝕜 ν w p) (cls ν W)‖ ^ 2 ≤ ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
  have h₁ := (extGraph 𝕜 ν w p).norm_starProjection_apply_le
    (WithLp.toLp 2 (cls ν W, (0 : FormSp 𝕜 ν (p + 1))))
  have h₂ := (formSpace 𝕜 ν p).norm_orthogonalProjectionOnto_apply_le (h.toLp _)
  have hc : cls ν W = (formSpace 𝕜 ν p).orthogonalProjectionOnto (h.toLp _) := by
    classical
    rw [cls, dite_eq_left h]
  rw [(lpNormSq (𝕜 := 𝕜) (h.toLp _) h.coeFn_toLp).2]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simpa [hc] using pow_le_pow_left₀ (norm_nonneg _) h₂ 2

private abbrev ContinuousTests (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) :=
  C(Config ι n, Arr 𝕜 ι n p) × C(Config ι n, Arr 𝕜 ι n (p + 1))

private def continuousTest (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    ContinuousTests 𝕜 ι n p :=
  ⟨⟨fun q => arr (a.val q),
      continuous_arr.comp (SmoothFormClass.proof 𝕜 ι n p a w).2.1⟩,
    ⟨fun q => arr (a.ext w q), by
      rw [← a.val_d w]
      exact continuous_arr.comp (SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).2.1⟩⟩

private def quadraticDensity : C(Config ι n × Arr 𝕜 ι n p × Arr 𝕜 ι n (p + 1), ℝ) :=
  ⟨fun z => -(‖z.2.1‖ ^ 2) - ‖z.2.2‖ ^ 2, by fun_prop⟩

private def dualDensity {Y : Type*} (U : Y → Arr 𝕜 ι n p)
    (A : Y → Arr 𝕜 ι n p) (B : Y → Arr 𝕜 ι n (p + 1)) (z : Y) : ℝ :=
  2 * RCLike.re ⟪U z, A z⟫_𝕜 - ‖A z‖ ^ 2 - ‖B z‖ ^ 2

private theorem integrate_density {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {U A : Y → Arr 𝕜 ι n p} {B : Y → Arr 𝕜 ι n (p + 1)}
    (u a : Lp (Arr 𝕜 ι n p) 2 μ) (b : Lp (Arr 𝕜 ι n (p + 1)) 2 μ)
    (hu : u =ᵐ[μ] U) (ha : a =ᵐ[μ] A) (hb : b =ᵐ[μ] B) :
    Integrable (dualDensity U A B) μ ∧
      (∫ z, dualDensity U A B z ∂μ) = 2 * RCLike.re ⟪u, a⟫_𝕜 - ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  obtain ⟨hi, hei⟩ := lpPairing (𝕜 := 𝕜) u a hu ha
  obtain ⟨ha₂, hea⟩ := lpNormSq (𝕜 := 𝕜) a ha
  obtain ⟨hb₂, heb⟩ := lpNormSq (𝕜 := 𝕜) b hb
  refine ⟨(((hi.const_mul 2).sub ha₂).sub hb₂), ?_⟩
  unfold dualDensity
  rw [integral_sub (f := fun z => 2 * RCLike.re ⟪U z, A z⟫_𝕜 - ‖A z‖ ^ 2)
      ((hi.const_mul 2).sub ha₂) hb₂,
    integral_sub (f := fun z => 2 * RCLike.re ⟪U z, A z⟫_𝕜) (hi.const_mul 2) ha₂,
    integral_const_mul, hei, hea, heb]

private theorem fibreDual_eq_integral [IsFiniteMeasure ν]
    (W : Config ι n → Idx ι n p → 𝕜) (a : Smooth 𝕜 ι n p)
    (h : MemLp (fun q => arr (W q)) 2 ν) :
    fibreDual ν w W a = ∫ q, dualDensity (fun q => arr (W q))
      (continuousTest w a).1 (continuousTest w a).2 q ∂ν := by
  obtain ⟨ha, hb, _⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have he := (integrate_density (h.toLp _) (cls ν a.val).val (cls ν (a.ext w)).val
    h.coeFn_toLp ha hb).2
  have hp : ⟪cls ν W, cls ν a.val⟫_𝕜 = ⟪h.toLp _, (cls ν a.val).val⟫_𝕜 := by
    classical
    rw [cls, dite_eq_left h, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [fibreDual, hp]
  exact he.symm

section Exterior

variable {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
variable {κ : Kernel X (Config ι n)} [IsFiniteKernel κ]
variable {W : X × Config ι n → Idx ι n p → 𝕜}

private def kernelScore (κ : Kernel X (Config ι n))
    (W : X × Config ι n → Idx ι n p → 𝕜) :
    X → ContinuousTests 𝕜 ι n p → ℝ :=
  kernelTestScore (𝕜 := 𝕜) κ (fun z => (2 : 𝕜) • arr (W z)) 0 quadraticDensity

private theorem kernelScore_regular (hW : Measurable W) :
    (∀ a, Measurable fun η => kernelScore κ W η a) ∧
      (∀ η, Continuous (kernelScore κ W η)) := by
  have hU : Measurable fun z => arr (W z) := continuous_arr.measurable.comp hW
  exact KernelTestScores.proof X (Config ι n) 𝕜 (Arr 𝕜 ι n p) (Arr 𝕜 ι n (p + 1))
    κ (fun z => (2 : 𝕜) • arr (W z)) 0 quadraticDensity (fun _ => inferInstance)
    ((hU.const_smul (2 : 𝕜)).stronglyMeasurable) stronglyMeasurable_zero

private theorem kernelScore_test (a : Smooth 𝕜 ι n p) {η : X}
    (hη : MemLp (fun q => arr (W (η, q))) 2 (κ η)) :
    kernelScore κ W η (continuousTest w a) = fibreDual (κ η) w (fun q => W (η, q)) a := by
  have hi : Integrable (fun q => (2 : 𝕜) • arr (W (η, q))) (κ η) :=
    (hη.integrable (by norm_num)).smul (2 : 𝕜)
  unfold kernelScore kernelTestScore
  rw [ite_eq_left (And.intro hi (by exact integrable_zero _ _ _))]
  rw [fibreDual_eq_integral _ _ hη]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    simp only [Pi.zero_apply, inner_zero_left, map_zero, add_zero, quadraticDensity,
      ContinuousMap.coe_mk, dualDensity, two_smul, inner_add_left, map_add]
    ring

omit [IsFiniteMeasure m] [IsFiniteKernel κ] in
private theorem fibre_integrable [SFinite m] [IsSFiniteKernel κ] (hW : Measurable W)
    (h : Integrable (fun z => ∑ I, ‖W z I‖ ^ 2) (m.compProd κ)) :
    (∀ᵐ η ∂m, MemLp (fun q => arr (W (η, q))) 2 (κ η)) ∧
      Integrable (fun η => ∫ q, ‖arr (W (η, q))‖ ^ 2 ∂κ η) m := by
  have hLp := integrable_arr_sq hW h
  have hsq := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  obtain ⟨hsections, hnorm⟩ := (Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mp hsq
  refine ⟨?_, ?_⟩
  · filter_upwards [hsections] with η hη
    have hmeas := continuous_arr.measurable.comp (hW.comp (measurable_prodMk_left (x := η)))
    exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr hη
  · refine hnorm.congr (ae_of_all _ fun η => integral_congr_ae ?_)
    exact ae_of_all _ fun q => Real.norm_of_nonneg (sq_nonneg ‖arr (W (η, q))‖)

private theorem fixedTest_integrable (hW : Measurable W)
    (h : MemLp (fun z => arr (W z)) 2 (m.compProd κ))
    (hgood : ∀ᵐ η ∂m, MemLp (fun q => arr (W (η, q))) 2 (κ η))
    (a : Smooth 𝕜 ι n p) :
    Integrable (fun η => fibreDual (κ η) w (fun q => W (η, q)) a) m := by
  let t := continuousTest w a
  have hA : MemLp (fun z : X × Config ι n => t.1 z.2) 2 (m.compProd κ) :=
    MemLp.of_bound (t.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖t.1‖
      (ae_of_all _ fun z => ContinuousMap.norm_coe_le_norm t.1 z.2)
  have hB : MemLp (fun z : X × Config ι n => t.2 z.2) 2 (m.compProd κ) :=
    MemLp.of_bound (t.2.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖t.2‖
      (ae_of_all _ fun z => ContinuousMap.norm_coe_le_norm t.2 z.2)
  have hd := (integrate_density (h.toLp _) (hA.toLp _) (hB.toLp _)
    h.coeFn_toLp hA.coeFn_toLp hB.coeFn_toLp).1
  have hf := (Measure.integrable_compProd_iff hd.aestronglyMeasurable).mp hd
  have hmeas : AEStronglyMeasurable
      (fun η => ∫ q, dualDensity (fun q => arr (W (η, q))) t.1 t.2 q ∂κ η) m := by
    apply ((kernelScore_regular (κ := κ) hW).1 t).aestronglyMeasurable.congr
    filter_upwards [hgood] with η hη
    exact (kernelScore_test a hη).trans (fibreDual_eq_integral _ a hη)
  refine (hf.2.mono' hmeas ?_).congr ?_
  · exact ae_of_all _ fun η => norm_integral_le_integral_norm _
  · filter_upwards [hgood] with η hη
    exact (fibreDual_eq_integral (w := w) _ a hη).symm

private theorem countableTests (hW : Measurable W) :
    ∃ a : ℕ → Smooth 𝕜 ι n p,
      (∀ η, (⨆ j, (kernelScore κ W η (continuousTest w (a j)) : EReal)) =
        ⨆ b : Smooth 𝕜 ι n p, (kernelScore κ W η (continuousTest w b) : EReal)) := by
  classical
  let T := Set.range (continuousTest (𝕜 := 𝕜) (n := n) (p := p) w)
  obtain ⟨hm, hc⟩ := kernelScore_regular (κ := κ) hW
  obtain ⟨D, hDT, hDc, hD, _⟩ := MeasurableTests.proof X (ContinuousTests 𝕜 ι n p)
    T (kernelScore κ W) (fun b _ => hm b) (fun η => (hc η).continuousOn)
  let z := continuousTest w (zeroTest : Smooth 𝕜 ι n p)
  obtain ⟨t, ht⟩ := (hDc.insert z).exists_eq_range (Set.insert_nonempty z D)
  have htT (j : ℕ) : t j ∈ T := by
    have hj : t j ∈ insert z D := ht ▸ Set.mem_range_self j
    rcases Set.mem_insert_iff.mp hj with h | h
    · exact h ▸ Set.mem_range_self _
    · exact hDT h
  choose a ha using htT
  refine ⟨a, fun η => le_antisymm ?_ ?_⟩
  · exact iSup_le fun j =>
      le_iSup (fun b => (kernelScore κ W η (continuousTest w b) : EReal)) (a j)
  · have hle : (⨆ b ∈ D, (kernelScore κ W η b : EReal)) ≤
        ⨆ j, (kernelScore κ W η (continuousTest w (a j)) : EReal) := by
      apply iSup₂_le
      intro b hb
      have hb' : b ∈ Set.range t := ht ▸ Set.mem_insert_of_mem z hb
      obtain ⟨j, rfl⟩ := hb'
      rw [← ha j]
      exact le_iSup (fun k => (kernelScore κ W η (continuousTest w (a k)) : EReal)) j
    rw [← hD η] at hle
    exact iSup_le fun b => (le_iSup₂ (f := fun t (_ : t ∈ T) =>
      (kernelScore κ W η t : EReal)) (continuousTest w b) (Set.mem_range_self b)).trans hle

end Exterior

section FiniteTests

variable {X : Type} [MeasurableSpace X]

open Classical in
private def bestIndex (f : ℕ → X → ℝ) : (N : ℕ) → X → Fin (N + 1)
  | 0 => fun _ => 0
  | N + 1 => fun η =>
      if f (N + 1) η ≤ f (bestIndex f N η).val η then (bestIndex f N η).castSucc
      else Fin.last (N + 1)

private theorem measurable_choice {K : ℕ} {f : Fin K → X → ℝ} {σ : X → Fin K}
    (hf : ∀ i, Measurable (f i)) (hσ : Measurable σ) :
    Measurable fun η => f (σ η) η :=
  (measurable_from_prod_countable_right (f := fun z : Fin K × X => f z.1 z.2) hf).comp
    (hσ.prodMk measurable_id)

private theorem bestIndex_measurable (f : ℕ → X → ℝ) (hf : ∀ j, Measurable (f j)) :
    ∀ N, Measurable (bestIndex f N) := by
  intro N
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    exact Measurable.ite (measurableSet_le (hf _) (measurable_choice (fun j => hf j.val) ih))
      ((measurable_of_countable Fin.castSucc).comp ih) measurable_const

omit [MeasurableSpace X] in
private theorem bestIndex_step (f : ℕ → X → ℝ) (η : X) (N : ℕ) :
    f (bestIndex f (N + 1) η).val η = max (f (N + 1) η) (f (bestIndex f N η).val η) := by
  classical
  by_cases h : f (N + 1) η ≤ f (bestIndex f N η).val η
  · simp only [bestIndex, ite_eq_left h, Fin.val_castSucc, max_eq_right h]
  · simp only [bestIndex, ite_eq_right h, Fin.val_last, max_eq_left (le_of_not_ge h)]

omit [MeasurableSpace X] in
private theorem le_bestIndex (f : ℕ → X → ℝ) (η : X) (N : ℕ) :
    ∀ j ≤ N, f j η ≤ f (bestIndex f N η).val η := by
  induction N with
  | zero => simp [bestIndex]
  | succ N ih =>
    intro j hj
    rw [bestIndex_step f η N]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact (ih j (Nat.le_of_lt_succ h)).trans (le_max_right _ _)
    · exact le_max_left _ _

omit [MeasurableSpace X] in
private theorem bestIndex_tendsto (f : ℕ → X → ℝ) (η : X) (c : ℝ)
    (hle : ∀ j, f j η ≤ c) (hsup : (⨆ j, (f j η : EReal)) = (c : EReal)) :
    Tendsto (fun N => f (bestIndex f N η).val η) atTop (𝓝 c) := by
  let g := fun N => f (bestIndex f N η).val η
  have hmono : Monotone g :=
    monotone_nat_of_le_succ fun N => by
      change g N ≤ f (bestIndex f (N + 1) η).val η
      rw [bestIndex_step f η N]
      exact le_max_right _ _
  have hb : BddAbove (Set.range g) := ⟨c, Set.forall_mem_range.mpr fun N => hle _⟩
  have he : (⨆ N, g N) = c := by
    apply le_antisymm (ciSup_le fun _ => hle _)
    apply EReal.coe_le_coe_iff.mp
    rw [← hsup]
    exact iSup_le fun j => EReal.coe_le_coe_iff.mpr
      ((le_bestIndex f η j j le_rfl).trans (le_ciSup hb j))
  simpa only [he] using tendsto_atTop_ciSup hmono hb

private theorem integrable_choice {μ : Measure X} {K : ℕ} {f : Fin K → X → ℝ}
    {σ : X → Fin K} (hf : ∀ i, Integrable (f i) μ) (hσ : Measurable σ) :
    Integrable (fun η => f (σ η) η) μ := by
  classical
  let layer (i : Fin K) := {η | σ η = i}
  have hmeas (i : Fin K) : MeasurableSet (layer i) := hσ (measurableSet_singleton i)
  have hi := integrable_finsetSum Finset.univ fun i _ => (hf i).indicator (hmeas i)
  convert hi using 1
  funext η
  rw [Finset.sum_eq_single (σ η)]
  · exact (Set.indicator_of_mem (show η ∈ layer (σ η) from rfl) _).symm
  · intro i _ hi
    exact Set.indicator_of_notMem (show η ∉ layer i from Ne.symm hi) _
  · simp

private theorem integral_sup_finite_choices {A : Type} {m : Measure X}
    (f g : A → X → ℝ) (c : X → ℝ) (a : ℕ → A)
    (hf : ∀ b, Integrable (f b) m) (hg : ∀ b, Measurable (g b))
    (hmatch : ∀ᵐ η ∂m, ∀ b, f b η = g b η) (hc : Integrable c m)
    (hpoint : ∀ᵐ η ∂m, (∀ b, g b η ≤ c η) ∧ 0 ≤ g (a 0) η ∧
      (⨆ j, (g (a j) η : EReal)) = (c η : EReal)) :
    IsLUB {d : ℝ | ∃ (N : ℕ) (b : Fin (N + 1) → A) (σ : X → Fin (N + 1)),
        Measurable σ ∧ d = ∫ η, f (b (σ η)) η ∂m}
      (∫ η, c η ∂m) := by
  let scores := fun j => g (a j)
  let σ := bestIndex scores
  have hσ N : Measurable (σ N) := bestIndex_measurable scores (fun j => hg (a j)) N
  have hmeas N : Measurable fun η => scores (σ N η).val η :=
    measurable_choice (fun i => hg (a i.val)) (hσ N)
  have hbound N : ∀ᵐ η ∂m, ‖scores (σ N η).val η‖ ≤ c η := by
    filter_upwards [hpoint] with η ⟨hle, hzero, _⟩
    have hnonneg := hzero.trans (le_bestIndex scores η N 0 (Nat.zero_le N))
    exact (Real.norm_of_nonneg hnonneg).trans_le (hle _)
  have htendsto : ∀ᵐ η ∂m, Tendsto (fun N => scores (σ N η).val η) atTop (𝓝 (c η)) := by
    filter_upwards [hpoint] with η ⟨hle, _, hsup⟩
    exact bestIndex_tendsto scores η (c η) (fun _ => hle _) hsup
  have hlim := tendsto_integral_of_dominated_convergence c
    (fun N => (hmeas N).aestronglyMeasurable) hc hbound htendsto
  constructor
  · rintro _ ⟨N, b, τ, hτ, rfl⟩
    refine integral_mono_ae (integrable_choice (fun i => hf (b i)) hτ) hc ?_
    filter_upwards [hpoint, hmatch] with η hη he
    exact (he _).trans_le (hη.1 _)
  · intro d hd
    refine le_of_tendsto' hlim fun N => hd ?_
    refine ⟨N, fun i => a i.val, σ N, hσ N, integral_congr_ae ?_⟩
    filter_upwards [hmatch] with η he
    exact (he _).symm

end FiniteTests

private theorem zeroTest_score [IsFiniteMeasure ν] (W : Config ι n → Idx ι n p → 𝕜) :
    fibreDual ν w W (zeroTest : Smooth 𝕜 ι n p) = 0 := by
  obtain ⟨ha, hb, _⟩ := (SmoothFormClass.proof 𝕜 ι n p zeroTest w).2.2 ν
  rw [zeroTest_val] at ha
  rw [zeroTest_ext] at hb
  unfold fibreDual
  rw [zeroTest_val, zeroTest_ext, class_unique ha class_zero, class_unique hb class_zero]
  simp

theorem FibreDual.proof : FibreDual.Stmt := by
  intro 𝕜 _ ι _ n p X _ κ _ m _ w W hW hL2
  let f (a : Smooth 𝕜 ι n p) (η : X) := fibreDual (κ η) w (fun q => W (η, q)) a
  let g (a : Smooth 𝕜 ι n p) (η : X) := kernelScore κ W η (continuousTest w a)
  let value (η : X) := ‖minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))‖ ^ 2
  obtain ⟨hgood, hbound⟩ := fibre_integrable hW hL2
  have hf : ∀ a, Integrable (f a) m :=
    fixedTest_integrable hW (integrable_arr_sq hW hL2) hgood
  have hg : ∀ a, Measurable (g a) := fun a => (kernelScore_regular (κ := κ) hW).1 _
  have he : ∀ᵐ η ∂m, ∀ a, f a η = g a η := by
    filter_upwards [hgood] with η hη
    exact fun a => (kernelScore_test a hη).symm
  obtain ⟨b, hb⟩ := countableTests (κ := κ) (w := w) hW
  let a : ℕ → Smooth 𝕜 ι n p
    | 0 => zeroTest
    | j + 1 => b j
  have hpoint : ∀ᵐ η ∂m, (∀ t, g t η ≤ value η) ∧ 0 ≤ g (a 0) η ∧
      (⨆ j, (g (a j) η : EReal)) = (value η : EReal) := by
    filter_upwards [he] with η hη
    have hle (t : Smooth 𝕜 ι n p) : g t η ≤ value η :=
      (hη t).symm.trans_le (testScore_le _ t)
    refine ⟨hle, ?_, le_antisymm (iSup_le fun j => EReal.coe_le_coe_iff.mpr (hle _)) ?_⟩
    · rw [← hη (a 0)]
      exact (zeroTest_score (ν := κ η) (w := w) _).ge
    · calc
        (value η : EReal) = ⨆ t, (f t η : EReal) := (pointwise_sup _).symm
        _ = ⨆ t, (g t η : EReal) := by simp only [hη]
        _ = ⨆ j, (g (b j) η : EReal) := (hb η).symm
        _ ≤ ⨆ j, (g (a j) η : EReal) :=
          iSup_le fun j => le_iSup (fun k => (g (a k) η : EReal)) (j + 1)
  have hmeas : AEStronglyMeasurable value m := by
    have hm := (Measurable.iSup fun j => (hg (a j)).coe_real_ereal).ereal_toReal
    apply hm.aestronglyMeasurable.congr
    filter_upwards [hpoint] with η hη
    rw [hη.2.2, EReal.toReal_coe]
  have hv : Integrable value m := by
    apply hbound.mono' hmeas
    filter_upwards [hgood] with η hη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact cost_le_integral (w := w) _ hη
  exact ⟨hv, hf, integral_sup_finite_choices f g value a hf hg he hv hpoint⟩

end

end SigmaModel.Bg
