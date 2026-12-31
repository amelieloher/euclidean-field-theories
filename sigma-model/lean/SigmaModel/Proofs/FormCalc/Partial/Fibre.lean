module

public import SigmaModel.Proofs.FormCalc.Partial.Core
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.Arrays
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.ClassLimit
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-!
# Restriction of the partial gradient to conditional regions

For PartialGraphClosed at L7400–L7407, pass cylinder pairs to the conditional
exterior graph at every finite subset of the retained labels.
Adapted from SigmaModel/Proofs/Bg/Forms/GradientFibre/Proof.lean in this repository.
-/

public section

open MeasureTheory ProbabilityTheory Filter SigmaModel.FormCalc
open scoped ENNReal Topology

namespace SigmaModel.FormCalc.PartialGraphClosed

open Bg Bg.GradientFibre

variable {n t w : ℕ}
  {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem scalar_error_summable (Q : Finset (Site t w))
    (b : ℕ → FunL2 μ) (F : FunL2 μ)
    (hs : Summable fun k => ‖b k - F‖ ^ 2) :
    Summable fun k => ∫ q, ‖scalarArray Q (b k) q - scalarArray Q F q‖ ^ 2 ∂μ := by
  have he (k : ℕ) : (∫ q, ‖scalarArray Q (b k) q - scalarArray Q F q‖ ^ 2 ∂μ) =
      ‖b k - F‖ ^ 2 := by
    rw [← scalarArray_energy Q (b k - F)]
    apply integral_congr_ae
    exact (scalarArray_sub Q (b k) F).mono fun q hq => by
      change _ = ‖scalarArray Q (b k - F) q‖ ^ 2
      rw [hq]
      rfl
  simpa only [he] using hs

private theorem gradient_error_summable (Q : Finset (Site t w))
    (b : ℕ → FormL2 μ) (d : FormL2 μ)
    (hs : Summable fun k => ‖b k - d‖ ^ 2) :
    Summable fun k => ∫ q, ‖gradientArray Q (b k) q - gradientArray Q d q‖ ^ 2 ∂μ := by
  refine (hs.mul_left (Fintype.card (Idx Q n 1) : ℝ)).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun k => ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (gradientArray_energy Q (b k - d))
  exact (gradientArray_sub Q (b k) d).mono fun q hq => by
    change _ = ‖gradientArray Q (b k - d) q‖ ^ 2
    rw [hq]
    rfl

omit [IsProbabilityMeasure μ] in
private theorem ae_glue (β : ℝ) (Q : Finset (Site t w))
    (K : Kernel (Config (Site t w) n) (Config (Site t w) n))
    (hK : K ∘ₘ μ = μ) (hKe : ∀ η, K η = condUpdate β Q η)
    {P : Config (Site t w) n → Prop} (h : ∀ᵐ q ∂μ, P q) :
    ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η) := by
  have h' := Measure.ae_ae_of_ae_comp (hK.symm ▸ h)
  filter_upwards [h'] with η hη
  rw [hKe, condUpdate] at hη
  exact ae_of_ae_map (continuous_glue Q η).measurable.aemeasurable hη

omit [IsProbabilityMeasure μ] in
private theorem conditional_limit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (β : ℝ) (Q : Finset (Site t w))
    (K : Kernel (Config (Site t w) n) (Config (Site t w) n))
    (hK : K ∘ₘ μ = μ) (hKe : ∀ η, K η = condUpdate β Q η)
    (b : ℕ → Config (Site t w) n → E) (v : Config (Site t w) n → E)
    (hb : ∀ k, Measurable (b k)) (hv : Measurable v)
    (hbL : ∀ k, MemLp (b k) 2 μ) (hvL : MemLp v 2 μ)
    (hs : Summable fun k => ∫ q, ‖b k q - v q‖ ^ 2 ∂μ) :
    ∀ᵐ η ∂μ, MemLp (fun q => v (glue Q q η)) 2 (condLaw β Q η) ∧
      Tendsto (fun k => eLpNorm (fun q => b k (glue Q q η) - v (glue Q q η))
        2 (condLaw β Q η)) atTop (𝓝 0) := by
  have hmem := ae_memLp_two_kernel K hv (hK.symm ▸ hvL)
  have ht := ae_tendsto_eLpNorm_kernel_of_summable_sq K (fun k q => b k q - v q)
    (fun k => (hb k).sub hv) (fun k => hK.symm ▸ (hbL k).sub hvL) (hK.symm ▸ hs)
  filter_upwards [hmem, ht] with η hη htη
  rw [hKe, condUpdate] at hη
  have hm : AEMeasurable (fun q => glue Q q η) (condLaw β Q η) :=
    (continuous_glue Q η).measurable.aemeasurable
  refine ⟨hη.comp_of_map hm, htη.congr fun k => ?_⟩
  rw [hKe, condUpdate]
  exact eLpNorm_map_measure ((hb k).sub hv).aestronglyMeasurable hm


omit [IsProbabilityMeasure μ] in
open Classical in
private theorem localArrays (Q : Finset (Site t w)) (S : Set (Site t w))
    (hQS : (Q : Set (Site t w)) ⊆ S) (F : FunL2 μ) (d : FormL2 μ)
    (a : LocalFun (Site t w) n) (hf : F =ᵐ[μ] a.val)
    (hd : d =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ S then a.grad z.1 z.2 else 0) :
    ∀ᵐ q ∂μ, (∀ I, scalarArray Q F q I = a.val q) ∧
      ∀ I : Idx Q n 1, gradientArray Q d q I = a.grad q (I 0).1 (I 0).2 := by
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hd] with q hq hqd
  have h := Measure.ae_count_iff.mp hqd
  refine ⟨fun I => (scalarArray_apply Q F q I).trans hq, fun I => ?_⟩
  have he := h (I 0).1
  have hx : ((I 0).1 : Site t w) ∈ S := hQS (I 0).1.property
  simp only [hx, ite_true] at he
  exact (gradientArray_apply Q d q I).trans
    (congrArg (fun x => x (I 0).2) he)

omit [IsProbabilityMeasure μ] in
private theorem localClass (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (F : FunL2 μ) (d : FormL2 μ)
    (a : LocalFun (Site t w) n)
    (h : ∀ᵐ q ∂condLaw β Q η, (∀ I, scalarArray Q F (glue Q q η) I = a.val (glue Q q η)) ∧
      ∀ I : Idx Q n 1, gradientArray Q d (glue Q q η) I =
        a.grad (glue Q q η) (I 0).1 (I 0).2) :
    ∃ (V : FormSp ℂ (condLaw β Q η) 0) (T : FormSp ℂ (condLaw β Q η) 1),
      IsClass V (fun q => funArr (F (glue Q q η))) ∧
      IsClass T (fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i) ∧
      WithLp.toLp 2 (V, T) ∈ extGraph ℂ (condLaw β Q η) (fun _ => 1) 0 := by
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  let A := PointDual.restrictTest Q η a
  let B := Penalty.localSmooth A
  obtain ⟨hb, hdb, hgraph⟩ := (SmoothFormClass.proof ℂ Q n 0 B (fun _ => 1)).2.2 ν
  refine ⟨cls ν B.val, cls ν (B.ext (fun _ => 1)), ?_, ?_, hgraph⟩
  · filter_upwards [hb, h] with q hq hq'
    rw [show (cls ν B.val).val q = arr (B.val q) from hq]
    apply PiLp.ext
    intro I
    rw [Penalty.smoothScalar_val, Penalty.localSmooth_scalar, Penalty.extendLocal_val,
      PointDual.restrictTest_val, ← hq'.1 I]
    simp [scalarArray_apply, arr, funArr]
  · filter_upwards [hdb, h] with q hq hq'
    rw [show (cls ν (B.ext (fun _ => 1))).val q = arr (B.ext (fun _ => 1) q) from hq]
    apply PiLp.ext
    intro I
    rw [Penalty.smoothScalar_ext, Penalty.localSmooth_scalar, Penalty.extendLocal_grad,
      PointDual.restrictTest_grad, ← hq'.2 I]
    simp [gradientArray_apply, arr, oneArr]

/-- A partial graph element belongs to the conditional exterior graph on each finite subset
of its retained labels. -/
theorem fibre_of_subset (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (hμ : μ.bind (condUpdate β Q) = μ) (S : Set (Site t w))
    (hQS : (Q : Set (Site t w)) ⊆ S) (F : FunL2 μ) (d : FormL2 μ)
    (hFd : WithLp.toLp 2 (F, d) ∈ partialGraph μ S) :
    ∀ᵐ η ∂μ, let ν := condLaw β Q η
      let f := fun q => funArr (F (glue Q q η))
      let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
      IsClass (cls ν f) f ∧ IsClass (cls ν g) g ∧
        WithLp.toLp 2 (cls ν f, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
  classical
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  obtain ⟨b, a, ha, hd, hsF, hsd⟩ := approximate S (WithLp.toLp 2 (F, d)) hFd
  have hF := conditional_limit β Q K hK hKe (fun k => scalarArray Q (b k).fst)
    (scalarArray Q F) (fun k => measurable_scalarArray Q _) (measurable_scalarArray Q _)
    (fun k => scalarArray_memLp Q _) (scalarArray_memLp Q _)
    (scalar_error_summable Q (fun k => (b k).fst) F hsF)
  have hD := conditional_limit β Q K hK hKe (fun k => gradientArray Q (b k).snd)
    (gradientArray Q d) (fun k => measurable_gradientArray Q _) (measurable_gradientArray Q _)
    (fun k => gradientArray_memLp Q _) (gradientArray_memLp Q _)
    (gradient_error_summable Q (fun k => (b k).snd) d hsd)
  have hloc := ae_all_iff.2 fun k =>
    ae_glue β Q K hK hKe (localArrays Q S hQS (b k).fst (b k).snd (a k) (ha k) (hd k))
  filter_upwards [hF, hD, hloc] with η hFη hDη hlocη
  let ν := condLaw β Q η
  let f : Config Q n → Idx Q n 0 → ℂ := fun q => funArr (F (glue Q q η))
  let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
  let f' : ℕ → Config Q n → Idx Q n 0 → ℂ :=
    fun k q => funArr ((b k).fst (glue Q q η))
  let g' := fun k q =>
    oneArr fun (x : Q) (i : Fin n) => (b k).snd (glue Q q η, (x : Site t w)) i
  choose V T hV hT hgraph using fun k =>
    localClass hn β Q η (b k).fst (b k).snd (a k) (hlocη k)
  have heF (u : FunL2 μ) (q : Config (Site t w) n) :
      scalarArray Q u q = arr (funArr (u q)) := by
    apply PiLp.ext
    intro I
    simp [scalarArray_apply, arr, funArr]
  have heD (u : FormL2 μ) (q : Config (Site t w) n) :
      gradientArray Q u q = arr (oneArr fun (x : Q) (i : Fin n) => u (q, (x : Site t w)) i) := by
    apply PiLp.ext
    intro I
    simp [gradientArray_apply, arr, oneArr]
  simp_rw [heF] at hFη
  simp_rw [heD] at hDη
  obtain ⟨hf, hVF⟩ := isClass_tendsto_of_eLpNorm V f' f hV hFη.1 hFη.2
  obtain ⟨hg, hTD⟩ := isClass_tendsto_of_eLpNorm T g' g hT hDη.1 hDη.2
  refine ⟨hf, hg, ?_⟩
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp
      (hVF.prodMk_nhds hTD)) (.of_forall hgraph)

omit [IsProbabilityMeasure μ] in
private theorem ae_of_glue (β : ℝ) (Q : Finset (Site t w))
    (K : Kernel (Config (Site t w) n) (Config (Site t w) n))
    (hK : K ∘ₘ μ = μ) (hKe : ∀ η, K η = condUpdate β Q η)
    {P : Config (Site t w) n → Prop} (hP : MeasurableSet {q | P q})
    (h : ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η)) :
    ∀ᵐ q ∂μ, P q := by
  rw [← hK]
  apply Measure.ae_comp_of_ae_ae hP
  filter_upwards [h] with η hη
  rw [hKe, condUpdate, ae_map_iff (continuous_glue Q η).measurable.aemeasurable hP]
  exact hη

/-- A conditional exterior graph is single-valued, including in dimension one. -/
private theorem cond_extGraph_single (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (T : FormSp ℂ (condLaw β Q η) 1)
    (hT : WithLp.toLp 2 (0, T) ∈ extGraph ℂ (condLaw β Q η) (fun _ => 1) 0) :
    T = 0 := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 Q η
  let U (u : Q → Amb n) :=
    pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η) u + c
  have he : condLaw β Q η = expLaw U := by
    simpa [U, withDensity_one] using hc (fun _ => 0) continuous_const
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := by
    unfold U
    apply ContDiff.add _ contDiff_const
    unfold pairPotential
    apply ContDiff.neg
    apply ContDiff.mul contDiff_const
    apply ContDiff.add
    · apply ContDiff.div_const
      exact ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
        contDiff_const.mul ((contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y))
    · exact ContDiff.sum fun x _ =>
        contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  revert T
  rw [he]
  exact (ExtGraphClosed.proof ℂ Q n 0 U hU (fun _ => 1)).1

omit [IsProbabilityMeasure μ] in
private theorem zero_site_of_fibre (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (F : FunL2 μ) (d : FormL2 μ)
    (h0 : ∀ᵐ q ∂condLaw β Q η, F (glue Q q η) = 0)
    (hgraph : let ν := condLaw β Q η
      let f := fun q => funArr (F (glue Q q η))
      let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
      IsClass (cls ν f) f ∧ IsClass (cls ν g) g ∧
        WithLp.toLp 2 (cls ν f, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (x : Q) : ∀ᵐ q ∂condLaw β Q η, d (glue Q q η, (x : Site t w)) = 0 := by
  let ν := condLaw β Q η
  let f : Config Q n → Idx Q n 0 → ℂ := fun q => funArr (F (glue Q q η))
  let g : Config Q n → Idx Q n 1 → ℂ :=
    fun q => oneArr fun (y : Q) (i : Fin n) => d (glue Q q η, (y : Site t w)) i
  rcases hgraph with ⟨hf, hg, hG⟩
  have hF : cls ν f = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hf, h0, Lp.coeFn_zero (E := Arr ℂ Q n 0) (p := 2) (μ := ν)]
      with q hq hq0 hz
    change (cls ν f : Config Q n → Arr ℂ Q n 0) q = (0 : Lp _ 2 ν) q
    rw [hq, hz]
    apply PiLp.ext
    intro I
    simp [arr, funArr, hq0]
  have hG' : WithLp.toLp 2 (0, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
    change WithLp.toLp 2 (cls ν f, cls ν g) ∈ _ at hG
    rwa [hF] at hG
  have hD := cond_extGraph_single hn β Q η (cls ν g) hG'
  filter_upwards [hg, Lp.coeFn_zero (E := Arr ℂ Q n 1) (p := 2) (μ := ν)] with q hq hz
  have he : arr (g q) = 0 := by
    change (cls ν g : Config Q n → Arr ℂ Q n 1) q = arr (g q) at hq
    rw [hD] at hq
    exact hq.symm.trans hz
  apply PiLp.ext
  intro i
  have hi := congrArg (fun v : Arr ℂ Q n 1 => v (fun _ => (x, i))) he
  simpa [g, arr, oneArr] using hi

private theorem zero_site (hn : 0 < n) (β : ℝ) (hμ : IsGibbsLaw β μ)
    (S : Set (Site t w)) (d : FormL2 μ)
    (hd : WithLp.toLp 2 (0, d) ∈ partialGraph μ S) (x : Site t w) :
    ∀ᵐ q ∂μ, d (q, x) = 0 := by
  classical
  by_cases hx : x ∈ S
  · let Q : Finset (Site t w) := {x}
    have hQS : (Q : Set (Site t w)) ⊆ S := by simpa [Q] using hx
    let y : Q := ⟨x, Finset.mem_singleton_self x⟩
    obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
    have hK : K ∘ₘ μ = μ := by
      change μ.bind (fun η => K η) = μ
      simpa only [hKe] using hμ.2 Q
    have hG := fibre_of_subset hn β Q (hμ.2 Q) S hQS 0 d hd
    have h0 := ae_glue β Q K hK hKe (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ))
    apply ae_of_glue β Q K hK hKe
      (measurableSet_eq_fun ((Lp.stronglyMeasurable d).measurable.comp
        (measurable_id.prodMk measurable_const)) measurable_const)
    filter_upwards [hG, h0] with η hη hη0
    exact zero_site_of_fibre hn β Q η 0 d hη0 hη y
  · have h := supported S (WithLp.toLp 2 (0, d)) hd
    filter_upwards [Measure.ae_ae_of_ae_prod h] with q hq
    exact (Measure.ae_count_iff.mp hq x) hx

/-- For a Gibbs law the closed partial graph has no nonzero vertical elements. -/
theorem single_valued (hn : 0 < n) (β : ℝ) (hμ : IsGibbsLaw β μ)
    (S : Set (Site t w)) (d : FormL2 μ)
    (hd : WithLp.toLp 2 (0, d) ∈ partialGraph μ S) : d = 0 := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  change ∀ᵐ z ∂μ.prod Measure.count, d z = 0
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable d).measurable measurable_const)).2
  filter_upwards [ae_all_iff.2 (zero_site hn β hμ S d hd)] with q hq
  exact .of_forall hq

/-- The closed partial gradients and restriction of the full gradient (L7400–L7407). -/
theorem proof : PartialGraphClosed.Stmt := by
  intro n t w hn β μ _ hμ
  refine ⟨univ_eq, fun S => ⟨⟨Submodule.isClosed_topologicalClosure _,
    single_valued hn β hμ S, dense_domain S⟩, ?_⟩⟩
  intro F d dS h hd
  exact restrict_graph S F d dS h hd

end SigmaModel.FormCalc.PartialGraphClosed
