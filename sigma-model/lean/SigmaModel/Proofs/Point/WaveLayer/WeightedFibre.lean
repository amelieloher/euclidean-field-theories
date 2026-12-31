module

public import SigmaModel.Proofs.Point.WaveLayer.GraphMasks
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.Arrays
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.ClassLimit
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Field.Dual.Tests
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-! Weighted finite-fibre restriction for the graph comparison at L7436.
Adapted from this repository's Bg/Forms/GradientFibre/Proof.lean. -/

public section

open MeasureTheory ProbabilityTheory Filter SigmaModel.FormCalc
open scoped ENNReal Topology

namespace SigmaModel.WaveLayer

open Bg GradientFibre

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


open Classical in
omit [IsProbabilityMeasure μ] in
private theorem localArrays (Q : Finset (Site t w)) (S : Set (Site t w))
    (F : FunL2 μ) (d : FormL2 μ)
    (a : LocalFun (Site t w) n) (hf : F =ᵐ[μ] a.val)
    (hd : d =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ S then a.grad z.1 z.2 else 0) :
    ∀ᵐ q ∂μ, (∀ I, scalarArray Q F q I = a.val q) ∧
      ∀ I : Idx Q n 1, gradientArray Q d q I =
        if (I 0).1.val ∈ S then a.grad q (I 0).1 (I 0).2 else 0 := by
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hd] with q hq hqd
  have h := Measure.ae_count_iff.mp hqd
  refine ⟨fun I => (scalarArray_apply Q F q I).trans hq, fun I => ?_⟩
  rw [gradientArray_apply, h]
  split <;> rfl


/-- The degree-zero exterior derivative with site speeds is the weighted unit-speed derivative. -/
theorem weighted_ext {ι : Type} [Fintype ι] (B : Smooth ℂ ι n 0)
    (w : ι → ℝ) (q : Config ι n) (I : Idx ι n 1) :
    arr (B.ext w q) I = (w (I 0).1 : ℂ) * arr (B.ext (fun _ => 1) q) I := by
  simp [arr, Smooth.ext]

open Classical in
omit [IsProbabilityMeasure μ] in
private theorem localClass (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (S : Set (Site t w)) (η : Config (Site t w) n) (F : FunL2 μ) (d : FormL2 μ)
    (a : LocalFun (Site t w) n)
    (h : ∀ᵐ q ∂condLaw β Q η, (∀ I, scalarArray Q F (glue Q q η) I = a.val (glue Q q η)) ∧
      ∀ I : Idx Q n 1, gradientArray Q d (glue Q q η) I =
        (if (I 0).1.val ∈ S then a.grad (glue Q q η) (I 0).1 (I 0).2 else 0)) :
    ∃ (V : FormSp ℂ (condLaw β Q η) 0) (T : FormSp ℂ (condLaw β Q η) 1),
      IsClass V (fun q => funArr (F (glue Q q η))) ∧
      IsClass T (fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i) ∧
      WithLp.toLp 2 (V, T) ∈
        extGraph ℂ (condLaw β Q η) (fun x => if x.val ∈ S then 1 else 0) 0 := by
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  let A := PointDual.restrictTest Q η a
  let B := Penalty.localSmooth A
  let w : Q → ℝ := fun x => if x.val ∈ S then 1 else 0
  obtain ⟨hb, hdb, hgraph⟩ := (SmoothFormClass.proof ℂ Q n 0 B w).2.2 ν
  refine ⟨cls ν B.val, cls ν (B.ext w), ?_, ?_, hgraph⟩
  · filter_upwards [hb, h] with q hq hq'
    rw [show (cls ν B.val).val q = arr (B.val q) from hq]
    apply PiLp.ext
    intro I
    rw [Penalty.smoothScalar_val, Penalty.localSmooth_scalar, Penalty.extendLocal_val,
      PointDual.restrictTest_val, ← hq'.1 I]
    simp [scalarArray_apply, arr, funArr]
  · filter_upwards [hdb, h] with q hq hq'
    rw [show (cls ν (B.ext w)).val q = arr (B.ext w q) from hq]
    apply PiLp.ext
    intro I
    rw [weighted_ext B w q I]
    rw [Penalty.smoothScalar_ext, Penalty.localSmooth_scalar, Penalty.extendLocal_grad,
      PointDual.restrictTest_grad]
    have hI := hq'.2 I
    rw [gradientArray_apply] at hI
    by_cases hi : (I 0).1.val ∈ S <;> simp [w, hi, hI, arr, oneArr]


open Classical in
/-- Restrict an arbitrary partial gradient to a finite conditional box. -/
theorem partial_fibre (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (hμ : μ.bind (condUpdate β Q) = μ) (S : Set (Site t w))
    (F : FunL2 μ) (d : FormL2 μ) (hFd : WithLp.toLp 2 (F,d) ∈ partialGraph μ S) :
    ∀ᵐ η ∂μ, let ν := condLaw β Q η
      let f := fun q => funArr (F (glue Q q η))
      let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
      IsClass (cls ν f) f ∧ IsClass (cls ν g) g ∧
        WithLp.toLp 2 (cls ν f, cls ν g) ∈
          extGraph ℂ ν (fun x => if x.val ∈ S then 1 else 0) 0 := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  obtain ⟨b, a, ha, hd, hsF, hsd⟩ := partial_approximate S (WithLp.toLp 2 (F, d)) hFd
  have hF := conditional_limit β Q K hK hKe (fun k => scalarArray Q (b k).fst)
    (scalarArray Q F) (fun k => measurable_scalarArray Q _) (measurable_scalarArray Q _)
    (fun k => scalarArray_memLp Q _) (scalarArray_memLp Q _)
    (scalar_error_summable Q (fun k => (b k).fst) F hsF)
  have hD := conditional_limit β Q K hK hKe (fun k => gradientArray Q (b k).snd)
    (gradientArray Q d) (fun k => measurable_gradientArray Q _) (measurable_gradientArray Q _)
    (fun k => gradientArray_memLp Q _) (gradientArray_memLp Q _)
    (gradient_error_summable Q (fun k => (b k).snd) d hsd)
  have hloc := ae_all_iff.2 fun k =>
    ConditionalWave.ae_glue hn Q hμ (localArrays Q S (b k).fst (b k).snd (a k) (ha k) (hd k))
  filter_upwards [hF, hD, hloc] with η hFη hDη hlocη
  let ν := condLaw β Q η
  let f : Config Q n → Idx Q n 0 → ℂ := fun q => funArr (F (glue Q q η))
  let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
  let f' : ℕ → Config Q n → Idx Q n 0 → ℂ :=
    fun k q => funArr ((b k).fst (glue Q q η))
  let g' := fun k q =>
    oneArr fun (x : Q) (i : Fin n) => (b k).snd (glue Q q η, (x : Site t w)) i
  choose V T hV hT hgraph using fun k =>
    localClass hn β Q S η (b k).fst (b k).snd (a k) (hlocη k)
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


end SigmaModel.WaveLayer
