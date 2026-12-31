module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Proofs.Gap.GradHistory

/-!
# The tests of the levels as iterated means
P2:L935–938, L3492–3503. With the identities of the reverse kernels, one step of the test is the
mean over the history law followed by the mean over the residual law of `projectedTest`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Grad Hist Stiff Del

/-- Real and imaginary parts of a mean over an image law. -/
theorem Gap.reverse_mean {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X] {μ : Measure Γ}
    [IsFiniteMeasure μ] {u : Γ → X} (hu : Measurable u) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ((∫ x, (f x).re ∂μ.map u : ℝ) : ℂ) + Complex.I * ((∫ x, (f x).im ∂μ.map u : ℝ) : ℂ) =
      ∫ γ, f (u γ) ∂μ := by
  have hi : Integrable (fun γ => f (u γ)) μ :=
    Integrable.of_bound (hf.comp hu).aestronglyMeasurable C (.of_forall fun _ => hC _)
  have h1 := integral_map (μ := μ) hu.aemeasurable
    (Complex.measurable_re.comp hf).aestronglyMeasurable
  have h2 := integral_map (μ := μ) hu.aemeasurable
    (Complex.measurable_im.comp hf).aestronglyMeasurable
  simp only [Function.comp_apply] at h1 h2
  have h := integral_re_add_im hi
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex,
    Complex.coe_algebraMap] at h
  rw [h1,h2,mul_comm]
  exact h

variable {s : Schedule} {hs : s.Valid}

/-- The tests of all levels are measurable with the bound of the first test. -/
theorem Gap.test_bounded {K : ReverseKernels s hs false} (h₀ : IsMarkovKernel K.initial)
    (h₁ : ∀ i, IsMarkovKernel (K.steps i)) {f : Config (s.LevelSite false 0) s.n → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    ∀ i : Fin (s.J+1), Measurable (K.test f i) ∧ ∀ q, ‖K.test f i q‖ ≤ C := by
  have hm : ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (κ : Kernel A B)
      (_ : IsMarkovKernel κ) {g : B → ℝ}, Measurable g → (∀ q, ‖g q‖ ≤ C) →
      Measurable (fun a => ∫ x, g x ∂κ a) ∧ ∀ a, ‖∫ x, g x ∂κ a‖ ≤ C := by
    intro A B _ _ κ _ g hg hgC
    refine ⟨(hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable,fun a => ?_⟩
    refine (norm_integral_le_of_norm_le_const (.of_forall hgC)).trans_eq ?_
    rw [probReal_univ,mul_one]
  intro i
  induction i using Fin.induction with
  | zero => exact hm K.initial h₀ hf hC
  | succ i ih => exact hm (K.steps i) (h₁ i) ih.1 ih.2

theorem Gap.projected_bounded {K : ReverseKernels s hs false} (h₀ : IsMarkovKernel K.initial)
    (h₁ : ∀ i, IsMarkovKernel (K.steps i)) {f : Config (s.LevelSite false 0) s.n → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin (s.J+1)) :
    Measurable (projected K f i) ∧ ∀ q, ‖projected K f i q‖ ≤ C+C := by
  obtain ⟨m1,b1⟩ := Gap.test_bounded h₀ h₁ (Complex.measurable_re.comp hf)
    (fun q => (Complex.abs_re_le_norm _).trans (hC q)) i
  obtain ⟨m2,b2⟩ := Gap.test_bounded h₀ h₁ (Complex.measurable_im.comp hf)
    (fun q => (Complex.abs_im_le_norm _).trans (hC q)) i
  refine ⟨(Complex.measurable_ofReal.comp m1).add
    (measurable_const.mul (Complex.measurable_ofReal.comp m2)),fun q => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]
    exact b1 q
  · rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact b2 q

/-- One step of the projected test. -/
theorem Gap.projected_succ {D : Chain s hs} {φ : ℝ → ℝ} {t : Tests} {K : ReverseKernels s hs false}
    (hK : ReverseIdentities D φ t K) {f : Config (s.LevelSite false 0) s.n → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin s.J) {V : Config (s.grid hs false i).Y s.n}
    (hV : V ∈ chart t.τ) :
    letI := (D.steps false i).order
    let g := s.grid hs false i
    let h := (D.steps false i).data
    let μ := g.conditionalFine φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.Z ∅) V
    IsProbabilityMeasure μ →
    IsProbabilityMeasure (g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V) →
    IsFiniteMeasure (h.weights ∅).reference →
    Measurable (Function.uncurry (h.weights ∅).weight) →
    Measurable (Function.uncurry (h.weights ∅).undo) →
    projected K f i.succ V = ∫ q, historyMean h (projected K f i.castSucc) (q,V) ∂μ := by
  let := (D.steps false i).order
  intro g h μ hμ hj hfin hw hu
  obtain ⟨h₀,h₁,-,-,-,hst⟩ := hK
  obtain ⟨hm,hb⟩ := Gap.projected_bounded h₀ h₁ hf hC i.castSucc
  have hst := hst i V hV
  have hu' : Measurable (fun z : State g.X g.Y s.n × h.Collection =>
      (Collection.undo z.2 z.1).1) := hu
  have h1 := Gap.reverse_mean (μ := g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V) hu' hm hb
  have hre : ∀ q, (projected K f i.castSucc q).re = K.test (fun x => (f x).re) i.castSucc q := by
    intro q; simp [projected]
  have him : ∀ q, (projected K f i.castSucc q).im = K.test (fun x => (f x).im) i.castSucc q := by
    intro q; simp [projected]
  have h2 : ∀ W : Config (s.LevelSite false i.succ) s.n, projected K f i.succ W =
      ((∫ x, (projected K f i.castSucc x).re ∂K.steps i W : ℝ) : ℂ) +
        Complex.I * ((∫ x, (projected K f i.castSucc x).im ∂K.steps i W : ℝ) : ℂ) := by
    intro W
    exact congrArg₂ (fun A B : Config (s.LevelSite false i.castSucc) s.n → ℝ =>
      ((∫ x, A x ∂K.steps i W : ℝ) : ℂ) + Complex.I * ((∫ x, B x ∂K.steps i W : ℝ) : ℂ))
      (funext hre).symm (funext him).symm
  refine (h2 V).trans ?_
  rw [hst]
  refine h1.trans ?_
  have hκ : Measurable (fun q : Config g.X s.n => (h.weights ∅).joint (q,V)) :=
    (HistoryObservationKernel.measurable_joint _ hw).comp measurable_prodMk_right
  have hF : Measurable (fun z : State g.X g.Y s.n × h.Collection =>
      projected K f i.castSucc (Collection.undo z.2 z.1).1) := hm.comp hu'
  have : IsFiniteMeasure (μ.bind fun q => (h.weights ∅).joint (q,V)) := by
    have := hj
    change IsFiniteMeasure (g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V)
    infer_instance
  refine (Gap.integral_bind (μ := μ) hκ
    (Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall fun z => hb _))).trans ?_
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable

end SigmaModel
