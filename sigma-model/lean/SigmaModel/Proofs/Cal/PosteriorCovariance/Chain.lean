module

public import SigmaModel.Statements.Cal.Posterior
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The conditional means of the reverse chain
For `CalPosteriorCovariance`, P2:L4701–4704: conditional means of tests given the field of a level,
their recursion through one reverse step, and the comparison of covariances under one step when the
conditional means are replaced by local functions.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalPosteriorCovariance

open Compact Stiff Cal

/-- Two functions close on a set carrying a probability have close means. -/
theorem abs_integral_sub_le {X : Type*} [MeasurableSpace X] {κ : Measure X}
    [IsProbabilityMeasure κ] {S : Set X} (hS : ∀ᵐ U ∂κ, U ∈ S) {a b : X → ℝ}
    (ha : Integrable a κ) (hb : Integrable b κ) {e : ℝ} (h : ∀ U ∈ S, |a U - b U| ≤ e) :
    |(∫ U, a U ∂κ) - ∫ U, b U ∂κ| ≤ e := by
  rw [← integral_sub ha hb, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := e) ?_).trans (by simp)
  filter_upwards [hS] with U hU using h U hU

theorem integrable_of_abs_le_one {X : Type*} [MeasurableSpace X] {κ : Measure X}
    [IsFiniteMeasure κ] {a : X → ℝ} (ha : Measurable a) (h : ∀ U, |a U| ≤ 1) :
    Integrable a κ :=
  Integrable.of_bound ha.aestronglyMeasurable 1 (ae_of_all _ h)

theorem abs_integral_le_one {X : Type*} [MeasurableSpace X] {κ : Measure X}
    [IsProbabilityMeasure κ] {a : X → ℝ} (h : ∀ U, |a U| ≤ 1) : |∫ U, a U ∂κ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ h)).trans (by simp)

theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

private theorem abs_mul_sub_mul_le {a b c d e₁ e₂ : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (h1 : |a - c| ≤ e₁) (h2 : |b - d| ≤ e₂) : |a * b - c * d| ≤ e₁ + e₂ := by
  have e : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans h1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h2

/-- One step of the covariance recursion: the covariance inside the step is read on local
approximations `F, G` of the conditional means `a, b`. -/
theorem abs_cov_step_le {X : Type*} [MeasurableSpace X] {κ : Measure X}
    [IsProbabilityMeasure κ] {S : Set X} (hS : ∀ᵐ U ∂κ, U ∈ S) {a b F G Φ : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hF : Measurable F) (hG : Measurable G)
    (hΦ : Measurable Φ) (a1 : ∀ U, |a U| ≤ 1) (b1 : ∀ U, |b U| ≤ 1) (F1 : ∀ U, |F U| ≤ 1)
    (G1 : ∀ U, |G U| ≤ 1) (Φ1 : ∀ U, |Φ U| ≤ 1) {e₁ e₂ ec d : ℝ}
    (h1 : ∀ U ∈ S, |a U - F U| ≤ e₁) (h2 : ∀ U ∈ S, |b U - G U| ≤ e₂)
    (hc : ∀ U ∈ S, |Φ U - a U * b U| ≤ ec)
    (hd : |(∫ U, F U * G U ∂κ) - (∫ U, F U ∂κ) * ∫ U, G U ∂κ| ≤ d) :
    |(∫ U, Φ U ∂κ) - (∫ U, a U ∂κ) * ∫ U, b U ∂κ| ≤ ec + d + 2 * (e₁ + e₂) := by
  have iab : Integrable (fun U => a U * b U) κ :=
    integrable_of_abs_le_one (ha.mul hb) fun U => abs_mul_le_one (a1 U) (b1 U)
  have iFG : Integrable (fun U => F U * G U) κ :=
    integrable_of_abs_le_one (hF.mul hG) fun U => abs_mul_le_one (F1 U) (G1 U)
  have p1 : |(∫ U, Φ U ∂κ) - ∫ U, a U * b U ∂κ| ≤ ec :=
    abs_integral_sub_le hS (integrable_of_abs_le_one hΦ Φ1) iab hc
  have p2 : |(∫ U, a U * b U ∂κ) - ∫ U, F U * G U ∂κ| ≤ e₁ + e₂ :=
    abs_integral_sub_le hS iab iFG fun U hU =>
      abs_mul_sub_mul_le (b1 U) (F1 U) (h1 U hU) (h2 U hU)
  have q1 := abs_integral_sub_le hS (integrable_of_abs_le_one (κ := κ) ha a1)
    (integrable_of_abs_le_one hF F1) h1
  have q2 := abs_integral_sub_le hS (integrable_of_abs_le_one (κ := κ) hb b1)
    (integrable_of_abs_le_one hG G1) h2
  have p3 : |(∫ U, a U ∂κ) * (∫ U, b U ∂κ) - (∫ U, F U ∂κ) * ∫ U, G U ∂κ| ≤ e₁ + e₂ :=
    abs_mul_sub_mul_le (abs_integral_le_one b1) (abs_integral_le_one F1) q1 q2
  rw [abs_le] at p1 p2 p3 hd ⊢
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, hd.1, hd.2]

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The conditional mean of a test given the field of the level `m`. -/
@[expose] noncomputable def levelMean (E : Reference D true) (t : Target s)
    (f : Level s true t.level → ℝ) (m : Fin (s.J+1)) (U : Level s true m) : ℝ :=
  ∫ z, f (t.field z) ∂E.givenV m U

/-- The conditional mean of the product of two tests. -/
@[expose] noncomputable def pairMean (E : Reference D true) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ) (m : Fin (s.J+1))
    (U : Level s true m) : ℝ :=
  ∫ z, f (t.field z) * g (t'.field z) ∂E.givenV m U

/-- The field of a target read from the fields up to a level above it. -/
def readField (t : Target s) {m : Fin (s.J+1)} :
    t.level ≤ m → Prefix s true m → Level s true t.level :=
  match t with
  | none => fun _ p => p.1
  | some k => fun h p => p.2 ⟨k, h⟩

theorem readField_prefix (t : Target s) {m : Fin (s.J+1)} (h : t.level ≤ m) (z : Run s true) :
    readField t h (Run.prefix m z) = t.field z := by
  cases t <;> rfl

theorem measurable_readField (t : Target s) {m : Fin (s.J+1)} (h : t.level ≤ m) :
    Measurable (readField t h) := by
  cases t with
  | none => exact measurable_fst
  | some k => exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_field (t : Target s) : Measurable (t.field (ref := true)) := by
  cases t with
  | none => exact measurable_fst.fst
  | some k => exact (measurable_pi_apply k).comp measurable_fst.snd

private theorem measurable_prefix (m : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) m) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun k =>
    (measurable_pi_apply k.val).comp measurable_fst.snd)

theorem measurable_levelMean (E : Reference D true) (t : Target s)
    {f : Level s true t.level → ℝ} (hf : Measurable f) (m : Fin (s.J+1)) :
    Measurable (levelMean E t f m) :=
  ((hf.comp (measurable_field t)).stronglyMeasurable.integral_kernel
    (κ := E.givenV m)).measurable

theorem measurable_pairMean (E : Reference D true) (t t' : Target s)
    {f : Level s true t.level → ℝ} {g : Level s true t'.level → ℝ} (hf : Measurable f)
    (hg : Measurable g) (m : Fin (s.J+1)) : Measurable (pairMean E t t' f g m) :=
  (((hf.comp (measurable_field t)).mul
    (hg.comp (measurable_field t'))).stronglyMeasurable.integral_kernel
      (κ := E.givenV m)).measurable

/-- Given the field of its own level a test is a constant. -/
theorem levelMean_self {E : Reference D true} (hM : E.Markov) {t : Tests}
    (hL : E.LawEquations t) (k : Fin (s.J+1)) (f : Level s true k → ℝ) {U : Level s true k}
    (hU : U ∈ levelSupport D t true k) : levelMean E (some k) f k U = f U := by
  have := hM.2.2.2.2.2.2.1 k
  have h : ∀ᵐ z ∂E.givenV k U, f (z.v k) = f U := by
    filter_upwards [hL.2.2.2.1 k U hU] with z hz using by rw [hz.1]
  change ∫ z, f (z.v k) ∂E.givenV k U = f U
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

theorem pairMean_self {E : Reference D true} {t : Tests} (hL : E.LawEquations t) (u : Target s)
    (k : Fin (s.J+1)) (f : Level s true u.level → ℝ) (g : Level s true k → ℝ)
    {U : Level s true k} (hU : U ∈ levelSupport D t true k) :
    pairMean E u (some k) f g k U = levelMean E u f k U * g U := by
  have h : ∀ᵐ z ∂E.givenV k U, f (u.field z) * g (z.v k) = f (u.field z) * g U := by
    filter_upwards [hL.2.2.2.1 k U hU] with z hz using by rw [hz.1]
  change ∫ z, f (u.field z) * g (z.v k) ∂E.givenV k U = _
  rw [integral_congr_ae h, integral_mul_const]
  rfl

section

variable {E : Reference D true} (hM : E.Markov)

include hM

theorem abs_levelMean_le (t : Target s) {f : Level s true t.level → ℝ} (hf : ∀ q, |f q| ≤ 1)
    (m : Fin (s.J+1)) (U : Level s true m) : |levelMean E t f m U| ≤ 1 := by
  have := hM.2.2.2.2.2.2.1 m
  exact abs_integral_le_one fun z => hf _

theorem abs_pairMean_le (t t' : Target s) {f : Level s true t.level → ℝ}
    {g : Level s true t'.level → ℝ} (hf : ∀ q, |f q| ≤ 1) (hg : ∀ q, |g q| ≤ 1)
    (m : Fin (s.J+1)) (U : Level s true m) : |pairMean E t t' f g m U| ≤ 1 := by
  have := hM.2.2.2.2.2.2.1 m
  exact abs_integral_le_one fun z => abs_mul_le_one (hf _) (hg _)

/-- The recursion of the means of a function of the prefix through one change of level. -/
theorem integral_prefix_step {t : Tests} (hL : E.LawEquations t) (i : Fin s.J)
    {V : Level s true i.succ} (hV : V ∈ levelSupport D t true i.succ)
    (hK : IsProbabilityMeasure (α := Level s true i.castSucc) (E.reverse.steps i V))
    {Φ : Prefix s true i.castSucc → ℝ} (hΦ : Measurable Φ) (B : ℝ) (hB : ∀ p, |Φ p| ≤ B) :
    ∫ z, Φ (Run.prefix i.castSucc z) ∂E.givenV i.succ V =
      ∫ U : Level s true i.castSucc,
        (∫ z, Φ (Run.prefix i.castSucc z) ∂E.givenV i.castSucc U) ∂E.reverse.steps i V := by
  have h1 := hM.2.2.2.2.2.2.1 i.succ
  have h0 := hM.2.2.2.2.2.2.1 i.castSucc
  let K : Kernel (Level s true i.castSucc) (Prefix s true i.castSucc) :=
    (E.givenV i.castSucc).map (Run.prefix i.castSucc)
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (measurable_prefix _)
  let ν : Measure (Level s true i.castSucc) := E.reverse.steps i V
  have : IsProbabilityMeasure ν := hK
  have h : (E.givenV i.succ V).map (Run.prefix i.castSucc) = K ∘ₘ ν :=
    hL.2.2.2.2.2.1 i V hV
  have hint : Integrable Φ ((K ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [← integral_map (measurable_prefix _).aemeasurable hΦ.aestronglyMeasurable, h,
    Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint, Kernel.const_apply]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ∫ y, Φ y ∂(E.givenV i.castSucc).map (Run.prefix i.castSucc) U = _
  rw [Kernel.map_apply _ (measurable_prefix _),
    integral_map (measurable_prefix _).aemeasurable hΦ.aestronglyMeasurable]

theorem levelMean_step {t : Tests} (hL : E.LawEquations t) (i : Fin s.J)
    {V : Level s true i.succ} (hV : V ∈ levelSupport D t true i.succ)
    (hK : IsProbabilityMeasure (α := Level s true i.castSucc) (E.reverse.steps i V))
    (u : Target s) {f : Level s true u.level → ℝ} (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hu : u.level ≤ i.castSucc) :
    levelMean E u f i.succ V =
      ∫ U : Level s true i.castSucc, levelMean E u f i.castSucc U ∂E.reverse.steps i V := by
  have h := integral_prefix_step hM hL i hV hK (Φ := fun p => f (readField u hu p))
    (hf.comp (measurable_readField u hu)) 1 (fun p => hf1 _)
  unfold levelMean
  simpa only [readField_prefix] using h

theorem pairMean_step {t : Tests} (hL : E.LawEquations t) (i : Fin s.J)
    {V : Level s true i.succ} (hV : V ∈ levelSupport D t true i.succ)
    (hK : IsProbabilityMeasure (α := Level s true i.castSucc) (E.reverse.steps i V))
    (u u' : Target s) {f : Level s true u.level → ℝ} {g : Level s true u'.level → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ q, |f q| ≤ 1) (hg1 : ∀ q, |g q| ≤ 1)
    (hu : u.level ≤ i.castSucc) (hu' : u'.level ≤ i.castSucc) :
    pairMean E u u' f g i.succ V =
      ∫ U : Level s true i.castSucc,
        pairMean E u u' f g i.castSucc U ∂E.reverse.steps i V := by
  have h := integral_prefix_step hM hL i hV hK
    (Φ := fun p => f (readField u hu p) * g (readField u' hu' p))
    ((hf.comp (measurable_readField u hu)).mul (hg.comp (measurable_readField u' hu'))) 1
    (fun p => abs_mul_le_one (hf1 _) (hg1 _))
  unfold pairMean
  simpa only [readField_prefix] using h

/-- The microscopic field given the field of level zero has the initial reverse law. -/
theorem integral_initial {t : Tests} (hL : E.LawEquations t) {U : Level s true 0}
    (hU : U ∈ levelSupport D t true 0) {h : Level s true 0 → ℝ} (hh : Measurable h) :
    ∫ z, h z.q ∂E.givenV 0 U = ∫ q : Level s true 0, h q ∂E.reverse.initial U := by
  have := hM
  have hq : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have e : (E.givenV 0 U).map Run.q = E.reverse.initial U := hL.2.2.2.2.1 U hU
  rw [← e]
  exact (integral_map hq.aemeasurable hh.aestronglyMeasurable).symm

/-- Means over a reverse run started from a law of the field of a level. -/
theorem integral_bind_givenV (k : Fin (s.J+1)) (ν : Measure (Level s true k))
    [IsProbabilityMeasure ν] {Φ : Run s true → ℝ} (hΦ : Measurable Φ) (B : ℝ)
    (hB : ∀ z, |Φ z| ≤ B) :
    ∫ z, Φ z ∂(E.givenV k ∘ₘ ν) = ∫ U, (∫ z, Φ z ∂E.givenV k U) ∂ν := by
  have := hM.2.2.2.2.2.2.1 k
  have hint : Integrable Φ ((E.givenV k ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint, Kernel.const_apply]

end

end SigmaModel.CalPosteriorCovariance
