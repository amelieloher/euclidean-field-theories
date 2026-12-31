module

public import SigmaModel.Statements.Model.Edge
import SigmaModel.Proofs.Bg.Oper.Edge.Iteration
import SigmaModel.Proofs.Bg.Oper.ReflectionPlane.R2
import SigmaModel.Proofs.Model.Plane.PlaneUnique
import SigmaModel.Proofs.Reflection.Limits.Convergence
import SigmaModel.Proofs.Reflection.Limits.Symmetry
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# PlaneTransfer

The site form and the bond form at L285–L291 and L6599–L6604 give the
positive shift on the completed centred sectors of L295–L298.
-/

public section

open Filter MeasureTheory
open UniformSpace
open scoped InnerProductSpace Topology

namespace SigmaModel
namespace PlaneTransfer

private abbrev Q (n : ℕ) := Config (Site 0 0) n

private theorem half_zero {n : ℕ} : IsHalfLocal (0 : Q n → ℝ) := by
  refine ⟨measurable_const, ⟨0, by simp⟩, ∅, by simp, ?_⟩
  intro _ _ _
  rfl

private theorem half_add {n : ℕ} {F G : Q n → ℝ}
    (hF : IsHalfLocal F) (hG : IsHalfLocal G) : IsHalfLocal (F + G) := by
  classical
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  obtain ⟨mG, ⟨D, hD⟩, B, hB, dB⟩ := hG
  refine ⟨mF.add mG, ⟨C + D, fun q => (abs_add_le _ _).trans (add_le_add (hC q) (hD q))⟩,
    A ∪ B, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hA x hx
    · exact hB x hx
  · intro p q h
    change F p + G p = F q + G q
    rw [dA (fun i hi => h i (Finset.mem_union_left B hi)),
      dB (fun i hi => h i (Finset.mem_union_right A hi))]

private theorem half_smul {n : ℕ} {F : Q n → ℝ} (hF : IsHalfLocal F) (c : ℝ) :
    IsHalfLocal (c • F) := by
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  refine ⟨measurable_const.mul mF, ⟨|c| * C, fun q => ?_⟩, A, hA, ?_⟩
  · change |c * F q| ≤ |c| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC q) (abs_nonneg _)
  · intro p q h
    change c * F p = c * F q
    rw [dA h]

private theorem measurable_shift {n : ℕ} : Measurable (shiftOne (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem half_shift {n : ℕ} {F : Q n → ℝ} (hF : IsHalfLocal F) :
    IsHalfLocal (F ∘ shiftOne) := by
  classical
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  let shiftSite (x : Site 0 0) : Site 0 0 := (x.1 + 1, x.2)
  refine ⟨mF.comp measurable_shift, ⟨C, fun q => hC _⟩, A.image shiftSite, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change (0 : ℤ) ≤ coordInt y.1 + 1
    have := hA y hy
    omega
  · intro p q h
    exact dA fun x hx => h (shiftSite x) (Finset.mem_image_of_mem _ hx)

private theorem integrable_half {n : ℕ} {μ : Measure (Q n)} [IsFiniteMeasure μ]
    {F : Q n → ℝ} (hF : IsHalfLocal F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  exact Integrable.of_bound hF.1.aestronglyMeasurable C
    (Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hC q)

private def realTests {n : ℕ} (μ : Measure (Q n)) [IsFiniteMeasure μ] (inv : Bool) :
    Submodule ℝ (Q n → ℝ) where
  carrier := {F | IsTransferTest μ (fun G => inv = true → IsOInvariant G) F}
  zero_mem' := ⟨half_zero, fun _ _ _ => rfl, integral_zero _ _⟩
  add_mem' := by
    rintro F G ⟨hF, hFi, hFc⟩ ⟨hG, hGi, hGc⟩
    refine ⟨half_add hF hG, fun hi g q => ?_, ?_⟩
    · change F (rotConfig g q) + G (rotConfig g q) = F q + G q
      rw [hFi hi g q, hGi hi g q]
    · change (∫ q, F q + G q ∂μ) = 0
      rw [integral_add (integrable_half hF) (integrable_half hG), hFc, hGc, add_zero]
  smul_mem' := by
    rintro c F ⟨hF, hFi, hFc⟩
    refine ⟨half_smul hF c, fun hi g q => ?_, ?_⟩
    · change c * F (rotConfig g q) = c * F q
      rw [hFi hi g q]
    · change (∫ q, c * F q ∂μ) = 0
      rw [integral_const_mul, hFc, mul_zero]

private def complexTests {n : ℕ} (μ : Measure (Q n)) [IsFiniteMeasure μ] (inv : Bool) :
    Submodule ℂ (Q n → ℂ) where
  carrier := {F | (fun q => (F q).re) ∈ realTests μ inv ∧
    (fun q => (F q).im) ∈ realTests μ inv}
  zero_mem' := by
    change (fun _ => (0 : ℂ).re) ∈ realTests μ inv ∧
      (fun _ => (0 : ℂ).im) ∈ realTests μ inv
    simp only [Complex.zero_re, Complex.zero_im]
    exact ⟨(realTests μ inv).zero_mem, (realTests μ inv).zero_mem⟩
  add_mem' := by
    rintro F G ⟨hFr, hFi⟩ ⟨hGr, hGi⟩
    change (fun q => (F q + G q).re) ∈ realTests μ inv ∧
      (fun q => (F q + G q).im) ∈ realTests μ inv
    simp only [Complex.add_re, Complex.add_im]
    exact ⟨(realTests μ inv).add_mem hFr hGr, (realTests μ inv).add_mem hFi hGi⟩
  smul_mem' := by
    rintro c F ⟨hr, hi⟩
    change (fun q => (c * F q).re) ∈ realTests μ inv ∧
      (fun q => (c * F q).im) ∈ realTests μ inv
    simp only [Complex.mul_re, Complex.mul_im]
    exact ⟨(realTests μ inv).sub_mem ((realTests μ inv).smul_mem c.re hr)
        ((realTests μ inv).smul_mem c.im hi),
      (realTests μ inv).add_mem ((realTests μ inv).smul_mem c.re hi)
        ((realTests μ inv).smul_mem c.im hr)⟩

private theorem real_shift_mem {n : ℕ} {μ : Measure (Q n)} [IsFiniteMeasure μ]
    {inv : Bool} (hp : MeasurePreserving (shiftOne (n := n)) μ μ)
    {F : Q n → ℝ} (hF : F ∈ realTests μ inv) : F ∘ shiftOne ∈ realTests μ inv := by
  obtain ⟨hl, hi, hc⟩ := hF
  refine ⟨half_shift hl, fun hinv g q => ?_, ?_⟩
  · change F (rotConfig g (shiftOne q)) = F (shiftOne q)
    exact hi hinv g (shiftOne q)
  · change (∫ q, F (shiftOne q) ∂μ) = 0
    rw [← integral_map hp.measurable.aemeasurable hl.1.aestronglyMeasurable, hp.map_eq]
    exact hc

private def shiftTests {n : ℕ} {μ : Measure (Q n)} [IsFiniteMeasure μ] (inv : Bool)
    (hp : MeasurePreserving (shiftOne (n := n)) μ μ) :
    complexTests μ inv →ₗ[ℂ] complexTests μ inv where
  toFun F := ⟨F.val ∘ shiftOne, real_shift_mem hp F.2.1, real_shift_mem hp F.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Forms

variable {n : ℕ} {μ : Measure (Config (Site 0 0) n)} [IsFiniteMeasure μ] {inv : Bool}

private theorem measurable_test (F : complexTests μ inv) : Measurable F.val := by
  have hr : IsTransferTest μ (fun G => inv = true → IsOInvariant G)
      (fun q => (F.val q).re) := F.2.1
  have hi : IsTransferTest μ (fun G => inv = true → IsOInvariant G)
      (fun q => (F.val q).im) := F.2.2
  have hm : Measurable (fun q => (↑(F.val q).re : ℂ) + ↑(F.val q).im * Complex.I) :=
    (Complex.measurable_ofReal.comp hr.1.1).add
      ((Complex.measurable_ofReal.comp hi.1.1).mul_const Complex.I)
  simpa only [Complex.re_add_im] using hm

private theorem bounded_test (F : complexTests μ inv) : ∃ C : ℝ, ∀ q, ‖F.val q‖ ≤ C := by
  have hr : IsTransferTest μ (fun G => inv = true → IsOInvariant G)
      (fun q => (F.val q).re) := F.2.1
  have hi : IsTransferTest μ (fun G => inv = true → IsOInvariant G)
      (fun q => (F.val q).im) := F.2.2
  obtain ⟨C, hC⟩ := hr.1.2.1
  obtain ⟨D, hD⟩ := hi.1.2.1
  exact ⟨C + D, fun q => (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hC q) (hD q))⟩

private theorem integrable_test_pair (F G : complexTests μ inv)
    {r : Q n → Q n} (hr : Measurable r) :
    Integrable (fun q => star (F.val (r q)) * G.val q) μ := by
  obtain ⟨C, hC⟩ := bounded_test F
  obtain ⟨D, hD⟩ := bounded_test G
  have hm : Measurable (fun q => star (F.val (r q))) :=
    continuous_star.measurable.comp ((measurable_test F).comp hr)
  refine Integrable.of_bound (hm.mul (measurable_test G)).aestronglyMeasurable (C * D)
    (Eventually.of_forall fun q => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC (r q)))

private theorem measurable_reflection : Measurable (reflect (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private noncomputable def form (F G : complexTests μ inv) : ℂ :=
  ∫ q, star (F.val (reflect q)) * G.val q ∂μ

private theorem form_hermitian (hr : MeasurePreserving (reflect (n := n)) μ μ)
    (F G : complexTests μ inv) : (starRingEnd ℂ) (form G F) = form F G := by
  rw [form, ← integral_conj, form]
  have hmap := integral_map (μ := μ) hr.measurable.aemeasurable
    (f := fun q => star (F.val (reflect q)) * G.val q)
    (hr.map_eq.symm ▸ (integrable_test_pair F G hr.measurable).aestronglyMeasurable)
  rw [hr.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with q
  have hr2 : reflect (reflect q) = q := by
    funext x
    simp [reflect]
  change star (star (G.val (reflect q)) * F.val q) =
    star (F.val (reflect (reflect q))) * G.val (reflect q)
  simp [hr2, star_mul]

private theorem integrable_real_pair {F G : Q n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    Integrable (fun q => F (reflect q) * G q) μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  obtain ⟨D, hD⟩ := hG.2.1
  refine Integrable.of_bound ((hF.1.comp measurable_reflection).mul hG.1).aestronglyMeasurable
    (C * D) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (reflect q)))

private theorem form_re (F G : complexTests μ inv) :
    (form F G).re = reflForm μ (fun q => (F.val q).re) (fun q => (G.val q).re) +
      reflForm μ (fun q => (F.val q).im) (fun q => (G.val q).im) := by
  have hf := integrable_test_pair F G measurable_reflection
  have hr := integrable_real_pair (μ := μ) F.2.1.1 G.2.1.1
  have hi := integrable_real_pair (μ := μ) F.2.2.1 G.2.2.1
  change RCLike.re (∫ q, star (F.val (reflect q)) * G.val q ∂μ) = _
  rw [← integral_re hf, reflForm, reflForm, ← integral_add hr hi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change (((starRingEnd ℂ) (F.val (reflect q))) * G.val q).re = _
  simp [Complex.mul_re, sub_neg_eq_add, neg_mul]

@[instance_reducible]
private noncomputable def formCore (hr : MeasurePreserving (reflect (n := n)) μ μ)
    (hcut : ∀ F : Q n → ℝ, IsHalfLocal F → 0 ≤ reflForm μ F F) :
    PreInnerProductSpace.Core ℂ (complexTests μ inv) where
  inner := form
  conj_inner_symm := form_hermitian hr
  re_inner_nonneg F := by
    change 0 ≤ (form F F).re
    rw [form_re]
    exact add_nonneg (hcut _ F.2.1.1) (hcut _ F.2.2.1)
  add_left F G K := by
    change (∫ q, star (F.val (reflect q) + G.val (reflect q)) * K.val q ∂μ) =
      form F K + form G K
    simp only [star_add, add_mul, form]
    exact integral_add (integrable_test_pair F K hr.measurable)
      (integrable_test_pair G K hr.measurable)
  smul_left F G c := by
    change (∫ q, star (c * F.val (reflect q)) * G.val q ∂μ) = star c * form F G
    simp only [star_mul', mul_assoc, form, integral_const_mul]

private theorem form_shift_symmetric
    (hp : MeasurePreserving (shiftOne (n := n)) μ μ) (F G : complexTests μ inv) :
    form (shiftTests inv hp F) G = form F (shiftTests inv hp G) := by
  have hi := integrable_test_pair (shiftTests inv hp F) G measurable_reflection
  have hmap := integral_map (μ := μ) hp.measurable.aemeasurable
    (f := fun q => star (F.val (shiftOne (reflect q))) * G.val q)
    (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  change (∫ q, star (F.val (shiftOne (reflect q))) * G.val q ∂μ) = _
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hq : shiftOne (reflect (shiftOne q)) = reflect q := by
    funext x
    simp [shiftOne, reflect]
  change star (F.val (shiftOne (reflect (shiftOne q)))) * G.val (shiftOne q) = _
  rw [hq]
  rfl

end Forms

private theorem shift_contraction_of_bounded {D : Type*} [SeminormedAddCommGroup D]
    [InnerProductSpace ℂ D] (A : D →ₗ[ℂ] D) (hA : A.IsSymmetric) (F : D)
    (M : ℝ) (hb : ∀ j : ℕ, ‖(A ^ j) F‖ ^ 2 ≤ M) : ‖A F‖ ≤ ‖F‖ := by
  have hcs (j : ℕ) : (‖(A ^ j) F‖ ^ 2) ^ 2 ≤ ‖(A ^ (0 : ℕ)) F‖ ^ 2 *
      ‖(A ^ (2 * j)) F‖ ^ 2 := by
    rw [pow_zero, Module.End.one_apply, two_mul, pow_add, Module.End.mul_apply]
    have h := norm_inner_le_norm (𝕜 := ℂ) F ((A ^ j) ((A ^ j) F))
    rw [← hA.pow j F ((A ^ j) F), inner_self_eq_norm_sq_to_K] at h
    change ‖((‖(A ^ j) F‖ : ℝ) : ℂ) ^ 2‖ ≤ _ at h
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) h 2
  have h := Bg.EdgeIteration.proof (fun j => ‖(A ^ j) F‖ ^ 2) M
    (fun _ => sq_nonneg _) hcs hb
  rw [pow_one, pow_zero, Module.End.one_apply, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
  exact h

section BoundedShift

variable {n : ℕ} {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ] {inv : Bool}

private theorem shift_pow_bound (hp : MeasurePreserving (shiftOne (n := n)) μ μ)
    (F : complexTests μ inv) {C : ℝ} (hC : ∀ q, ‖F.val q‖ ≤ C) (j : ℕ) :
    ∀ q, ‖(((shiftTests inv hp) ^ j) F).val q‖ ≤ C := by
  induction j with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hC
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact fun q => ih (shiftOne q)

private theorem form_pow_bound (hp : MeasurePreserving (shiftOne (n := n)) μ μ)
    (F : complexTests μ inv) {C : ℝ} (hC : ∀ q, ‖F.val q‖ ≤ C) (j : ℕ) :
    (form (((shiftTests inv hp) ^ j) F) (((shiftTests inv hp) ^ j) F)).re ≤ C * C := by
  let G := ((shiftTests inv hp) ^ j) F
  have hG := shift_pow_bound hp F hC j
  refine (Complex.re_le_norm (form G G)).trans ?_
  unfold form
  have hbound : ∀ᵐ q ∂μ, ‖star (G.val (reflect q)) * G.val q‖ ≤ C * C :=
    Eventually.of_forall fun q => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (hG (reflect q)) (hG q) (norm_nonneg _)
        ((norm_nonneg _).trans (hG q))
  simpa using norm_integral_le_of_norm_le_const hbound

private theorem form_shift_positive (hp : MeasurePreserving (shiftOne (n := n)) μ μ)
    (hcut : ∀ F : Q n → ℝ, IsHalfLocal F → 0 ≤ reflForm μ F (F ∘ shiftOne))
    (F : complexTests μ inv) : 0 ≤ (form F (shiftTests inv hp F)).re := by
  rw [form_re]
  exact add_nonneg (hcut _ F.2.1.1) (hcut _ F.2.2.1)

end BoundedShift

private theorem positive_completion {D : Type*} [SeminormedAddCommGroup D]
    [InnerProductSpace ℂ D] (A : D →L[ℂ] D) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ (inner ℂ (A x) x).re) : A.completion.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  constructor
  · intro x y
    refine Completion.induction_on₂ x y (p := fun x y : Completion D =>
      inner ℂ (A.completion x) y = inner ℂ x (A.completion y)) ?_ ?_
    · exact isClosed_eq ((A.completion.continuous.comp continuous_fst).inner continuous_snd)
        (continuous_fst.inner (A.completion.continuous.comp continuous_snd))
    · intro x y
      simpa only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe,
        ContinuousLinearMap.coe_coe] using hA x y
  · intro x
    rw [A.completion.reApplyInnerSelf_apply]
    refine Completion.induction_on x (p := fun x : Completion D =>
      0 ≤ (inner ℂ (A.completion x) x).re) ?_ ?_
    · exact isClosed_le continuous_const
        (Complex.continuous_re.comp (A.completion.continuous.inner continuous_id))
    · intro x
      simpa only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe] using hpos x

private theorem contraction_completion {D : Type*} [SeminormedAddCommGroup D]
    [NormedSpace ℂ D] (A : D →L[ℂ] D) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ‖A.completion‖ ≤ 1 := by
  refine A.completion.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  refine Completion.induction_on x (p := fun x : Completion D =>
    ‖A.completion x‖ ≤ ‖x‖) (isClosed_le A.completion.continuous.norm continuous_norm) ?_
  intro x
  simpa only [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe] using hA x

section RealEmbedding

variable {n : ℕ} {μ : Measure (Config (Site 0 0) n)} [IsFiniteMeasure μ] {inv : Bool}

private def asComplex (F : Q n → ℝ) (hF : F ∈ realTests μ inv) : complexTests μ inv :=
  ⟨fun q => (F q : ℂ), by
    change (fun q => (F q : ℂ).re) ∈ realTests μ inv ∧
      (fun q => (F q : ℂ).im) ∈ realTests μ inv
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hF, (realTests μ inv).zero_mem⟩⟩

private theorem complex_split (F : complexTests μ inv) :
    F = asComplex (fun q => (F.val q).re) F.2.1 +
      Complex.I • asComplex (fun q => (F.val q).im) F.2.2 := by
  apply Subtype.ext
  funext q
  change F.val q = ↑(F.val q).re + Complex.I * ↑(F.val q).im
  rw [mul_comm, Complex.re_add_im]

private theorem form_from_real (F G : complexTests μ inv) (f g : Q n → ℝ)
    (hF : ∀ q, F.val q = ↑(f q)) (hG : ∀ q, G.val q = ↑(g q)) :
    form F G = (reflForm μ f g : ℂ) := by
  unfold form reflForm
  simp only [hF, hG, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal]

end RealEmbedding

private theorem sector_completion {n : ℕ} (μ : Measure (Q n)) [IsProbabilityMeasure μ]
    (inv : Bool) (hr : MeasurePreserving (reflect (n := n)) μ μ)
    (hp : MeasurePreserving (shiftOne (n := n)) μ μ)
    (hcut : ∀ F : Q n → ℝ, IsHalfLocal F →
      0 ≤ reflForm μ F F ∧ 0 ≤ reflForm μ F (F ∘ shiftOne)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (J : (Q n → ℝ) → H) (T : H →L[ℂ] H),
      IsPlaneTransfer μ (fun G => inv = true → IsOInvariant G) J T := by
  classical
  let D := ↥(complexTests μ inv)
  let core : PreInnerProductSpace.Core ℂ D := formCore hr fun F hF => (hcut F hF).1
  let gD : SeminormedAddCommGroup D := @InnerProductSpace.Core.toSeminormedAddCommGroup
    ℂ D _ _ _ core
  let : InnerProductSpace ℂ D := InnerProductSpace.ofCore core
  let : UniformSpace D := gD.toPseudoMetricSpace.toUniformSpace
  let shift : D →ₗ[ℂ] D := shiftTests inv hp
  have hs : shift.IsSymmetric := form_shift_symmetric hp
  have hn (F : D) : ‖shift F‖ ≤ ‖F‖ := by
    obtain ⟨C, hC⟩ := bounded_test F
    refine shift_contraction_of_bounded shift hs F (C * C) fun j => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact form_pow_bound hp F hC j
  let A := shift.mkContinuous 1 (fun F => by simpa only [one_mul] using hn F)
  let J (F : Q n → ℝ) : D :=
    if hF : F ∈ realTests μ inv then asComplex F hF else 0
  have hJ (F : Q n → ℝ) (hF : F ∈ realTests μ inv) : J F = asComplex F hF :=
    dite_eq_left hF
  refine ⟨Completion D, inferInstance, inferInstance, inferInstance, fun F => ↑(J F),
    A.completion, ?_⟩
  constructor
  · intro F G hF hG
    change inner ℂ (↑(J F) : Completion D) (↑(J G) : Completion D) = _
    rw [Completion.inner_coe, hJ F hF, hJ G hG]
    exact form_from_real _ _ F G (fun _ => rfl) (fun _ => rfl)
  · intro F G hF hG
    change inner ℂ (↑(J F) : Completion D) (A.completion (J G : Completion D)) = _
    rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, hJ F hF, hJ G hG]
    exact form_from_real _ _ F (G ∘ shiftOne) (fun _ => rfl) (fun _ => rfl)
  · refine (Completion.denseRange_coe : DenseRange ((↑) : D → Completion D)).mono ?_
    rintro _ ⟨F, rfl⟩
    let f : Q n → ℝ := fun q => (F.val q).re
    let g : Q n → ℝ := fun q => (F.val q).im
    refine ⟨f, g, F.2.1, F.2.2, ?_⟩
    change (↑F : Completion D) = ↑(J f) + Complex.I • (↑(J g) : Completion D)
    rw [← Completion.coe_smul, ← Completion.coe_add, hJ f F.2.1, hJ g F.2.2]
    exact congrArg (fun z : D => (z : Completion D)) (complex_split F)
  · refine positive_completion A hs (fun F => ?_)
    change 0 ≤ RCLike.re (inner ℂ (shift F) F)
    rw [inner_re_symm]
    exact form_shift_positive hp (fun G hG => (hcut G hG).2) F
  · exact contraction_completion A hn

end PlaneTransfer

theorem PlaneTransfer.proof : PlaneTransfer.Stmt := by
  intro n hn β hβ μ hμ inv
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure μ := PlaneProbability.proof n hn0 β μ hμ
  let ν : ProbabilityMeasure (Config (Site 0 0) n) := ⟨μ, inferInstance⟩
  have hν := PlaneLimitAlongDyadic.proof n hn0 β ν hμ
  have hsym := DyadicPlaneSpatialSymmetry.proof n hn0 β ν hν
  have hreflect : MeasurePreserving (reflect (n := n)) μ μ := by
    change MeasurePreserving (fun q x => q (-x.1, x.2)) ν.1 ν.1
    simpa [sqMap] using hsym 0 (false, true, false)
  have hshift : MeasurePreserving (shiftOne (n := n)) μ μ := by
    change MeasurePreserving (fun q x => q (x.1 + 1, x.2)) ν.1 ν.1
    have hfun : (fun (q : Config (Site 0 0) n) x =>
        q ((1, 0) + sqMap (false, false, false) x)) = fun q x => q (x.1 + 1, x.2) := by
      funext q x
      obtain ⟨a, b⟩ := x
      simp [sqMap, Prod.mk_add_mk, add_comm]
    exact hfun ▸ hsym (1, 0) (false, false, false)
  let index (j : ℕ) := j + j + 1
  have hinc : StrictMono index := by
    intro j k hj
    dsimp [index]
    omega
  have hlim : Bg.ReflectionPositivity.IsTorusLimitAlong n β (fun j => index j + 3) μ :=
    fun A f => (hμ A f).comp hinc.tendsto_atTop
  have hside : StrictMono (fun j => index j + 3) :=
    fun _ _ hij => Nat.add_lt_add_right (hinc hij) 3
  have heven (j : ℕ) : Even (index j + 3) := ⟨j + 2, by dsimp [index]; omega⟩
  exact sector_completion μ inv hreflect hshift
    (Bg.ReflectionPlaneForm.proof n β hn0 hβ.le _ hside.tendsto_atTop heven μ hlim)

end SigmaModel
