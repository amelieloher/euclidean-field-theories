module

public import SigmaModel.Statements.Reflection.Form
import SigmaModel.Proofs.Bg.Laws.Poly.CompactLaws
import SigmaModel.Proofs.Bg.Oper.Edge.Iteration
import SigmaModel.Proofs.Bg.Oper.ReflectionPlane.R2
import SigmaModel.Proofs.Reflection.Limits.Symmetry
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# PlaneCutPositivity and PlaneReflectionTransfer

The even-torus site and bond cuts pass to a dyadic plane limit (L6582–L6585, L6599).
Reflection and translation invariance give the identities for the form of L285–L291.
Cauchy–Schwarz and iteration yield the shift contraction (L6599–L6604).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

namespace ReflectionForm

private theorem torusLimitAlong {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} {R : ℕ → ℕ}
    (hlim : Tendsto (fun j => liftedSquareLaw hn β (R j)) atTop (𝓝 μ)) :
    Bg.ReflectionPositivity.IsTorusLimitAlong n β (fun j => R j + 3) μ.1 := by
  intro A f
  have h := (Bg.CompactLaws.proof (Site 0 0) n ℕ atTop
    (fun j => liftedSquareLaw hn β (R j)) μ).mp hlim A f
  refine h.congr fun j => ?_
  have hm : Measurable (unfold : Config (Site (R j + 3) (R j + 3)) n → _) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change (∫ q, f (A.restrict q) ∂Measure.map unfold (torusLaw β (R j + 3) (R j + 3) n)) = _
  exact integral_map hm.aemeasurable
    (f.continuous.comp (Finset.continuous_restrict A)).aestronglyMeasurable

end ReflectionForm

theorem PlaneCutPositivity.proof : PlaneCutPositivity.Stmt := by
  intro n hn β hβ μ hμ F hF
  obtain ⟨R, hR, hdyadic, hlim⟩ := hμ
  have hmono : StrictMono (fun j => R j + 3) := fun _ _ h =>
    Nat.add_lt_add_right (hR h) 3
  have heven (j : ℕ) : Even (R j + 3) := by
    obtain ⟨k, hk⟩ := hdyadic j
    have hk₀ : k ≠ 0 := by
      rintro rfl
      simp at hk
    exact hk.symm ▸ even_two.pow_of_ne_zero hk₀
  let : IsProbabilityMeasure μ.1 := μ.2
  exact Bg.ReflectionPlaneForm.proof n β hn hβ (fun j => R j + 3) hmono.tendsto_atTop
    heven μ.1 (ReflectionForm.torusLimitAlong hlim) F hF

namespace ReflectionForm

private def shiftBy {n : ℕ} (j : ℕ) (q : Config (Site 0 0) n) :
    Config (Site 0 0) n :=
  fun x => q (x.1 + j, x.2)

private theorem preserves_shiftBy {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) (j : ℕ) :
    MeasurePreserving (shiftBy (n := n) j) μ.1 μ.1 := by
  have heq : (fun (q : Config (Site 0 0) n) x => q (((j, 0) : Site 0 0) + sqMap
      (false, false, false) x)) = shiftBy j := by
    funext q x
    rcases x with ⟨x₁, x₂⟩
    simp [sqMap, shiftBy, Prod.mk_add_mk, add_comm]
  rw [← heq]
  exact DyadicPlaneSpatialSymmetry.proof n hn β μ hμ (j, 0) (false, false, false)

private theorem preserves_reflect {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) :
    MeasurePreserving (reflect (n := n)) μ.1 μ.1 := by
  change MeasurePreserving (fun q x => q (-x.1, x.2)) μ.1 μ.1
  simpa [sqMap] using
    DyadicPlaneSpatialSymmetry.proof n hn β μ hμ 0 (false, true, false)

private theorem integral_preserving {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    {T : Config (Site 0 0) n → Config (Site 0 0) n}
    (hT : MeasurePreserving T μ μ) {f : Config (Site 0 0) n → ℝ} (hf : Measurable f) :
    (∫ q, f (T q) ∂μ) = ∫ q, f q ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable, hT.map_eq]

private theorem reflForm_symm {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    (hreflect : MeasurePreserving reflect μ μ)
    {F G : Config (Site 0 0) n → ℝ} (hF : Measurable F) (hG : Measurable G) :
    reflForm μ F G = reflForm μ G F := by
  calc
    _ = ∫ q, G (reflect (reflect q)) * F (reflect q) ∂μ := by
      unfold reflForm
      congr 1
      funext q
      have hq : reflect (reflect q) = q := by
        funext x
        simp [reflect]
      rw [hq, mul_comm]
    _ = _ := integral_preserving hreflect ((hG.comp hreflect.measurable).mul hF)

private theorem reflForm_shiftBy {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    {j : ℕ} (hshift : MeasurePreserving (shiftBy j) μ μ)
    (hreflect : Measurable (reflect (n := n)))
    {F G : Config (Site 0 0) n → ℝ} (hF : Measurable F) (hG : Measurable G) :
    reflForm μ F (G ∘ shiftBy j) = reflForm μ (F ∘ shiftBy j) G := by
  calc
    _ = ∫ q, F (shiftBy j (reflect (shiftBy j q))) * G (shiftBy j q) ∂μ := by
      unfold reflForm
      congr 1
      funext q
      have hq : shiftBy j (reflect (shiftBy j q)) = reflect q := by
        funext x
        simp [shiftBy, reflect, add_comm]
      rw [hq]
      rfl
    _ = _ := integral_preserving hshift
      ((hF.comp (hshift.measurable.comp hreflect)).mul hG)

private theorem halfLocal_shiftBy {n : ℕ} {F : Config (Site 0 0) n → ℝ}
    (hF : IsHalfLocal F) (j : ℕ) : IsHalfLocal (F ∘ shiftBy j) := by
  classical
  obtain ⟨hm, ⟨C, hC⟩, A, hA, hdep⟩ := hF
  let toShift (x : Site 0 0) : Site 0 0 := (x.1 + j, x.2)
  have hmShift : Measurable (shiftBy (n := n) j) :=
    Measurable.of_eval fun x => measurable_pi_apply (toShift x)
  refine ⟨hm.comp hmShift, ⟨C, fun q => hC (shiftBy j q)⟩, A.image toShift, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    change 0 ≤ coordInt y.1 + (j : ℤ)
    exact add_nonneg (hA y hy) (Int.natCast_nonneg j)
  · intro q r hqr
    exact hdep fun x hx => hqr (toShift x)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem toShift hx))

private theorem halfLocal_affine {n : ℕ} {F G : Config (Site 0 0) n → ℝ}
    (hF : IsHalfLocal F) (hG : IsHalfLocal G) (s : ℝ) :
    IsHalfLocal (fun q => F q + s * G q) := by
  classical
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  obtain ⟨mG, ⟨D, hD⟩, B, hB, dB⟩ := hG
  refine ⟨mF.add (measurable_const.mul mG), ⟨C + |s| * D, fun q => ?_⟩,
    A ∪ B, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hC q)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD q) (abs_nonneg s)))
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hA x h
    · exact hB x h
  · intro q r h
    change F q + s * G q = F r + s * G r
    rw [dA (fun x hx => h x (Finset.mem_coe.2 (Finset.mem_union_left _ hx))),
      dB (fun x hx => h x (Finset.mem_coe.2 (Finset.mem_union_right _ hx)))]

private theorem integrable_pair {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    [IsProbabilityMeasure μ] {F G : Config (Site 0 0) n → ℝ}
    (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    Integrable (fun q => F (reflect q) * G q) μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  obtain ⟨D, hD⟩ := hG.2.1
  have hm : Measurable (reflect (n := n)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine Integrable.of_bound (C := C * D) ((hF.1.comp hm).mul hG.1).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (reflect q)))

private theorem reflForm_affine_diag {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] {F G : Config (Site 0 0) n → ℝ}
    (hF : IsHalfLocal F) (hG : IsHalfLocal G) (s : ℝ) :
    reflForm μ (fun q => F q + s * G q) (fun q => F q + s * G q) =
      reflForm μ G G * (s * s) + (reflForm μ F G + reflForm μ G F) * s +
        reflForm μ F F := by
  have iFF := integrable_pair μ hF hF
  have iFG := integrable_pair μ hF hG
  have iGF := integrable_pair μ hG hF
  have iGG := integrable_pair μ hG hG
  unfold reflForm
  calc
    _ = ∫ q, (s * s) * (G (reflect q) * G q) +
        s * (F (reflect q) * G q + G (reflect q) * F q) + F (reflect q) * F q ∂μ := by
      congr 1
      funext q
      ring
    _ = _ := by
      have i₁ := iGG.const_mul (s * s)
      have i₂ := (iFG.add iGF).const_mul s
      have hadd := integral_add (i₁.add i₂) iFF
      have hsum := integral_add i₁ i₂
      have hcross := integral_add iFG iGF
      simp only [Pi.add_apply] at hadd hsum hcross
      rw [hadd, hsum, integral_const_mul, integral_const_mul, hcross]
      ring

private theorem reflForm_cauchySchwarz {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] (hreflect : MeasurePreserving reflect μ μ)
    (hpos : ∀ F, IsHalfLocal F → 0 ≤ reflForm μ F F)
    {F G : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    reflForm μ F G ^ 2 ≤ reflForm μ F F * reflForm μ G G := by
  have hquad (s : ℝ) : 0 ≤ reflForm μ G G * (s * s) +
      (reflForm μ F G + reflForm μ G F) * s + reflForm μ F F := by
    rw [← reflForm_affine_diag hF hG s]
    exact hpos _ (halfLocal_affine hF hG s)
  have hdisc := discrim_le_zero hquad
  rw [discrim, reflForm_symm hreflect hG.1 hF.1] at hdisc
  nlinarith only [hdisc]

private theorem reflForm_le_L2 {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] (hreflect : MeasurePreserving reflect μ μ)
    {F G : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    |reflForm μ F G| ≤ (∫ q, F q ^ 2 ∂μ).sqrt * (∫ q, G q ^ 2 ∂μ).sqrt := by
  obtain ⟨C, hC⟩ := hF.2.1
  obtain ⟨D, hD⟩ := hG.2.1
  have hFr : MemLp (F ∘ reflect) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (hF.1.comp hreflect.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun q => hC (reflect q))
  have hGp : MemLp G (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hG.1.aestronglyMeasurable D (Eventually.of_forall hD)
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hFr hGp
  have hsq : (∫ q, F (reflect q) ^ 2 ∂μ) = ∫ q, F q ^ 2 ∂μ :=
    integral_preserving hreflect (hF.1.pow_const 2)
  calc
    _ ≤ ∫ q, ‖F (reflect q) * G q‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← hsq]
      simpa only [norm_mul, Function.comp_apply, Real.rpow_two, Real.norm_eq_abs,
        sq_abs, Real.sqrt_eq_rpow] using hh

private theorem reflForm_contraction {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    [IsProbabilityMeasure μ] (hreflect : MeasurePreserving reflect μ μ)
    (hshift : ∀ j, MeasurePreserving (shiftBy j) μ μ)
    (hpos : ∀ F, IsHalfLocal F → 0 ≤ reflForm μ F F)
    {F : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) :
    reflForm μ (F ∘ shiftOne) (F ∘ shiftOne) ≤ reflForm μ F F := by
  let x (j : ℕ) := reflForm μ (F ∘ shiftBy j) (F ∘ shiftBy j)
  have hlocal (j : ℕ) : IsHalfLocal (F ∘ shiftBy j) := halfLocal_shiftBy hF j
  have hzero : x 0 = reflForm μ F F := by
    have h0 (q : Config (Site 0 0) n) : shiftBy 0 q = q := by
      funext a
      rcases a with ⟨a₁, a₂⟩
      simp [shiftBy]
    simp [x, Function.comp_def, h0]
  have hdouble (j : ℕ) : reflForm μ F (F ∘ shiftBy (2 * j)) = x j := by
    have hcomp : (F ∘ shiftBy j) ∘ shiftBy j = F ∘ shiftBy (2 * j) := by
      funext q
      change F (shiftBy j (shiftBy j q)) = F (shiftBy (2 * j) q)
      congr 1
      funext a
      simp [shiftBy, two_mul, add_assoc]
    have hadd := reflForm_shiftBy (hshift j) hreflect.measurable hF.1 (hlocal j).1
    rwa [hcomp] at hadd
  have hCS (j : ℕ) : x j ^ 2 ≤ x 0 * x (2 * j) := by
    rw [hzero, ← hdouble j]
    exact reflForm_cauchySchwarz hreflect hpos hF (hlocal (2 * j))
  have hbound (j : ℕ) : x j ≤ ∫ q, F q ^ 2 ∂μ := by
    have h := reflForm_le_L2 hreflect (hlocal j) (hlocal j)
    have hsq : (∫ q, (F ∘ shiftBy j) q ^ 2 ∂μ) = ∫ q, F q ^ 2 ∂μ :=
      integral_preserving (hshift j) (hF.1.pow_const 2)
    rw [hsq, ← pow_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
    exact (le_abs_self (x j)).trans h
  have h := Bg.EdgeIteration.proof x (∫ q, F q ^ 2 ∂μ)
    (fun j => hpos _ (hlocal j)) hCS hbound
  rwa [hzero] at h

end ReflectionForm

theorem PlaneReflectionTransfer.proof : PlaneReflectionTransfer.Stmt := by
  intro n hn β hβ μ hμ F G hF hG
  let : IsProbabilityMeasure μ.1 := μ.2
  have hreflect := ReflectionForm.preserves_reflect hμ
  have hshift := ReflectionForm.preserves_shiftBy hμ
  have hpos (H : Config (Site 0 0) n → ℝ) (hH : IsHalfLocal H) :
      0 ≤ reflForm μ.1 H H := (PlaneCutPositivity.proof n hn β hβ μ hμ H hH).1
  exact ⟨ReflectionForm.reflForm_symm hreflect hF.1 hG.1,
    ReflectionForm.reflForm_shiftBy (hshift 1) hreflect.measurable hF.1 hG.1,
    ReflectionForm.reflForm_contraction hreflect hshift hpos hF,
    ReflectionForm.reflForm_le_L2 hreflect hF hG⟩

end SigmaModel
