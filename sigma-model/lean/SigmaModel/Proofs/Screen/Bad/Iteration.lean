module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Successive weighted replacements
The finite induction used at L6163–L6167.
-/

public section

open MeasureTheory

namespace SigmaModel.ScreenBad

/-- Nonnegative measurable tests with a uniform finite bound. -/
@[expose] def BoundedTest {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ q, 0 ≤ f q ∧ f q ≤ M

namespace BoundedTest

variable {Ω : Type*} [MeasurableSpace Ω]

theorem one : BoundedTest (fun _ : Ω => 1) :=
  ⟨measurable_const, 1, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem mul {f g : Ω → ℝ} (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun q => f q * g q) := by
  obtain ⟨hf, M, hM⟩ := hf
  obtain ⟨hg, N, hN⟩ := hg
  exact ⟨hf.mul hg, M * N, fun q => ⟨mul_nonneg (hM q).1 (hN q).1,
    mul_le_mul (hM q).2 (hN q).2 (hN q).1 ((hM q).1.trans (hM q).2)⟩⟩

theorem prod {ι : Type*} (I : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ v ∈ I, BoundedTest (g v)) : BoundedTest (fun q => ∏ v ∈ I, g v q) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (one : BoundedTest (fun _ : Ω => 1))
  | insert v I hv ih =>
    simp only [Finset.prod_insert hv]
    exact (hg v (Finset.mem_insert_self _ _)).mul
      (ih fun z hz => hg z (Finset.mem_insert_of_mem hz))

end BoundedTest

/-- Data for replacing each factor at a separated vertex by a bounded test.
The relation at a vertex expresses agreement on its exterior. -/
structure ReplacementData {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (δ : ℝ) (E : V → Ω → ℝ)
    (P : V → (Ω → ℝ) → Prop) (agree : V → Ω → Ω → Prop) : Prop where
  nonneg : 0 ≤ δ
  eventBound : ∀ v, BoundedTest (E v)
  testBound : ∀ v f, P v f → BoundedTest f
  eventLocal : ∀ v z, v ≠ z → ∀ q q', agree v q q' → E z q = E z q'
  testLocal : ∀ v z, v ≠ z → ∀ f, P z f →
    ∀ q q', agree v q q' → f q = f q'
  replace : ∀ v F, BoundedTest F →
    (∀ q q', agree v q q' → F q = F q') →
    ∃ f, P v f ∧ (∫ q, F q * E v q ∂μ) ≤ δ * ∫ q, F q * f q ∂μ

theorem successive_replacements {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (δ : ℝ) (E : V → Ω → ℝ) (P : V → (Ω → ℝ) → Prop)
    (agree : V → Ω → Ω → Prop) (H : ReplacementData μ δ E P agree)
    (I : Finset V) (F : Ω → ℝ) (hF : BoundedTest F)
    (hlocal : ∀ v ∈ I, ∀ q q', agree v q q' → F q = F q') :
    ∃ g : V → Ω → ℝ, (∀ v ∈ I, P v (g v)) ∧
      (∫ q, F q * ∏ v ∈ I, E v q ∂μ) ≤ δ ^ I.card * ∫ q, F q * ∏ v ∈ I, g v q ∂μ := by
  classical
  induction I using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨fun _ _ => 1, by simp, by simp⟩
  | insert v I hv ih =>
    let W (q : Ω) := F q * ∏ z ∈ I, E z q
    have hW : BoundedTest W := hF.mul (BoundedTest.prod I E fun z _ => H.eventBound z)
    have hWloc : ∀ q q', agree v q q' → W q = W q' := by
      intro q q' h
      unfold W
      rw [hlocal v (Finset.mem_insert_self _ _) q q' h]
      congr 1
      exact Finset.prod_congr rfl fun z hz => H.eventLocal v z
        (fun he => hv (he ▸ hz)) q q' h
    obtain ⟨f, hf, hrep⟩ := H.replace v W hW hWloc
    let F' (q : Ω) := F q * f q
    have hF' : BoundedTest F' := hF.mul (H.testBound v f hf)
    have hF'loc : ∀ z ∈ I, ∀ q q', agree z q q' → F' q = F' q' := by
      intro z hz q q' h
      unfold F'
      rw [hlocal z (Finset.mem_insert_of_mem hz) q q' h,
        H.testLocal z v (fun he => hv (he ▸ hz)) f hf q q' h]
    obtain ⟨g, hg, hi⟩ := ih F' hF' hF'loc
    let g' := Function.update g v f
    refine ⟨g', ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [g'] using hf
      · have hne : z ≠ v := fun he => hv (he ▸ hz)
        simpa [g', hne] using hg z hz
    · have hleft : (∫ q, F q * ∏ z ∈ insert v I, E z q ∂μ) =
          ∫ q, W q * E v q ∂μ := by
        simp only [Finset.prod_insert hv, W]
        congr 1
        funext q
        ring
      have hmid : (∫ q, W q * f q ∂μ) = ∫ q, F' q * ∏ z ∈ I, E z q ∂μ := by
        congr 1
        funext q
        dsimp [W, F']
        ring
      have hright (q : Ω) : F q * ∏ z ∈ insert v I, g' z q =
          F' q * ∏ z ∈ I, g z q := by
        rw [Finset.prod_insert hv]
        have hp : (∏ z ∈ I, g' z q) = ∏ z ∈ I, g z q :=
          Finset.prod_congr rfl fun z hz => by simp [g', show z ≠ v from fun he => hv (he ▸ hz)]
        simp [g', hp, F', mul_assoc]
      rw [hleft, Finset.card_insert_of_notMem hv, pow_succ']
      apply hrep.trans
      rw [hmid]
      rw [show (∫ q, F q * ∏ z ∈ insert v I, g' z q ∂μ) =
          ∫ q, F' q * ∏ z ∈ I, g z q ∂μ from integral_congr_ae (.of_forall hright),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left hi H.nonneg

end SigmaModel.ScreenBad
