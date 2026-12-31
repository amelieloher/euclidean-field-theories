module

public import SigmaModel.Proofs.Cost.TraceLow.PathFields
public import SigmaModel.Proofs.Cost.TraceLow.Fields
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Conditional Jensen for the path field in a box, L5123–L5129. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

variable {n R J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

/-- The forward mean of all components of a one-form. -/
@[expose] noncomputable def hatArray (F : X.LocHistory J n → Idx (X.Grp 0) n 1 → ℝ)
    (q : Config (X.Grp 0) n) : Idx (X.Grp 0) n 1 → ℝ :=
  fun I => X.liftHat g b (fun ω => F ω I) q

/-- Each component of a one-form with continuous history dependence has a bounded
measurable forward average. -/
theorem hatArray_component (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (F : X.LocHistory J n → Idx (X.Grp 0) n 1 → ℝ) (hF : Continuous F)
    (I : Idx (X.Grp 0) n 1) :
    Measurable (fun q => hatArray X g b F q I) ∧
      ∃ C, ∀ q, ‖hatArray X g b F q I‖ ≤ C :=
  forward_measurable_bounded X g b A hn β hr _ ((continuous_apply I).comp hF)

theorem hatArray_measurable (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (F : X.LocHistory J n → Idx (X.Grp 0) n 1 → ℝ) (hF : Continuous F) :
    Measurable (hatArray X g b F) :=
  Measurable.of_eval fun I => (hatArray_component X g b A hn β hr F hF I).1

theorem arr_one_norm_sq {ι : Type*} [Fintype ι] (W : Idx ι n 1 → ℝ) :
    ‖arr W‖ ^ 2 = ∑ I, W I ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ I, ‖((Real.sqrt (Nat.factorial 1 : ℝ))⁻¹ : ℝ) * W I‖ ^ 2) = _
  simp [Real.norm_eq_abs, sq_abs]

/-- The forward average preserves the sum of two continuous component fields. -/
theorem hatArray_add (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (F G : X.LocHistory J n → Idx (X.Grp 0) n 1 → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    hatArray X g b (fun ω => F ω + G ω) = hatArray X g b F + hatArray X g b G := by
  funext q I
  exact integral_add
    (future_integrable X g b A hn hr _ ((continuous_apply I).comp hF) q)
    (future_integrable X g b A hn hr _ ((continuous_apply I).comp hG) q)

/-- A continuous field depending only on the bottom configuration has itself as its mean. -/
theorem hatArray_bottom (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (F : Config (X.Grp 0) n → Idx (X.Grp 0) n 1 → ℝ) :
    hatArray (J := J) X g b (fun ω => F (ω 0)) = F := by
  funext q I
  have : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
    Tools.liftFutureLaw_probability X g b A hn hr q
  change (∫ _V, F q I ∂X.liftFutureLaw (J := J) g b q) = _
  simp

variable {t w : ℕ} {s u : ℕ → ℕ} [∀ k, NeZero (s k)] [∀ k, NeZero (u k)]

/-- All conditional fibres of a bounded measurable array have square-integrable classes. -/
theorem box_memLp (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (F : Config (Site t w) n → Idx (Site t w) n 1 → ℝ)
    (hF : ∀ I, Measurable (fun q => F q I) ∧ ∃ C, ∀ q, ‖F q I‖ ≤ C)
    (η : Config (Site t w) n) :
    MemLp (fun q => arr (boxArr Q F η q)) 2 (condLaw β Q η) := by
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw hn β Q η
  apply MemLp.of_eval_piLp
  intro I
  let I' : Idx (Site t w) n 1 := fun k => ((I k).1, (I k).2)
  obtain ⟨hm, C, hC⟩ := hF I'
  have he : (fun q : Config Q n => arr (boxArr Q F η q) I) = fun q => F (glue Q q η) I' := by
    funext q
    change ((Real.sqrt (Nat.factorial 1 : ℝ))⁻¹ : ℝ) * F (glue Q q η) I' = _
    simp
  rw [he]
  exact MemLp.of_bound (hm.comp (continuous_glue Q η).measurable).aestronglyMeasurable
    C (.of_forall fun q => hC _)

/-- The loss from the slow component is bounded by the norm of the forward-averaged form. -/
theorem boxPair_fst_le {t w : ℕ} (β r : ℝ) (Q : Finset (Site t w))
    (U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ) (η : Config (Site t w) n) :
    ‖(boxPair β r Q U η).fst‖ ≤ ‖boxCls β Q U η‖ := by
  let G := extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1
  refine (WithLp.norm_fst_le _ _).trans ?_
  simpa only [boxPair, minPair, G, WithLp.norm_toLp_fst] using
    G.norm_starProjection_apply_le (WithLp.toLp 2 (boxCls β Q U η,
      (0 : FormSp ℝ (condLaw β Q η) 2)))

/-- Conditional Jensen bounds the form-class norm by the doubly averaged squared
component length of the original history field. -/
theorem hat_class_energy (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (Q : Finset (Site (s 0) (u 0)))
    (F : (rectChain s u).LocHistory J n → Idx (Site (s 0) (u 0)) n 1 → ℝ)
    (hF : Continuous F) (η : Config (Site (s 0) (u 0)) n) :
    let W := hatArray (rectChain s u) g b F
    let E := fun ω => ∑ I : Idx Q n 1, (F ω (fun k => ((I k).1, (I k).2))) ^ 2
    ‖boxCls β Q W η‖ ^ 2 ≤
      ∫ q, (rectChain s u).liftHat g b E (glue Q q η) ∂condLaw β Q η := by
  dsimp only
  let X := rectChain s u
  let W := hatArray X g b F
  let f (I : Idx Q n 1) (ω : X.LocHistory J n) := F ω (fun k => ((I k).1, (I k).2))
  let E (ω : X.LocHistory J n) := ∑ I, f I ω ^ 2
  have hf (I : Idx Q n 1) : Continuous (f I) := (continuous_apply _).comp hF
  have hE : Continuous E := continuous_finsetSum _ fun i _ => (hf i).pow 2
  have hW := hatArray_component X g b A hn β hr F hF
  have hmem := box_memLp (by omega : 0 < n) β Q W hW η
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw (by omega) β Q η
  have hM := forward_measurable_bounded X g b A hn β hr E hE
  have hInt : Integrable (fun q => X.liftHat g b E (glue Q q η)) (condLaw β Q η) := by
    obtain ⟨C, hC⟩ := hM.2
    exact Integrable.of_bound (hM.1.comp (continuous_glue Q η).measurable).aestronglyMeasurable
      C (.of_forall fun q => hC _)
  refine (cls_norm_sq_le hmem).trans (integral_mono ?_ hInt fun q => ?_)
  · exact hmem.integrable_norm_pow (by norm_num)
  · rw [arr_one_norm_sq]
    calc
      _ ≤ ∑ I, X.liftHat g b (fun ω => f I ω ^ 2) (glue Q q η) :=
        Finset.sum_le_sum fun I _ => forward_square_le X g b A hn hr (f I) (hf I) _
      _ = _ := by
        change (∑ I, ∫ V, f I (Fin.cases (glue Q q η) V) ^ 2
          ∂X.liftFutureLaw g b (glue Q q η)) = _
        have hi (I : Idx Q n 1) : Integrable
            (fun V => f I (Fin.cases (glue Q q η) V) ^ 2)
            (X.liftFutureLaw g b (glue Q q η)) :=
          future_integrable X g b A hn hr (fun ω => f I ω ^ 2) ((hf I).pow 2) (glue Q q η)
        exact (integral_finsetSum Finset.univ fun I _ => hi I).symm

end SigmaModel.CostTraceLow
