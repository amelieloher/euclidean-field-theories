module

public import KPZ.Proofs.Sec06.Expansion.CenteredWeighted
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounded measurable centred tests are closed under finite sums and
under weights with controlled coordinate support. -/

open MeasureTheory Set

namespace KPZ.Expansion

/-- Bounded measurable tests with the stated order of centring. -/
@[expose] public def BoundedCentered {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : I → Measure E) (q : ℕ) (f : (I → E) → ℝ) : Prop :=
  Measurable f ∧ (∃ U : ℝ, ∀ X, |f X| ≤ U) ∧ CenteredOrder μ q f

section
variable {I E : Type*} [Fintype I] [MeasurableSpace E]
  {μ : I → Measure E} {q r : ℕ} {f g : (I → E) → ℝ}

public theorem BoundedCentered.mono (h : BoundedCentered μ q f) (hr : r ≤ q) :
    BoundedCentered μ r f :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

public theorem BoundedCentered.zero : BoundedCentered μ q (0 : (I → E) → ℝ) :=
  ⟨measurable_zero,⟨0,fun _ => by simp⟩,CenteredOrder.zero μ q⟩

public theorem BoundedCentered.const_mul (h : BoundedCentered μ q f) (c : ℝ) :
    BoundedCentered μ q (fun X => c*f X) := by
  obtain ⟨U,hU⟩ := h.2.1
  refine ⟨h.1.const_mul _,⟨|c| * U,fun X => ?_⟩,h.2.2.const_mul c⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hU X) (abs_nonneg _)

public theorem BoundedCentered.add (hf : BoundedCentered μ q f) (hg : BoundedCentered μ q g) :
    BoundedCentered μ q (fun X => f X+g X) := by
  obtain ⟨F,hF⟩ := hf.2.1
  obtain ⟨G,hG⟩ := hg.2.1
  exact ⟨hf.1.add hg.1,⟨F+G,fun X => (abs_add_le ..).trans (add_le_add (hF _) (hG _))⟩,
    hf.2.2.add hg.2.2 hf.1 hg.1 hf.2.1 hg.2.1⟩

public theorem BoundedCentered.sum {A : Type*} (L : Finset A) {g : A → (I → E) → ℝ}
    (h : ∀ a ∈ L, BoundedCentered μ q (g a)) :
    BoundedCentered μ q (fun X => ∑ a ∈ L, g a X) := by
  classical
  have he (a : A) : ∃ U : ℝ, a ∈ L → ∀ X, |g a X| ≤ U := by
    by_cases ha : a ∈ L
    · obtain ⟨U,hU⟩ := (h a ha).2.1
      exact ⟨U,fun _ => hU⟩
    · exact ⟨0,fun ha' => (ha ha').elim⟩
  choose U hU using he
  refine ⟨Finset.measurable_sum _ fun a ha => (h a ha).1,⟨∑ a ∈ L, U a,fun X => ?_⟩,
    CenteredOrder.sum L (fun a ha => (h a ha).2.2) (fun a ha => (h a ha).1)
      (fun a ha => (h a ha).2.1)⟩
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a ha => hU a ha X)

end

public theorem BoundedCentered.weighted_comp {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] {μ : J → Measure E} {q : ℕ} (e : I ↪ J) (L : Finset J)
    [DecidablePred (· ∈ Set.range e)] {f : (I → E) → ℝ} {g : (J → E) → ℝ}
    (hf : BoundedCentered (fun i => μ (e i)) q f) (hgm : Measurable g)
    {G : ℝ} (hG : ∀ X, |g X| ≤ G)
    (hdep : ∀ X Y : J → E, (∀ i ∈ L, X i = Y i) → g X = g Y) :
    BoundedCentered μ (q - (L.filter (· ∈ Set.range e)).card) (fun X => g X * f (X ∘ e)) := by
  obtain ⟨F,hF⟩ := hf.2.1
  refine ⟨hgm.mul (hf.1.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (e i))),
    ⟨G*F,fun X => ?_⟩,hf.2.2.weighted_comp e L hf.1 hgm hF hG hdep⟩
  rw [abs_mul]
  exact mul_le_mul (hG X) (hF _) (abs_nonneg _) ((abs_nonneg (g X)).trans (hG X))

end KPZ.Expansion
