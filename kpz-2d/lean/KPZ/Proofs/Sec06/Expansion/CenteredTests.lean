module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Vanishing under changes of fewer than a specified number of reference
marginals, for the centred-factor count of Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set

namespace KPZ.Expansion

/-- A test of order at least `q` has mean zero whenever fewer than `q`
of the reference marginals are replaced by arbitrary probability measures. -/
@[expose] public def CenteredOrder {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : I → Measure E) (q : ℕ) (f : (I → E) → ℝ) : Prop :=
  ∀ (S : Finset I), S.card < q → ∀ (ν : I → Measure E) [∀ i, IsProbabilityMeasure (ν i)],
    (∀ i ∉ S, ν i = μ i) → ∫ x, f x ∂Measure.pi ν = 0

section
variable {I E : Type*} [Fintype I] [MeasurableSpace E]

public theorem CenteredOrder.product {μ : I → Measure E} {J : Finset I}
    {f : I → E → ℝ} (h : ∀ i ∈ J, ∫ x, f i x ∂μ i = 0) :
    CenteredOrder μ J.card (fun X => ∏ i, f i (X i)) := by
  classical
  intro S hS ν hν hEq
  obtain ⟨i,hi,hij⟩ : ∃ i ∈ J, i ∉ S := by
    by_contra! h'
    exact (not_le_of_gt hS) (Finset.card_le_card h')
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hEq i hij,h i hi])

public theorem CenteredOrder.mono {μ : I → Measure E} {q r : ℕ} {f : (I → E) → ℝ}
    (h : CenteredOrder μ q f) (hr : r ≤ q) : CenteredOrder μ r f :=
  fun S hS ν _ hν => h S (hS.trans_le hr) ν hν

public theorem CenteredOrder.zero (μ : I → Measure E) (q : ℕ) :
    CenteredOrder μ q 0 := by
  intro S hS ν hν he
  exact integral_zero _ _

public theorem CenteredOrder.const_mul {μ : I → Measure E} {q : ℕ} {f : (I → E) → ℝ}
    (h : CenteredOrder μ q f) (C : ℝ) : CenteredOrder μ q (fun X => C*f X) := by
  intro S hS ν hν he
  rw [integral_const_mul, h S hS ν he,mul_zero]

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))

public theorem CenteredOrder.add {μ : I → Measure E} {q : ℕ} {f g : (I → E) → ℝ}
    (hf : CenteredOrder μ q f) (hg : CenteredOrder μ q g)
    (hfm : Measurable f) (hgm : Measurable g)
    (hfb : ∃ C, ∀ X, |f X| ≤ C) (hgb : ∃ C, ∀ X, |g X| ≤ C) :
    CenteredOrder μ q (fun X => f X+g X) := by
  obtain ⟨F,hF⟩ := hfb
  obtain ⟨G,hG⟩ := hgb
  intro S hS ν hν he
  rw [integral_add (bounded_integrable hfm hF) (bounded_integrable hgm hG),
    hf S hS ν he,hg S hS ν he,add_zero]

public theorem CenteredOrder.sum {A : Type*} (L : Finset A)
    {μ : I → Measure E} {q : ℕ} {f : A → (I → E) → ℝ}
    (hf : ∀ a ∈ L, CenteredOrder μ q (f a))
    (hfm : ∀ a ∈ L, Measurable (f a))
    (hfb : ∀ a ∈ L, ∃ C, ∀ X, |f a X| ≤ C) :
    CenteredOrder μ q (fun X => ∑ a ∈ L, f a X) := by
  intro S hS ν hν he
  rw [integral_finsetSum _ (fun a ha => by
    obtain ⟨C,hC⟩ := hfb a ha
    exact bounded_integrable (hfm a ha) hC)]
  exact Finset.sum_eq_zero fun a ha => hf a ha S hS ν he

public theorem CenteredOrder.integral {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {μ : I → Measure E} {q : ℕ}
    {f : Y → (I → E) → ℝ} (hf : ∀ᵐ y ∂ν, CenteredOrder μ q (f y))
    (hfm : Measurable (Function.uncurry f)) {C : ℝ} (hfb : ∀ y X, |f y X| ≤ C) :
    CenteredOrder μ q (fun X => ∫ y, f y X ∂ν) := by
  intro S hS κ hκ he
  rw [← integral_integral_swap (μ := ν) (ν := Measure.pi κ)
    (bounded_integrable hfm (fun p => hfb p.1 p.2))]
  exact integral_eq_zero_of_ae (hf.mono fun y hy => hy S hS κ he)

end

end KPZ.Expansion
