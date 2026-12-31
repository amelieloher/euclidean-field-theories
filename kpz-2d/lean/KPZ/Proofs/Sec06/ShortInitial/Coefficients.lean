module

public import KPZ.Proofs.Sec06.ShortInitial.PositionTests
public import KPZ.Proofs.Sec06.ShortInitial.WeightedMarginal
public import KPZ.Proofs.Sec06.Expansion.ShortInitialPolynomial
public import KPZ.Proofs.Sec06.Expansion.Variation

/-! The two coefficient families of Step 6 use the same weighted marginals. -/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace KPZ.ShortInitial

def forget (a : ObservationShape) (s : ℕ) (X : Fin (augmented a s).positions → Plane) :
    Fin a.positions → Plane := X ∘ retained a s

theorem measurable_forget (a : ObservationShape) (s : ℕ) : Measurable (forget a s) :=
  Measurable.of_eval fun i => measurable_pi_apply (retained a s i)

theorem weight_measurable (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞) (T : ℝ) :
    Measurable (weight a s l T) :=
  (weight_joint_measurable a s l).comp (measurable_const.prodMk measurable_id)

def marginal (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞) (T : ℝ)
    (ν : PositionMeasures (augmented a s).positions) : PositionMeasures a.positions :=
  if hl : 1 ≤ l then
    (exists_weightedMarginal _ (measurable_forget a s) ν _
      (weight_measurable a s l T) (weight_bound a s hl T)).choose
  else 0

theorem marginal_spec (a : ObservationShape) (s : ℕ) {l : ℝ≥0∞} (hl : 1 ≤ l) (T : ℝ)
    (ν : PositionMeasures (augmented a s).positions) :
    (∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → (∃ F : ℝ, ∀ X, |f X| ≤ F) →
      integrateSigned (marginal a s l T ν) f =
        integrateSigned ν (fun X => weight a s l T X * f (forget a s X))) ∧
    ∀ W : (Fin a.positions → Plane) → ℝ≥0∞, Measurable W →
      ∫⁻ Y, W Y ∂(marginal a s l T ν).totalVariation ≤
        ∫⁻ X, ENNReal.ofReal |weight a s l T X| * W (forget a s X) ∂ν.totalVariation := by
  rw [marginal, dite_eq_left hl]
  exact (exists_weightedMarginal _ (measurable_forget a s) ν _
    (weight_measurable a s l T) (weight_bound a s hl T)).choose_spec

def terms (a : ObservationShape) (k : ℕ) := Finset.range (a.initialShort * (2*k+1) + 1)

def scalar (a : ObservationShape) (k s : ℕ) : ℝ :=
  (Expansion.shortInitialPolynomial a.initialShort k).coeff s

def assemble (a : ObservationShape) (k : ℕ) (l : ℝ≥0∞) (T : ℝ)
    (ν : ∀ s, PositionMeasures (augmented a s).positions) : PositionMeasures a.positions :=
  ∑ s ∈ terms a k, scalar a k s • marginal a s l T (ν s)

theorem assemble_measurable (a : ObservationShape) (k : ℕ) (l : ℝ≥0∞)
    (ν : ∀ s, ℝ → PositionMeasures (augmented a s).positions)
    (hν : ∀ s ∈ terms a k, ∀ S, MeasurableSet S → Measurable (fun T => ν s T S))
    (S : Set (Fin a.positions → Plane)) (hS : MeasurableSet S) :
    Measurable (fun T => assemble a k l T (fun s => ν s T) S) := by
  have hm (s) (hs : s ∈ terms a k) :
      Measurable (fun T => marginal a s l T (ν s T) S) := by
    by_cases hl : 1 ≤ l
    · exact weightedMarginal_measurable (measurable_forget a s) (hν s hs)
        (weight_joint_measurable a s l) (weight_bound a s hl)
        (σ := fun T => marginal a s l T (ν s T))
        (fun T => (marginal_spec a s hl T _).1) S hS
    · simp only [marginal, dite_eq_right hl]
      exact measurable_const
  unfold assemble
  generalize terms a k = I at hm ⊢
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul]
    exact (measurable_const.mul (hm i (Finset.mem_insert_self _ _))).add
      (ih fun s hs => hm s (Finset.mem_insert_of_mem hs))

end KPZ.ShortInitial
