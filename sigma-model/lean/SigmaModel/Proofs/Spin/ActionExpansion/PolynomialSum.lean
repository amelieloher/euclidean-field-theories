module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialShape
public import SigmaModel.Proofs.Spin.ActionExpansion.Displacements
public import SigmaModel.Proofs.Spin.ActionExpansion.WeightedTemplates

/-!
# Summing polynomial templates for SpinActionExpansion

L3477. The displacement-weighted coefficient bound controls both the
incident coefficient sum and the total errors at each anchor.
-/

@[expose] public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

def retainedShapes (σ : ℝ) (h : ℕ) :
    Finset ((Fin h → Site 0 0 × Site 0 0) × ShapeComponent) :=
  (cutTemplates σ h).filter (fun r => templateRadius r ≤ σ ^ 5) ×ˢ Finset.univ

def shapeRadius {h : ℕ} (t : (Fin h → Site 0 0 × Site 0 0) × ShapeComponent) : ℝ :=
  match t.2 with | .inl _ => templateRadius t.1 | .inr _ => 1

def shapeCoef (K : StepRules) (i : ℕ) (p : ℕ × ℕ)
    (t : (Fin p.2 → Site 0 0 × Site 0 0) × ShapeComponent) : ℝ :=
  K.poly i p.1 p.2 t.1 * shapeWeight K.sym t.1 t.2

theorem shapeCoef_sum (K : StepRules) (i : ℕ) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {rates : ℕ → ℕ → ℝ} {B : ℝ} (hcoef : CoefBound (K.poly i) rates B)
    (σ a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ rates p.1 p.2) :
    ∑ t ∈ retainedShapes σ p.2, |shapeCoef K i p t| * Real.exp (a * shapeRadius t) ≤
      (8 + Real.exp a) * B := by
  let S := (cutTemplates σ p.2).filter (fun r => templateRadius r ≤ σ ^ 5)
  simp only [retainedShapes, Finset.sum_product, shapeCoef, abs_mul, mul_assoc,
    ← Finset.mul_sum]
  have hm (r : Fin p.2 → Site 0 0 × Site 0 0) :
      (∑ c : ShapeComponent, |shapeWeight K.sym r c| * Real.exp (a *
        shapeRadius (r,c))) ≤ 8 * Real.exp (a * templateRadius r) +
        Real.exp a * (if p.2 = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0) :=
    shapeWeight_abs_sum K.sym r a ha
  refine (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hm r) (abs_nonneg _)).trans ?_
  have h1 := poly_incident_weight_sum hcoef hp ha' S
  have h2 : (∑ r ∈ S, |K.poly i p.1 p.2 r| *
      (if p.2 = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0)) ≤ B := by
    by_cases h : p.2 = 1
    · simpa only [h, ite_true] using compensation_weight_sum hcoef hp h S
    · have hB : 0 ≤ B := by simpa using (hcoef p hp).2 ∅
      simpa [h] using hB
  calc
    _ = 8 * (∑ r ∈ S, |K.poly i p.1 p.2 r| * Real.exp (a * templateRadius r)) +
      Real.exp a * (∑ r ∈ S, |K.poly i p.1 p.2 r| *
        (if p.2 = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 8 * B + Real.exp a * B :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    _ = _ := by ring

theorem shapeCoef_abs_sum (K : StepRules) (i : ℕ) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {rates : ℕ → ℕ → ℝ} {B : ℝ} (hcoef : CoefBound (K.poly i) rates B) (σ : ℝ) :
    ∑ t ∈ retainedShapes σ p.2, |shapeCoef K i p t| ≤ 9 * B := by
  have hh := shapeCoef_sum K i hp hcoef σ 0 le_rfl (hcoef p hp).1.le
  simpa only [zero_mul, Real.exp_zero, mul_one, show (8:ℝ)+1=9 by norm_num] using hh

/-- Sum the order-one local expansions with their shape coefficients. -/
theorem polynomial_order_one {n h m : ℕ} {δ C B : ℝ}
    (hC : 0 < C) (hB : 0 < B) (j : ℕ) (hp : (1,h) ∈ polyOrders)
    (localExpansion :
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent),
      ∃ a : (Fin m → G × Fin n) → ℝ,
        (∀ η o, 0 ≤ η →
          spinWickIncident (fun i j => T.dist i.1 j.1) η o a ≤ B *
            Real.exp (j * η * shapeRadius (r,c))) ∧
        ∀ s R, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
            ErrorLe (fun v => s ^ (1 - (h : ℤ)) * shapeEval T e r c s v -
                s * spinWickEval a v) z ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h+2)))) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
      (K : StepRules) (i : ℕ) (σ : ℝ) {rates : ℕ → ℕ → ℝ} {Bcoef : ℝ},
      0 < Bcoef → CoefBound (K.poly i) rates Bcoef →
      ∀ η : ℝ, 0 ≤ η → j * η ≤ rates 1 h →
      ∃ a : (Fin m → G × Fin n) → ℝ,
        (∀ o, spinWickIncident (fun i j => T.dist i.1 j.1) η o a ≤
          B * ((8 + Real.exp (j * η)) * Bcoef)) ∧
        ∀ s R, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
          ErrorLe (fun v => s ^ (1 - (h : ℤ)) *
            (∑ t ∈ retainedShapes σ h, shapeCoef K i (1,h) t *
              shapeEval T e t.1 t.2 s v) - s * spinWickEval a v)
            z ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h+2)) * (9 * Bcoef)) := by
  classical
  intro G _ _ T e K i σ rates Bcoef hBC hcoef η hη hη'
  let S := retainedShapes σ h
  choose a hinc herr using fun t : (Fin h → Site 0 0 × Site 0 0) × ShapeComponent =>
    localExpansion T e t.1 t.2
  refine ⟨fun v => ∑ t ∈ S, shapeCoef K i (1,h) t * a t v, ?_, ?_⟩
  · intro o
    have H := weighted_template_sum S a (shapeCoef K i (1,h)) (fun _ _ => 0)
      (fun i j => T.dist i.1 j.1) η B
      (fun t => Real.exp (j * η * shapeRadius t))
      (fun t _ o => hinc t η o hη)
    exact (H.1 o).trans (mul_le_mul_of_nonneg_left
      (shapeCoef_sum K i hp hcoef σ (j * η) (by positivity) hη') hB.le)
  · intro s R hs hR hsmall z hz
    let g := fun (t : (Fin h → Site 0 0 × Site 0 0) × ShapeComponent) v =>
      s ^ (1 - (h : ℤ)) * shapeEval T e t.1 t.2 s v
    have H := weighted_template_sum S a (shapeCoef K i (1,h)) g
      (fun i j => T.dist i.1 j.1) η B
      (fun t => Real.exp (j * η * shapeRadius t))
      (fun t _ o => hinc t η o hη)
    have he := H.2 s z _ (fun t _ => herr t s R hs hR hsmall z hz)
    have hh := he.mono (mul_le_mul_of_nonneg_left
      (shapeCoef_abs_sum K i hp hcoef σ) (by positivity))
    convert hh using 1
    funext v
    simp only [g, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem polynomial_order_two {n h : ℕ} {δ C : ℝ} (hC : 0 < C)
    (hp : (2,h) ∈ polyOrders)
    (H : ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent),
        ∀ s R : ℝ, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
            ErrorLe (fun v => s ^ (2 - (h : ℤ)) * shapeEval T e r c s v) z
              ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h)))) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
      (K : StepRules) (i : ℕ) (σ : ℝ) {rates : ℕ → ℕ → ℝ} {Bcoef : ℝ},
      CoefBound (K.poly i) rates Bcoef →
      ∀ s R, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
        ∀ z, ‖z‖ ≤ R →
          ErrorLe (fun v => s ^ (2 - (h : ℤ)) *
            (∑ t ∈ retainedShapes σ h, shapeCoef K i (2,h) t * shapeEval T e t.1 t.2 s v))
            z ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h)) * (9 * Bcoef)) := by
  intro G _ _ T e K i σ rates Bcoef hcoef s R hs hR hsmall z hz
  let S := retainedShapes σ h
  have he := ErrorLe.sum S fun t _ => (H T e t.1 t.2 s R hs hR hsmall z hz).smul
    (shapeCoef K i (2,h) t)
  have hb : 0 ≤ (Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h)) := by positivity
  have hsum := shapeCoef_abs_sum K i hp hcoef σ
  have hbound : (∑ t ∈ S, |shapeCoef K i (2,h) t| *
        ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h)))) ≤
      (Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h)) * (9 * Bcoef) := by
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hsum hb
  refine (he.mono hbound).congr (Filter.EventuallyEq.of_eq ?_)
  funext v
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

end SigmaModel.SpinActionExpansion
