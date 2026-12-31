module

public import Phi44Eps.Proofs.Foundations.GaussianDomination.Weight
import Mathlib.Tactic.Ring

/-!
# The reflection inequality for the partition function with a shift

Background for `paper/phi44eps.tex`, lines 1083 and 1095. Let `ϑ` be an involution of the finite set `X` that preserves the symmetric matrix `M` and exchanges the half `P` with its complement, and let
`M(x,ϑy)`, `x, y ∈ P`, be positive semidefinite. Then `Z(u)² ≤ Z(u₊) Z(u₋)`, where `u₊` and `u₋` are the symmetric functions that agree with `u` on `P` and on its complement
(`shiftPartition_sq_le`): the two halves are two copies coupled by `M(x,ϑy)`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GaussianDomination

/-! ### The two halves -/

section Halves

variable {X : Type} [Fintype X] {P : X → Prop} [DecidablePred P] {ϑ : X → X}

/-- The configuration that is `p.1` on `P`, and `p.2` on the complement, read through the reflection. -/
private def join (hP : ∀ x, P (ϑ x) ↔ ¬P x) (p : ({x // P x} → ℝ) × ({x // P x} → ℝ)) (x : X) : ℝ :=
  if hx : P x then p.1 ⟨x, hx⟩ else p.2 ⟨ϑ x, (hP x).2 hx⟩

omit [Fintype X] in
private theorem join_pos (hP : ∀ x, P (ϑ x) ↔ ¬P x) (p : ({x // P x} → ℝ) × ({x // P x} → ℝ)) (x : {x // P x}) : join hP p x = p.1 x :=
  dite_eq_left x.2

omit [Fintype X] in
private theorem join_reflect (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (p : ({x // P x} → ℝ) × ({x // P x} → ℝ)) (x : {x // P x}) :
    join hP p (ϑ x) = p.2 x := by
  have hn : ¬P (ϑ x) := fun h => (hP x).1 h x.2
  rw [join, dite_eq_right hn]
  exact congrArg p.2 (Subtype.ext (hϑ x))

omit [Fintype X] in
private theorem measurable_join (hP : ∀ x, P (ϑ x) ↔ ¬P x) : Measurable (join hP) := by
  refine Measurable.of_eval fun x => ?_
  by_cases hx : P x
  · simp only [join, dite_eq_left hx]
    fun_prop
  · simp only [join, dite_eq_right hx]
    fun_prop

/-- The reflection as a bijection of the half onto its complement. -/
private def halfEquiv (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) : {x // P x} ≃ {x // ¬P x} :=
  ⟨fun x => ⟨ϑ x, fun h => (hP x).1 h x.2⟩, fun x => ⟨ϑ x, (hP x).2 x.2⟩, fun x => Subtype.ext (hϑ x), fun x => Subtype.ext (hϑ x)⟩

private theorem sFinite_ferroRef (g : ℝ≥0∞) (b : ℝ) (X : Type) [Fintype X] : SFinite (ferroRef g b X) := by
  unfold ferroRef
  infer_instance

private theorem map_join (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (g : ℝ≥0∞) (b : ℝ) :
    ((ferroRef g b {x // P x}).prod (ferroRef g b {x // P x})).map (join hP) = ferroRef g b X := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_join hP) (MeasurableSet.univ_pi hs)]
  have hpre : join hP ⁻¹' (Set.univ.pi s) = (Set.univ.pi fun x : {x // P x} => s x.1) ×ˢ (Set.univ.pi fun x : {x // P x} => s (ϑ x.1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun x => join_pos hP p x ▸ h x, fun x => join_reflect hϑ hP p x ▸ h (ϑ x)⟩, fun ⟨hl, hr⟩ x => ?_⟩
    by_cases hx : P x
    · exact (join_pos hP p ⟨x, hx⟩).symm ▸ hl ⟨x, hx⟩
    · have h := hr ⟨ϑ x, (hP x).2 hx⟩
      rw [← join_reflect hϑ hP] at h
      simpa only [hϑ] using h
  have := sFinite_ferroRef g b {x // P x}
  rw [hpre, Measure.prod_prod, ferroRef, Measure.pi_pi, Measure.pi_pi, ← Fintype.prod_subtype_mul_prod_subtype P (fun x => singleSpin g b (s x))]
  congr 1
  exact Equiv.prod_comp (halfEquiv hϑ hP) fun x => singleSpin g b (s x.1)

private theorem sum_halves (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (f : X → ℝ) : ∑ x, f x = ∑ x : {x // P x}, f x + ∑ x : {x // P x}, f (ϑ x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  congr 1
  exact (Equiv.sum_comp (halfEquiv hϑ hP) fun x => f x.1).symm

variable {M : Matrix X X ℝ}

/-- The quadratic form in terms of the two halves. -/
private theorem form_halves (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (hs : M.IsSymm) (hM : ∀ x y, M (ϑ x) (ϑ y) = M x y) (ψ : X → ℝ) :
    (∑ x, ∑ y, ψ x * M x y * ψ y) / 2 = (∑ x : {x // P x}, ∑ y : {x // P x}, ψ x * M x y * ψ y) / 2 +
      (∑ x : {x // P x}, ∑ y : {x // P x}, ψ (ϑ x) * M x y * ψ (ϑ y)) / 2 + ∑ x : {x // P x}, ∑ y : {x // P x}, ψ x * M x (ϑ y) * ψ (ϑ y) := by
  have hcross : ∑ x : {x // P x}, ∑ y : {x // P x}, ψ (ϑ x) * M (ϑ x) y * ψ y = ∑ x : {x // P x}, ∑ y : {x // P x}, ψ x * M x (ϑ y) * ψ (ϑ y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← hs.apply]
    ring
  rw [sum_halves hϑ hP]
  simp only [sum_halves hϑ hP fun y => ψ _ * M _ y * ψ y, sum_add_distrib, hM, hcross]
  ring

/-- The weight of one half. -/
private noncomputable def halfWeight (P : X → Prop) [DecidablePred P] (M : Matrix X X ℝ) (lam h : ℝ) (a φ : {x // P x} → ℝ) : ℝ :=
  Real.exp (shiftExponent (fun x y : {x // P x} => M x y) lam h a φ)

private theorem shiftPartition_eq_pairing (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (hs : M.IsSymm) (hM : ∀ x y, M (ϑ x) (ϑ y) = M x y)
    (g : ℝ≥0∞) (b lam h : ℝ) (u : X → ℝ) :
    shiftPartition g b M lam h u = pairing (ferroRef g b {x // P x}) (fun x y : {x // P x} => M x (ϑ y))
      (halfWeight P M lam h fun x => u x) (halfWeight P M lam h fun x => u (ϑ x)) (fun x => u x) (fun x => u (ϑ x)) := by
  rw [shiftPartition, ← map_join hϑ hP, integral_map (measurable_join hP).aemeasurable (by fun_prop)]
  unfold pairing
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [halfWeight, ← Real.exp_add]
  congr 1
  rw [shiftExponent, form_halves hϑ hP hs hM fun x => join hP p x - u x, sum_halves hϑ hP]
  simp only [join_pos, join_reflect hϑ, shiftExponent]
  ring

/-- **The reflection inequality.** `Z(u)² ≤ Z(u₊) Z(u₋)`. -/
theorem shiftPartition_sq_le (hϑ : ∀ x, ϑ (ϑ x) = x) (hP : ∀ x, P (ϑ x) ↔ ¬P x) (hs : M.IsSymm) (hM : ∀ x y, M (ϑ x) (ϑ y) = M x y)
    (hK : Matrix.PosSemidef fun x y : {x // P x} => M x (ϑ y)) {g : ℝ≥0∞} (hg : 0 < g) (b lam h : ℝ) (u : X → ℝ) :
    shiftPartition g b M lam h u ^ 2 ≤
      shiftPartition g b M lam h (fun x => if P x then u x else u (ϑ x)) * shiftPartition g b M lam h (fun x => if P x then u (ϑ x) else u x) := by
  have hn (x : {x // P x}) : ¬P (ϑ x) := fun h => (hP x).1 h x.2
  have h1 := shiftPartition_eq_pairing hϑ hP hs hM g b lam h fun x => if P x then u x else u (ϑ x)
  have h2 := shiftPartition_eq_pairing hϑ hP hs hM g b lam h fun x => if P x then u (ϑ x) else u x
  simp only [hn, ite_false, hϑ, Subtype.prop, ite_true] at h1 h2
  rw [h1, h2, shiftPartition_eq_pairing hϑ hP hs hM]
  have := sFinite_ferroRef g b {x // P x}
  have hi (a : {x // P x} → ℝ) : Integrable (fun φ => halfWeight P M lam h a φ * Real.exp ((∑ x : {x // P x}, ∑ y : {x // P x}, (φ x - a x) * M x (ϑ y) * (φ y - a y)) / 2))
      (ferroRef g b {x // P x}) := by
    refine (integrable_exp_shiftExponent hg b (fun x y : {x // P x} => M x y + M x (ϑ y)) lam h a).congr (.of_forall fun φ => ?_)
    simp only [halfWeight, ← Real.exp_add, shiftExponent, mul_add, add_mul, sum_add_distrib]
    congr 1
    ring
  exact pairing_sq_le _ hK _ _ _ _ (hi _) (hi _)

end Halves

end GaussianDomination

end Phi44Eps.Proofs
