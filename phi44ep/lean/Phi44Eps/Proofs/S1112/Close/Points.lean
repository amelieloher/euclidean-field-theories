module

public import Phi44Eps.Defs.S1112.SignedMeasures
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent displacements of several points

Paper `paper/phi44eps.tex`, lines 4437–4441: "We move `z₂, z₃, z₄` to the origin one after the other. Moving `z_i` costs at most the last bound with `a = z_i`, times the total mass of the other three factors."
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.ClosePoints

variable {n : ℕ} (N : Measure Space) [IsFiniteMeasure N]

/-- The translation of one point. `T` bounds the effect of the translation by `b` on the law `N` of one displacement. -/
private theorem move_one (i : Fin (n + 1)) (b : Space) {T : ℝ} (hT : ∀ f : Space → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → |∫ x, (f (x + b) - f x) ∂N| ≤ T)
    {f : (Fin (n + 1) → Space) → ℝ} (hf : Measurable f) (h1 : ∀ w, |f w| ≤ 1) :
    |∫ w, (f (w + Pi.single i b) - f w) ∂Measure.pi fun _ => N| ≤ T * N.real Set.univ ^ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space) i
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => N) i
  let g : Space × (Fin n → Space) → ℝ := fun p => f (i.insertNth p.1 p.2)
  have hins : Measurable fun p : Space × (Fin n → Space) => (i.insertNth p.1 p.2 : Fin (n + 1) → Space) := e.symm.measurable
  have hg : Measurable g := hf.comp hins
  have hgb : Measurable fun p : Space × (Fin n → Space) => g (p.1 + b, p.2) := hg.comp (by fun_prop)
  have e1 (w : Fin (n + 1) → Space) : f (w + Pi.single i b) - f w = g ((e w).1 + b, (e w).2) - g (e w) := by
    have h2 : (i.insertNth ((e w).1 + b) (e w).2 : Fin (n + 1) → Space) = w + Pi.single i b := by
      refine Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩
      · simp [e]
      · funext j
        simp [e, Fin.removeNth]
    have h3 : (i.insertNth (e w).1 (e w).2 : Fin (n + 1) → Space) = w := e.symm_apply_apply w
    simp only [g, h2, h3]
  have hb (p : Space × (Fin n → Space)) : ‖g (p.1 + b, p.2) - g p‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa only [Real.norm_eq_abs, one_add_one_eq_two] using add_le_add (h1 _) (h1 _))
  have e2 : ∫ w, (f (w + Pi.single i b) - f w) ∂Measure.pi (fun _ => N) = ∫ p, (g (p.1 + b, p.2) - g p) ∂N.prod (Measure.pi fun _ => N) := by
    rw [← hp.integral_comp e.measurableEmbedding]
    exact integral_congr_ae (.of_forall e1)
  have hi : Integrable (fun p : Space × (Fin n → Space) => g (p.1 + b, p.2) - g p) (N.prod (Measure.pi fun _ => N)) := .of_bound (hgb.sub hg).aestronglyMeasurable 2 (.of_forall hb)
  rw [e2, integral_prod_symm _ hi]
  have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => N) (f := fun y => ∫ x, (g (x + b, y) - g (x, y)) ∂N) (C := T)
    (.of_forall fun y => hT (fun x => g (x, y)) (hg.comp measurable_prodMk_right) fun x => h1 _)
  simpa [measureReal_def, Measure.pi_univ, ENNReal.toReal_pow] using h2

/-- The translation of all points, one after the other. -/
theorem move_all (b : Fin (n + 1) → Space) {T : ℝ} (hT : ∀ i, ∀ f : Space → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → |∫ x, (f (x + b i) - f x) ∂N| ≤ T)
    {f : (Fin (n + 1) → Space) → ℝ} (hf : Measurable f) (h1 : ∀ w, |f w| ≤ 1) :
    |∫ w, f (w + b) ∂(Measure.pi fun _ => N) - ∫ w, f w ∂Measure.pi fun _ => N| ≤ (n + 1) * (T * N.real Set.univ ^ n) := by
  have hi (c : Fin (n + 1) → Space) : Integrable (fun w => f (w + c)) (Measure.pi fun _ => N) :=
    .of_bound (hf.comp (measurable_add_const c)).aestronglyMeasurable 1 (.of_forall fun w => h1 _)
  have key (S : Finset (Fin (n + 1))) : |∫ w, f (w + ∑ i ∈ S, Pi.single i (b i)) ∂(Measure.pi fun _ => N) - ∫ w, f w ∂Measure.pi fun _ => N| ≤ #S * (T * N.real Set.univ ^ n) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hS ih =>
      have h := move_one N i (b i) (hT i) (f := fun w => f (w + ∑ i ∈ S, Pi.single i (b i))) (hf.comp (measurable_add_const _)) fun w => h1 _
      have h2 (w : Fin (n + 1) → Space) : w + Pi.single i (b i) + ∑ i ∈ S, Pi.single i (b i) = w + ∑ i ∈ insert i S, Pi.single i (b i) := by rw [sum_insert hS, add_assoc]
      simp only [h2] at h
      rw [integral_sub (hi _) (hi _)] at h
      rw [card_insert_of_notMem hS]
      push_cast
      have h3 := abs_sub_le (∫ w, f (w + ∑ i ∈ insert i S, Pi.single i (b i)) ∂Measure.pi fun _ => N) (∫ w, f (w + ∑ i ∈ S, Pi.single i (b i)) ∂Measure.pi fun _ => N)
        (∫ w, f w ∂Measure.pi fun _ => N)
      linarith
  have h := key univ
  rw [univ_sum_single] at h
  simpa using h

end Phi44Eps.Proofs.ClosePoints
