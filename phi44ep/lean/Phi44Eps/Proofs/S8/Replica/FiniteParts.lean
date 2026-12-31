module

public import Phi44Eps.Proofs.S8.Replica.Words
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Mathlib.Data.Matrix.Block

/-!
# Integration by parts in `φ₊(j)` or `φ₋(j)` in finite volume

Paper `paper/phi44eps.tex`, lines 2395 and 2407–2414. Two independent copies of the ferromagnet on `X` are the ferromagnet on `X ⊕ X` with the matrix `J ⊕ J` (`map_doubleLaw`). So integration by parts at the sites `j` of the two
copies, added with the sign `τ`, is integration by parts in `φ_τ(j)`: the derivative of the energy is `(g/2)(φ_τ³ + 3φ_τ φ_{-τ}²)(j) - ∑_y J(j,y) φ_τ(y)`. The derivative of a word is the sum of the words `dropLetter τ j w`, in which
one letter `(τ,j)` is left out.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ReplicaWords

/-- The words that arise from `w` if one letter `(τ,j)` is left out: the derivative in `φ_τ(j)`. -/
@[expose] def dropLetter {X : Type*} [DecidableEq X] (τ : Bool) (j : X) : List (Bool × X) → List (List (Bool × X))
  | [] => []
  | u :: w => (if u = (τ, j) then [w] else []) ++ (dropLetter τ j w).map (u :: ·)

section Derivative

variable {X : Type*} [DecidableEq X]

/-- The derivative of a word, if that of the letter `(τ,x)` is `c τ` for `x = j` and zero for `x ≠ j`. -/
private noncomputable def wordDeriv (c : Bool → ℝ) (j : X) : List (Bool × X) → (X → ℝ) × (X → ℝ) → ℝ
  | [], _ => 0
  | u :: w, ψ => (if u.2 = j then c u.1 else 0) * word w ψ + letter u ψ * wordDeriv c j w ψ

omit [DecidableEq X] in
private theorem coefficient (σ τ : Bool) : (1 / √2 + sgn τ * (sgn σ / √2)) / √2 = if σ = τ then 1 else 0 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √2 ≠ (0 : ℝ) := (one_pos.trans_le one_le_sqrt_two).ne'
  have h4 : (1 / √2 + sgn τ * (sgn σ / √2)) / √2 = (1 + sgn τ * sgn σ) / √2 ^ 2 := by
    field_simp
  rw [h4, h2]
  cases σ <;> cases τ <;> norm_num [sgn]

private theorem wordDeriv_combine (τ : Bool) (j : X) (w : List (Bool × X)) (ψ : (X → ℝ) × (X → ℝ)) :
    (wordDeriv (fun _ => 1 / √2) j w ψ + sgn τ * wordDeriv (fun σ => sgn σ / √2) j w ψ) / √2 = ((dropLetter τ j w).map fun v => word v ψ).sum := by
  induction w with
  | nil => simp [wordDeriv, dropLetter]
  | cons u w ih =>
    have h4 (L : List (List (Bool × X))) : (L.map fun v => word (u :: v) ψ).sum = letter u ψ * (L.map fun v => word v ψ).sum := by
      simp only [word_cons, List.sum_map_mul_left]
    have h5 : ((if u = (τ, j) then [w] else []).map fun v => word v ψ).sum =
        ((if u.2 = j then 1 / √2 else 0) + sgn τ * (if u.2 = j then sgn u.1 / √2 else 0)) / √2 * word w ψ := by
      rcases u with ⟨σ, x⟩
      by_cases hx : x = j
      · subst hx
        have h6 := coefficient σ τ
        simp only [ite_true] at h6 ⊢
        rw [h6]
        by_cases hσ : σ = τ <;> simp [hσ]
      · simp [hx]
    simp only [dropLetter, List.map_append, List.sum_append, List.map_map, Function.comp_def, h4, ← ih, h5, wordDeriv]
    ring

end Derivative

variable {X : Type} [Fintype X]

/-- The two copies as a pair. -/
private def halves (φ : X ⊕ X → ℝ) : (X → ℝ) × (X → ℝ) := (fun x => φ (.inl x), fun x => φ (.inr x))

omit [Fintype X] in
private theorem measurable_halves : Measurable (halves : (X ⊕ X → ℝ) → _) := by
  unfold halves
  fun_prop

/-- The matrix `J ⊕ J`. -/
private def double (J : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ := Matrix.fromBlocks J 0 0 J

private theorem ferroExponent_double (J : Matrix X X ℝ) (φ : X ⊕ X → ℝ) :
    ferroExponent (double J) 0 φ = ferroExponent J 0 (halves φ).1 + ferroExponent J 0 (halves φ).2 := by
  simp [ferroExponent, double, halves, Fintype.sum_sum_type]
  ring

/-- Two independent copies are the ferromagnet with the matrix `J ⊕ J`. -/
private theorem map_doubleLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) :
    (ferroLaw g b (double J) 0).map halves = (ferroLaw g b J 0).prod (ferroLaw g b J 0) := by
  have hp := measurePreserving_sumPiEquivProdPi (X := fun _ : X ⊕ X => ℝ) fun _ => singleSpin g b
  set e := MeasurableEquiv.sumPiEquivProdPi fun _ : X ⊕ X => ℝ
  have hs : SFinite (ferroMeasure g b J 0) := by unfold ferroMeasure; infer_instance
  have hm : (ferroMeasure g b (double J) 0).map e = (ferroMeasure g b J 0).prod (ferroMeasure g b J 0) := by
    unfold ferroMeasure
    rw [prod_withDensity (by fun_prop) (by fun_prop), ← hp.map_eq]
    ext s hs
    rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs, setLIntegral_map hs (by fun_prop) e.measurable]
    refine lintegral_congr fun φ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ferroExponent_double]
    rfl
  have hZ : ferroPartition g b (double J) 0 = ferroPartition g b J 0 * ferroPartition g b J 0 := by
    have h := congrArg (fun μ => μ Set.univ) hm
    simp only [MeasurableEquiv.map_apply, Set.preimage_univ] at h
    unfold ferroPartition
    rw [h, ← Set.univ_prod_univ, Measure.prod_prod]
  change Measure.map e _ = _
  rw [ferroLaw, ferroLaw, Measure.map_smul _ e.measurable.aemeasurable, hm, hZ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.mul_inv (Or.inl (ferroPartition_pos hg b J 0).ne') (Or.inl (ferroPartition_lt_top hg b J 0).ne)]

omit [Fintype X] in
private theorem continuous_letter (u : Bool × X) : Continuous fun φ : X ⊕ X → ℝ => letter u (halves φ) := by
  unfold letter halves
  fun_prop

private theorem expBounded_letter (u : Bool × X) : ExpBounded fun φ : X ⊕ X → ℝ => letter u (halves φ) := by
  have h := expBounded_mul (OneSite.expBounded_add (OneSite.expBounded_apply (X := X ⊕ X) (.inl u.2))
    (expBounded_mul (expBounded_const (sgn u.1)) (OneSite.expBounded_apply (X := X ⊕ X) (.inr u.2)))) (expBounded_const (√2)⁻¹)
  simpa only [letter, halves, div_eq_mul_inv] using h

private theorem word_regular (w : List (Bool × X)) : Continuous (fun φ : X ⊕ X → ℝ => word w (halves φ)) ∧ ExpBounded fun φ : X ⊕ X → ℝ => word w (halves φ) := by
  induction w with
  | nil => exact ⟨by simpa only [word_nil] using continuous_const, by simpa only [word_nil] using expBounded_const 1⟩
  | cons u w ih =>
    simp only [word_cons]
    exact ⟨(continuous_letter u).mul ih.1, expBounded_mul (expBounded_letter u) ih.2⟩

variable [DecidableEq X]

private theorem wordDeriv_regular (c : Bool → ℝ) (j : X) (w : List (Bool × X)) :
    Continuous (fun φ : X ⊕ X → ℝ => wordDeriv c j w (halves φ)) ∧ ExpBounded fun φ : X ⊕ X → ℝ => wordDeriv c j w (halves φ) := by
  induction w with
  | nil => exact ⟨by simpa only [wordDeriv] using continuous_const, by simpa only [wordDeriv] using expBounded_const 0⟩
  | cons u w ih =>
    simp only [wordDeriv]
    exact ⟨((word_regular w).1.const_mul _).add ((continuous_letter u).mul ih.1),
      OneSite.expBounded_add (expBounded_mul (expBounded_const _) (word_regular w).2) (expBounded_mul (expBounded_letter u) ih.2)⟩

omit [Fintype X] in
private theorem hasDerivAt_word {c : Bool → ℝ} {j : X} {p : X ⊕ X} (φ : X ⊕ X → ℝ)
    (h : ∀ u : Bool × X, HasDerivAt (fun s => letter u (halves (Function.update φ p s))) (if u.2 = j then c u.1 else 0) (φ p)) (w : List (Bool × X)) :
    HasDerivAt (fun s => word w (halves (Function.update φ p s))) (wordDeriv c j w (halves φ)) (φ p) := by
  induction w with
  | nil => simpa only [word_nil, wordDeriv] using hasDerivAt_const _ _
  | cons u w ih =>
    have h1 := (h u).fun_mul ih
    simp only [Function.update_eq_self] at h1
    simpa only [word_cons, wordDeriv] using h1

omit [Fintype X] in
private theorem hasDerivAt_letter_inl (φ : X ⊕ X → ℝ) (j : X) (u : Bool × X) :
    HasDerivAt (fun s => letter u (halves (Function.update φ (.inl j) s))) (if u.2 = j then 1 / √2 else 0) (φ (.inl j)) := by
  by_cases hu : u.2 = j
  · simpa [letter, halves, hu] using ((hasDerivAt_id (φ (.inl j))).add_const (sgn u.1 * φ (.inr j))).div_const √2
  · simpa [letter, halves, hu] using hasDerivAt_const (φ (.inl j)) ((φ (.inl u.2) + sgn u.1 * φ (.inr u.2)) / √2)

omit [Fintype X] in
private theorem hasDerivAt_letter_inr (φ : X ⊕ X → ℝ) (j : X) (u : Bool × X) :
    HasDerivAt (fun s => letter u (halves (Function.update φ (.inr j) s))) (if u.2 = j then sgn u.1 / √2 else 0) (φ (.inr j)) := by
  by_cases hu : u.2 = j
  · simpa [letter, halves, hu] using (((hasDerivAt_id (φ (.inr j))).const_mul (sgn u.1)).const_add (φ (.inl j))).div_const √2
  · simpa [letter, halves, hu] using hasDerivAt_const (φ (.inr j)) ((φ (.inl u.2) + sgn u.1 * φ (.inr u.2)) / √2)

omit [DecidableEq X] in
/-- The derivative of the energy in `φ_τ(j)`, times a word. -/
private theorem energy_combine (g : ℝ) (J : Matrix X X ℝ) (τ : Bool) (j : X) (w : List (Bool × X)) (ψ : (X → ℝ) × (X → ℝ)) :
    (word w ψ * (g * ψ.1 j ^ 3 - ∑ y, J j y * ψ.1 y) + sgn τ * (word w ψ * (g * ψ.2 j ^ 3 - ∑ y, J j y * ψ.2 y))) / √2 =
      g / 2 * (word ((τ, j) :: (τ, j) :: (τ, j) :: w) ψ + 3 * word ((τ, j) :: (!τ, j) :: (!τ, j) :: w) ψ) - ∑ y, J j y * word ((τ, y) :: w) ψ := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √2 ≠ (0 : ℝ) := (one_pos.trans_le one_le_sqrt_two).ne'
  have hsum : ∑ y, J j y * word ((τ, y) :: w) ψ = word w ψ * (∑ y, J j y * ψ.1 y + sgn τ * ∑ y, J j y * ψ.2 y) / √2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [word_cons, letter]
    ring
  rw [hsum]
  simp only [word_cons, letter]
  cases τ <;> simp only [sgn, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> rw [h2] <;> ring

/-- **Integration by parts in `φ_τ(j)`** for two copies of a finite ferromagnet. -/
theorem mean_ferroLaw_byParts {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (hμ : HasExpMoments (ferroLaw g b J 0)) (τ : Bool) (j : X)
    (w : List (Bool × X)) :
    g.toReal / 2 * (mean (ferroLaw g b J 0) ((τ, j) :: (τ, j) :: (τ, j) :: w) + 3 * mean (ferroLaw g b J 0) ((τ, j) :: (!τ, j) :: (!τ, j) :: w)) =
      ((dropLetter τ j w).map (mean (ferroLaw g b J 0))).sum + ∑ y, J j y * mean (ferroLaw g b J 0) ((τ, y) :: w) := by
  have hJ2 : (double J).IsSymm := Matrix.IsSymm.fromBlocks hJ (by simp) hJ
  obtain ⟨a1, a2, a3⟩ := siteIntegrationByParts (X ⊕ X) g b (double J) 0 hg ht hJ2 (.inl j) _ _ (word_regular w).1 (wordDeriv_regular (fun _ => 1 / √2) j w).1
    (word_regular w).2 (wordDeriv_regular _ j w).2 fun φ => hasDerivAt_word φ (hasDerivAt_letter_inl φ j) w
  obtain ⟨b1, b2, b3⟩ := siteIntegrationByParts (X ⊕ X) g b (double J) 0 hg ht hJ2 (.inr j) _ _ (word_regular w).1 (wordDeriv_regular (fun σ => sgn σ / √2) j w).1
    (word_regular w).2 (wordDeriv_regular _ j w).2 fun φ => hasDerivAt_word φ (hasDerivAt_letter_inr φ j) w
  have e1 (φ : X ⊕ X → ℝ) : ∑ y, double J (.inl j) y * φ y = ∑ y, J j y * (halves φ).1 y := by simp [double, halves, Fintype.sum_sum_type]
  have e2 (φ : X ⊕ X → ℝ) : ∑ y, double J (.inr j) y * φ y = ∑ y, J j y * (halves φ).2 y := by simp [double, halves, Fintype.sum_sum_type]
  simp only [e1, e2, Pi.zero_apply, sub_zero] at a2 a3 b2 b3
  have key : ∫ φ, ((dropLetter τ j w).map fun v => word v (halves φ)).sum ∂ferroLaw g b (double J) 0 =
      ∫ φ, (g.toReal / 2 * (word ((τ, j) :: (τ, j) :: (τ, j) :: w) (halves φ) + 3 * word ((τ, j) :: (!τ, j) :: (!τ, j) :: w) (halves φ)) -
        ∑ y, J j y * word ((τ, y) :: w) (halves φ)) ∂ferroLaw g b (double J) 0 := by
    simp only [← wordDeriv_combine, ← energy_combine]
    rw [integral_div, integral_div, integral_add a1 (b1.const_mul _), integral_const_mul, a3, b3]
    exact congrArg (· / √2) ((integral_add a2 (b2.const_mul _)).trans (by rw [integral_const_mul])).symm
  have hw (v : List (Bool × X)) := integrable_word hμ v
  have hP := map_doubleLaw hg b J
  have hmap {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : AEStronglyMeasurable F ((ferroLaw g b J 0).prod (ferroLaw g b J 0))) :
      ∫ φ, F (halves φ) ∂ferroLaw g b (double J) 0 = ∫ ψ, F ψ ∂(ferroLaw g b J 0).prod (ferroLaw g b J 0) := by
    rw [← hP] at hF ⊢
    exact (integral_map measurable_halves.aemeasurable hF).symm
  have hsum (L : List (List (Bool × X))) : Integrable (fun ψ => (L.map fun v => word v ψ).sum) ((ferroLaw g b J 0).prod (ferroLaw g b J 0)) ∧
      ∫ ψ, (L.map fun v => word v ψ).sum ∂(ferroLaw g b J 0).prod (ferroLaw g b J 0) = (L.map (mean (ferroLaw g b J 0))).sum := by
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(hw v).add ih.1, ?_⟩
      rw [integral_add (hw v) ih.1, ih.2]
      rfl
  have h1 := ((hw ((τ, j) :: (τ, j) :: (τ, j) :: w)).add ((hw ((τ, j) :: (!τ, j) :: (!τ, j) :: w)).const_mul 3)).const_mul (g.toReal / 2)
  have h2 := integrable_finsetSum Finset.univ fun y _ => (hw ((τ, y) :: w)).const_mul (J j y)
  have k1 := hmap (hsum (dropLetter τ j w)).1.aestronglyMeasurable
  have k2 := hmap (h1.sub h2).aestronglyMeasurable
  simp only [Pi.sub_apply, Pi.add_apply] at k2
  rw [k1, (hsum _).2, k2] at key
  have k3 := integral_sub h1 h2
  simp only [Pi.add_apply] at k3
  rw [k3, integral_const_mul, integral_add (hw _) ((hw _).const_mul _), integral_const_mul, integral_finsetSum _ fun y _ => (hw ((τ, y) :: w)).const_mul (J j y)] at key
  simp only [integral_const_mul] at key
  change _ = g.toReal / 2 * (mean _ _ + 3 * mean _ _) - ∑ y, J j y * mean _ _ at key
  linarith

end Phi44Eps.Proofs.ReplicaWords
