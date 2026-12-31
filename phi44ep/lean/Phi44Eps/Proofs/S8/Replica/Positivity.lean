module

public import Phi44Eps.Proofs.S8.Replica.Words
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Ginibre.Replica
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Two copies of a finite ferromagnet: words and nonnegative functions of `φ₊(o)²`

Paper `paper/phi44eps.tex`, lines 2393–2402: "given the absolute values of `φ₊` and `φ₋`, their signs are two independent ferromagnets. For every function `f ≥ 0` of the absolute values" the mean of a word times `f` is
nonnegative. Here `f` is a function of `φ₊(o)²`; the inequality of Cauchy and Schwarz (lines 2431–2434) needs `f = (φ₊(o)² - t)²`, which is not a polynomial with nonnegative coefficients. The proof is that of
`Proofs/Foundations/Ginibre/Replica.lean`, with `f` in the factor that does not change with the signs; the changes of sign are private there and are repeated here.
-/

public section

open MeasureTheory MvPolynomial
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.ReplicaWords

open Ginibre

variable {X : Type*} [Fintype X]

/-! ### The changes of sign of `φ + ψ` and `φ - ψ` -/

private def siteAction (b c : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  let u := if b = c then v else v.swap
  if b then u else (-u.1, -u.2)

private theorem measurePreserving_siteAction {ν : Measure ℝ} [SigmaFinite ν] (hν : MeasurePreserving (fun t : ℝ => -t) ν ν) (b c : Bool) :
    MeasurePreserving (siteAction b c) (ν.prod ν) (ν.prod ν) := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  have hn : MeasurePreserving (fun v : ℝ × ℝ => (-v.1, -v.2)) (ν.prod ν) (ν.prod ν) := hν.prod hν
  cases b <;> cases c
  · exact hn
  · exact hn.comp hs
  · exact hs
  · exact MeasurePreserving.id _

private def pairAction (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) : (X → ℝ) × (X → ℝ) :=
  (fun x => (siteAction (e (.inl x)) (e (.inr x)) (z.1 x, z.2 x)).1, fun x => (siteAction (e (.inl x)) (e (.inr x)) (z.1 x, z.2 x)).2)

private theorem measurePreserving_pairAction {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hρ : IsEvenSpin ρ) (e : X ⊕ X → Bool) :
    MeasurePreserving (pairAction e) ((Measure.pi ρ).prod (Measure.pi ρ)) ((Measure.pi ρ).prod (Measure.pi ρ)) := by
  let h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ X ρ ρ
  have ht := measurePreserving_pi (fun x : X => (ρ x).prod (ρ x)) (fun x : X => (ρ x).prod (ρ x))
    (fun x => measurePreserving_siteAction ⟨measurable_neg, hρ x⟩ (e (.inl x)) (e (.inr x)))
  exact h.comp (ht.comp h.symm)

omit [Fintype X] in
private theorem coords_pairAction (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) : replicaCoords (pairAction e z) = signAction e (replicaCoords z) := by
  funext j
  rcases j with x | x
  all_goals
    cases h₁ : e (.inl x) <;> cases h₂ : e (.inr x) <;>
      simp [pairAction, siteAction, replicaCoords, signAction, boolSign, h₁, h₂] <;>
      ring

private theorem diagPart_pairAction (J : Matrix X X ℝ) (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) :
    diagPart J (pairAction e z).1 + diagPart J (pairAction e z).2 = diagPart J z.1 + diagPart J z.2 := by
  simp only [diagPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h₁ : e (.inl x) <;> cases h₂ : e (.inr x) <;> simp [pairAction, siteAction, h₁, h₂, add_comm]

/-! ### The product of the laws -/

/-- The law of two copies has a density with respect to the product of the reference measures, up to a factor. -/
private theorem exists_prod_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    (ferroLaw g b J 0).prod (ferroLaw g b J 0) = c • ((ferroRef g b X).prod (ferroRef g b X)).withDensity fun ψ =>
      ENNReal.ofReal (Real.exp (ferroExponent J 0 ψ.1) * Real.exp (ferroExponent J 0 ψ.2)) := by
  have h0 := (ferroPartition_pos hg b J 0).ne'
  have ht := (ferroPartition_lt_top hg b J 0).ne
  have hs : SFinite (ferroRef g b X) := by unfold ferroRef; infer_instance
  refine ⟨(ferroPartition g b J 0)⁻¹ * (ferroPartition g b J 0)⁻¹, mul_ne_zero (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_zero.2 ht),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) (ENNReal.inv_ne_top.2 h0), ?_⟩
  have hs' : SFinite (ferroMeasure g b J 0) := by unfold ferroMeasure; infer_instance
  rw [ferroLaw, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ferroMeasure_eq, prod_withDensity (by fun_prop) (by fun_prop)]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem prod_map_div {T : Type*} (r : T → ℝ) (c : ℝ) (w : List T) : (w.map fun u => r u / c).prod = (w.map r).prod / c ^ w.length := by
  induction w with
  | nil => simp
  | cons u w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ring

/-- The mean of a word times a nonnegative function of `φ₊(o)²` is nonnegative. -/
theorem integral_word_mul_nonneg {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (w : List (Bool × X)) (o : X) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hi : Integrable (fun ψ => word w ψ * f (letter (true, o) ψ ^ 2)) ((ferroLaw g b J 0).prod (ferroLaw g b J 0))) :
    0 ≤ ∫ ψ, word w ψ * f (letter (true, o) ψ ^ 2) ∂(ferroLaw g b J 0).prod (ferroLaw g b J 0) := by
  obtain ⟨c, h0, ht, hc⟩ := exists_prod_ferroLaw hg b J
  rw [hc] at hi ⊢
  rw [integrable_smul_measure h0 ht, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at hi
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine smul_nonneg ENNReal.toReal_nonneg ?_
  let ix : Bool × X → X ⊕ X := fun u => if u.1 then .inl u.2 else .inr u.2
  have hletter (u : Bool × X) (ψ : (X → ℝ) × (X → ℝ)) : letter u ψ = replicaCoords ψ (ix u) / √2 := by
    rcases u with ⟨τ, x⟩
    cases τ <;> simp [letter, ix, replicaCoords, sgn, sub_eq_add_neg]
  let p : MvPolynomial (X ⊕ X) ℝ≥0 := (w.map fun u => MvPolynomial.X (ix u)).prod
  have hword (ψ : (X → ℝ) × (X → ℝ)) : word w ψ = evalPos (replicaCoords ψ) p / √2 ^ w.length := by
    simp only [word, hletter, p, map_list_prod, List.map_map, Function.comp_def, evalPos_X, prod_map_div]
  have he (ψ : (X → ℝ) × (X → ℝ)) : (ENNReal.ofReal (Real.exp (ferroExponent J 0 ψ.1) * Real.exp (ferroExponent J 0 ψ.2))).toReal =
      Real.exp (ferroExponent J 0 ψ.1) * Real.exp (ferroExponent J 0 ψ.2) := ENNReal.toReal_ofReal (by positivity)
  simp only [he] at hi ⊢
  refine integral_nonneg_of_sign_symmetry pairAction (measurePreserving_pairAction (isEvenSpin_singleSpin g b)) replicaCoords
    (fun ψ => Real.exp (diagPart J ψ.1 + diagPart J ψ.2) * f (letter (true, o) ψ ^ 2) / √2 ^ w.length) _ (fun ψ => ?_) p (twoPoly J 0) hi fun e ψ => ?_
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hf _)) (by positivity)
  · have h1 : letter (true, o) (pairAction e ψ) ^ 2 = letter (true, o) ψ ^ 2 := by
      rw [hletter, hletter, coords_pairAction]
      simp only [signAction, div_pow, mul_pow]
      cases e (ix (true, o)) <;> simp [boolSign]
    rw [← Real.exp_add, ferroExponent_add (h := (0 : X → ℝ)) hJ (fun _ => le_rfl), diagPart_pairAction, hword, h1, coords_pairAction, Real.exp_add, smul_eq_mul]
    ring

/-- The mean of a word is nonnegative. -/
theorem mean_ferroLaw_nonneg {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hμ : HasExpMoments (ferroLaw g b J 0)) (w : List (Bool × X)) :
    0 ≤ mean (ferroLaw g b J 0) w := by
  rcases w with _ | ⟨u, w⟩
  · exact integral_nonneg fun ψ => by simp [word_nil]
  have h := integral_word_mul_nonneg hg b hJ (u :: w) u.2 (f := fun _ => 1) (fun _ => zero_le_one) (by simpa using integrable_word hμ (u :: w))
  simpa [mean] using h

end Phi44Eps.Proofs.ReplicaWords
