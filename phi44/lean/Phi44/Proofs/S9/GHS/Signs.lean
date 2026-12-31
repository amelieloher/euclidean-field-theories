module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Sign sums for the quartic GHS inequality

A monomial in independent signs has a nonnegative sum against an exponential
of sign monomials with nonnegative coefficients. Repeated indices are allowed.
-/

namespace Phi44.Proofs.GHS

variable {ι : Type*}

private def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The character of a list of spin indices, with multiplicity. -/
private def signMonomial (s : ι → Bool) (l : List ι) : ℝ :=
  (l.map fun i => sign (s i)).prod

private theorem signMonomial_nil (s : ι → Bool) : signMonomial s [] = 1 := by rw [signMonomial, List.map_nil, List.prod_nil]

private theorem signMonomial_cons (s : ι → Bool) (i : ι) (l : List ι) :
    signMonomial s (i :: l) = (if s i then -1 else 1) * signMonomial s l := by rw [signMonomial, List.map_cons, List.prod_cons]; rfl

private theorem signMonomial_append (s : ι → Bool) (l m : List ι) :
    signMonomial s (l ++ m) = signMonomial s l * signMonomial s m := by
  simp only [signMonomial, List.map_append, List.prod_append]

private theorem signMonomial_xor (s t : ι → Bool) (l : List ι) :
    signMonomial (fun i => (s i).xor (t i)) l = signMonomial s l * signMonomial t l := by
  induction l with
  | nil => simp only [signMonomial_nil, mul_one]
  | cons i l ih =>
    simp only [signMonomial_cons, ih]
    cases s i <;> cases t i <;> simp [Bool.xor]

private theorem signMonomial_eq (s : ι → Bool) (l : List ι) :
    signMonomial s l = 1 ∨ signMonomial s l = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons i l ih =>
    rw [signMonomial_cons]
    rcases ih with hl | hl <;> rw [hl] <;> cases s i <;> simp

private def xorEquiv (t : ι → Bool) : (ι → Bool) ≃ (ι → Bool) :=
  Function.Involutive.toPerm (fun s i => (s i).xor (t i)) (by
    intro s
    funext i
    change ((s i).xor (t i)).xor (t i) = s i
    cases s i <;> cases t i <;> rfl)

private theorem sum_signMonomial_nonneg [Fintype ι] [DecidableEq ι] (l : List ι) :
    0 ≤ ∑ s : ι → Bool, signMonomial s l := by
  by_cases h : ∃ t : ι → Bool, signMonomial t l = -1
  · obtain ⟨t, ht⟩ := h
    let e := xorEquiv t
    have he (s : ι → Bool) : signMonomial (e s) l = -signMonomial s l := by
      change signMonomial (fun i => (s i).xor (t i)) l = _
      rw [signMonomial_xor, ht, mul_neg_one]
    have hz := e.sum_comp (fun s => signMonomial s l)
    simp only [he, Finset.sum_neg_distrib] at hz
    linarith only [hz]
  · exact Finset.sum_nonneg fun s _ => by
      rcases signMonomial_eq s l with hs | hs
      · rw [hs]
        exact zero_le_one
      · exact (h ⟨s, hs⟩).elim

private theorem exp_mul_sign (a b : ℝ) (hb : b = 1 ∨ b = -1) :
    Real.exp (a * b) = Real.cosh a + b * Real.sinh a := by
  rcases hb with rfl | rfl <;> rw [Real.cosh_eq, Real.sinh_eq] <;>
    simp only [mul_one, one_mul, mul_neg_one, neg_one_mul] <;> ring

/-- Ferromagnetic exponential weights have nonnegative sums against all sign monomials. -/
private theorem sum_signMonomial_exp_nonneg [Fintype ι] [DecidableEq ι] {κ : Type*}
    (S : Finset κ) (indices : κ → List ι) (a : κ → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (l : List ι) :
    0 ≤ ∑ s : ι → Bool, signMonomial s l *
      Real.exp (∑ j ∈ S, a j * signMonomial s (indices j)) := by
  classical
  induction S using Finset.induction_on generalizing l with
  | empty => simpa only [Finset.sum_empty, Real.exp_zero, mul_one] using sum_signMonomial_nonneg l
  | insert j S hj ih =>
    have hj₀ := ha j (Finset.mem_insert_self j S)
    have hS (k : κ) (hk : k ∈ S) := ha k (Finset.mem_insert_of_mem hk)
    have hterm (s : ι → Bool) :
        signMonomial s l * Real.exp (∑ k ∈ insert j S, a k * signMonomial s (indices k)) =
        Real.cosh (a j) * (signMonomial s l *
          Real.exp (∑ k ∈ S, a k * signMonomial s (indices k))) +
        Real.sinh (a j) * (signMonomial s (l ++ indices j) *
          Real.exp (∑ k ∈ S, a k * signMonomial s (indices k))) := by
      rw [Finset.sum_insert hj, Real.exp_add, exp_mul_sign _ _ (signMonomial_eq s (indices j)),
        signMonomial_append]
      ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih hS l))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr hj₀) (ih hS (l ++ indices j)))

open MeasureTheory

private def flip (s : ι → Bool) (x : ι → ℝ) (i : ι) : ℝ :=
  if s i then -x i else x i

private theorem flip_involutive (s : ι → Bool) : Function.Involutive (flip s) := by
  intro x
  funext i
  cases h : s i <;> simp [flip, h]

private theorem flip_preserving [Fintype ι] (s : ι → Bool) : MeasurePreserving (flip s) := by
  refine volume_preserving_pi (f := fun i (r : ℝ) => if s i then -r else r) ?_
  intro i
  cases s i
  · exact MeasurePreserving.id volume
  · refine ⟨measurable_neg, ?_⟩
    simpa [neg_one_mul] using
      Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)

private noncomputable def flipEquiv [Fintype ι] (s : ι → Bool) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toEquiv := (flip_involutive s).toPerm _
  measurable_toFun := (flip_preserving s).measurable
  measurable_invFun := (flip_preserving s).measurable

private def monomial (x : ι → ℝ) (l : List ι) : ℝ := (l.map x).prod

private theorem monomial_flip (s : ι → Bool) (x : ι → ℝ) (l : List ι) :
    monomial (flip s x) l = signMonomial s l * monomial x l := by
  induction l with
  | nil => simp only [monomial, List.map_nil, List.prod_nil, signMonomial_nil, mul_one]
  | cons i l ih =>
    simp only [monomial, List.map_cons, List.prod_cons] at ih ⊢
    rw [signMonomial_cons, ih]
    cases h : s i <;> simp [flip, h] <;> ring

/-- With an integrable density invariant under coordinate sign changes apart from
the displayed ferromagnetic interactions, every monomial has nonnegative integral. -/
public theorem integral_monomial_exp_nonneg [Fintype ι] [DecidableEq ι] {κ : Type*}
    (S : Finset κ) (indices : κ → List ι) (a : κ → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (l : List ι) (E : (ι → ℝ) → ℝ)
    (hE : ∀ x, E x = E (fun i => |x i|))
    (hf : Integrable fun x => (l.map x).prod *
      Real.exp (E x + ∑ j ∈ S, a j * ((indices j).map x).prod)) :
    0 ≤ ∫ x, (l.map x).prod * Real.exp (E x + ∑ j ∈ S, a j * ((indices j).map x).prod) := by
  classical
  let f (x : ι → ℝ) := monomial x l *
    Real.exp (E x + ∑ j ∈ S, a j * monomial x (indices j))
  change 0 ≤ ∫ x, f x
  have havg (x : ι → ℝ) : 0 ≤ ∑ s : ι → Bool, f (flip s x) := by
    let y : ι → ℝ := fun i => |x i|
    let t : ι → Bool := fun i => decide (x i < 0)
    have hflip (s : ι → Bool) : flip s x = flip (xorEquiv t s) y := by
      funext i
      change (if s i then -x i else x i) = (if (s i).xor (t i) then -|x i| else |x i|)
      cases h : s i <;> by_cases hi : x i < 0 <;>
        simp [t, hi, abs_of_neg, abs_of_nonneg, le_of_not_gt]
    simp only [hflip, (xorEquiv t).sum_comp (fun s => f (flip s y))]
    have hEy (s : ι → Bool) : E (flip s y) = E y := by
      rw [hE (flip s y)]
      congr 1
      funext i
      cases h : s i <;> simp [flip, h, y]
    have hval (s : ι → Bool) :
        f (flip s y) = (monomial y l * Real.exp (E y)) *
          (signMonomial s l * Real.exp
            (∑ j ∈ S, (a j * monomial y (indices j)) * signMonomial s (indices j))) := by
      simp only [f, monomial_flip, hEy, Real.exp_add]
      have hsum : ∑ j ∈ S, a j * (signMonomial s (indices j) * monomial y (indices j)) =
          ∑ j ∈ S, (a j * monomial y (indices j)) * signMonomial s (indices j) := by
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      ring
    simp only [hval, ← Finset.mul_sum]
    have hn (m : List ι) : 0 ≤ monomial y m := by
      apply List.prod_nonneg
      intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact abs_nonneg _
    exact mul_nonneg (mul_nonneg (hn _) (Real.exp_pos _).le)
      (sum_signMonomial_exp_nonneg S indices _ (fun j hj => mul_nonneg (ha j hj) (hn _)) l)
  have hc (s : ι → Bool) : Integrable fun x => f (flip s x) :=
    ((flip_preserving s).integrable_comp_emb (flipEquiv s).measurableEmbedding).2 hf
  have hs : 0 ≤ ∫ x, ∑ s : ι → Bool, f (flip s x) := integral_nonneg havg
  rw [integral_finsetSum _ (fun s _ => hc s)] at hs
  have he (s : ι → Bool) : (∫ x, f (flip s x)) = ∫ x, f x :=
    (flip_preserving s).integral_comp (flipEquiv s).measurableEmbedding f
  rw [Finset.sum_congr rfl (fun s _ => he s), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hp : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hs hp

end Phi44.Proofs.GHS
