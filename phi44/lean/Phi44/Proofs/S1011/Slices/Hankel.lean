module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Pointwise Hankel algebra

The real nonnegative Hankel forms force their coefficients to be real and
even. Rational real and imaginary parts suffice to test the complex forms.
-/

open Filter
open scoped ComplexConjugate Matrix

namespace Phi44.Proofs.Poisson

theorem form_re_im {M : ℕ} (K : Fin M → Fin M → ℂ) (x : Fin M → ℝ) :
    (∑ j : Fin M, ∑ l : Fin M, conj ((x j : ℂ)) * (x l : ℂ) * K j l).re =
        x ⬝ᵥ (Matrix.of (fun j l => (K j l).re) *ᵥ x) ∧
      (∑ j : Fin M, ∑ l : Fin M, conj ((x j : ℂ)) * (x l : ℂ) * K j l).im =
        x ⬝ᵥ (Matrix.of (fun j l => (K j l).im) *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum,
    Complex.im_sum, Complex.conj_ofReal]
  constructor
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- The quadratic form at `e_a + e_b`. -/
theorem form_two {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (a b : Fin M) :
    (Pi.single a 1 + Pi.single b 1 : Fin M → ℝ) ⬝ᵥ (A *ᵥ (Pi.single a 1 + Pi.single b 1)) =
      A a a + A a b + A b a + A b b := by
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
    single_one_dotProduct, Matrix.col_apply]
  ring

theorem form_one {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (a : Fin M) :
    (Pi.single a 1 : Fin M → ℝ) ⬝ᵥ (A *ᵥ Pi.single a 1) = A a a := by
  simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

/-- A Hankel quadratic form that vanishes identically has vanishing symbol. -/
theorem hankel_zero (b : ℕ → ℝ)
    (hb : ∀ (M : ℕ) (x : Fin M → ℝ),
      x ⬝ᵥ (Matrix.of (fun i j : Fin M => b ((i : ℕ) + j)) *ᵥ x) = 0) (n : ℕ) : b n = 0 := by
  have h1 := hb (n + 1) (Pi.single 0 1 + Pi.single (Fin.last n) 1)
  have h2 := hb (n + 1) (Pi.single 0 1)
  have h3 := hb (n + 1) (Pi.single (Fin.last n) 1)
  rw [form_two] at h1
  rw [form_one] at h2 h3
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_last, zero_add, add_zero] at h1 h2 h3
  linarith

theorem hankel_isHermitian {M : ℕ} (f : ℕ → ℝ) :
    (Matrix.of fun i j : Fin M => f ((i : ℕ) + j)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

/-- The unshifted Hankel algebra: real nonnegative forms give real, even coefficients and
positive semidefinite Hankel matrices. -/
public theorem hankel_of_forms (c : ℤ → ℂ) (hconj : ∀ n, c (-n) = conj (c n))
    (hform : ∀ (M : ℕ) (x : Fin M → ℝ),
      (∑ j : Fin M, ∑ l : Fin M, conj ((x j : ℂ)) * (x l : ℂ) *
        c (-((((j : ℕ) : ℤ)) + ((l : ℕ) : ℤ)))).im = 0 ∧
      0 ≤ (∑ j : Fin M, ∑ l : Fin M, conj ((x j : ℂ)) * (x l : ℂ) *
        c (-((((j : ℕ) : ℤ)) + ((l : ℕ) : ℤ)))).re) :
    (∀ l : ℤ, (c l).im = 0) ∧ (∀ l : ℤ, c (-l) = c l) ∧
      (∀ M : ℕ, (Matrix.of fun i j : Fin M => (c (((i : ℕ) + j : ℕ) : ℤ)).re).PosSemidef) := by
  have hsplit (M : ℕ) (x : Fin M → ℝ) :
      x ⬝ᵥ (Matrix.of (fun i j : Fin M => (c (-(((i : ℕ) + j : ℕ) : ℤ))).im) *ᵥ x) = 0 ∧
      0 ≤ x ⬝ᵥ (Matrix.of (fun i j : Fin M => (c (-(((i : ℕ) + j : ℕ) : ℤ))).re) *ᵥ x) := by
    have h := hform M x
    obtain ⟨hre, him⟩ := form_re_im
      (fun j l : Fin M => c (-((((j : ℕ) : ℤ)) + ((l : ℕ) : ℤ)))) x
    rw [hre, him] at h
    push_cast
    exact h
  have himneg : ∀ n : ℕ, (c (-(n : ℤ))).im = 0 := fun n =>
    hankel_zero (fun n => (c (-(n : ℤ))).im) (fun M x => (hsplit M x).1) n
  have hpos : ∀ n : ℕ, c (n : ℤ) = c (-(n : ℤ)) := by
    intro n
    have h := hconj (n : ℤ)
    have h0 : (c (n : ℤ)).im = 0 := by
      have := himneg n
      rw [h, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · rw [h, Complex.conj_re]
    · rw [h, Complex.conj_im, h0, neg_zero]
  have hre : ∀ l : ℤ, (c l).im = 0 := by
    intro l
    rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
    · rw [hpos]; exact himneg n
    · exact himneg n
  have heven : ∀ l : ℤ, c (-l) = c l := by
    intro l
    rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
    · exact (hpos n).symm
    · rw [neg_neg]; exact hpos n
  refine ⟨hre, heven, fun M => ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hankel_isHermitian (fun n => (c (n : ℤ)).re)) fun x => ?_
  have h := (hsplit M x).2
  convert h using 4
  funext i j
  rw [← hpos]

/-- Rational complex weights suffice. -/
public theorem forms_of_rational {M : ℕ} (K : Fin M → Fin M → ℂ)
    (h : ∀ q : Fin M → ℚ × ℚ,
      (∑ j : Fin M, ∑ l : Fin M, conj ((((q j).1 : ℝ) : ℂ) + (((q j).2 : ℝ) : ℂ) * Complex.I) *
        ((((q l).1 : ℝ) : ℂ) + (((q l).2 : ℝ) : ℂ) * Complex.I) * K j l).im = 0 ∧
      0 ≤ (∑ j : Fin M, ∑ l : Fin M, conj ((((q j).1 : ℝ) : ℂ) + (((q j).2 : ℝ) : ℂ) * Complex.I) *
        ((((q l).1 : ℝ) : ℂ) + (((q l).2 : ℝ) : ℂ) * Complex.I) * K j l).re)
    (x : Fin M → ℂ) :
    (∑ j : Fin M, ∑ l : Fin M, conj (x j) * x l * K j l).im = 0 ∧
      0 ≤ (∑ j : Fin M, ∑ l : Fin M, conj (x j) * x l * K j l).re := by
  have hg : DenseRange (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    Function.Surjective.denseRange fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hc1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hcomp : DenseRange (fun q : ℚ × ℚ => (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I)) :=
    hg.comp hc1 (by fun_prop)
  have hd : DenseRange (Pi.map fun _ : Fin M =>
      fun q : ℚ × ℚ => (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I)) :=
    DenseRange.piMap fun _ => hcomp
  have hcont : Continuous fun x : Fin M → ℂ =>
      ∑ j : Fin M, ∑ l : Fin M, conj (x j) * x l * K j l := by
    fun_prop
  refine hd.induction_on (p := fun x : Fin M → ℂ =>
    (∑ j : Fin M, ∑ l : Fin M, conj (x j) * x l * K j l).im = 0 ∧
      0 ≤ (∑ j : Fin M, ∑ l : Fin M, conj (x j) * x l * K j l).re) x ?_ h
  exact (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hcont))


/-- After reality and evenness have been established from the unshifted forms,
the shifted inequality gives a positive semidefinite shifted Hankel matrix. -/
public theorem shifted_hankel_of_forms (c : ℤ → ℂ) (heven : ∀ l, c (-l) = c l)
    (hform : ∀ (M : ℕ) (x : Fin M → ℝ),
      0 ≤ (∑ j : Fin M, ∑ l : Fin M, conj ((x j : ℂ)) * (x l : ℂ) *
        c (-((((j : ℕ) : ℤ)) + ((l : ℕ) : ℤ) + 1))).re) :
    ∀ M : ℕ, (Matrix.of fun i j : Fin M =>
      (c (((i : ℕ) + j + 1 : ℕ) : ℤ)).re).PosSemidef := by
  intro M
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hankel_isHermitian (fun n => (c ((n + 1 : ℕ) : ℤ)).re)) fun x => ?_
  have h := hform M x
  simp_rw [heven] at h
  have hre := (form_re_im (fun j l : Fin M =>
    c ((((j : ℕ) : ℤ)) + ((l : ℕ) : ℤ) + 1)) x).1
  rw [hre] at h
  push_cast
  exact h

end Phi44.Proofs.Poisson
