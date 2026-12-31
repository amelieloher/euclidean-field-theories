module

public import Phi44.Proofs.Foundations.GPPS.Limit.SpinEnvelope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic

/-! # Finite sums and products of spin monomials -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public noncomputable def spinMonomial (xs : List Site) (φ : Field) : ℝ :=
  (xs.map φ).prod

@[expose] public noncomputable def spinPolynomials : Submodule ℝ (Field → ℝ) :=
  Submodule.span ℝ (Set.range spinMonomial)

public theorem spinMonomial_mem (xs : List Site) : spinMonomial xs ∈ spinPolynomials :=
  Submodule.subset_span (Set.mem_range_self xs)

private theorem monomial_fin (xs : List Site) (φ : Field) :
    spinMonomial xs φ = ∏ i : Fin xs.length, φ (xs.get i) := by
  rw [← List.prod_ofFn]
  unfold spinMonomial
  congr 1
  exact (List.ofFn_getElem_eq_map xs φ).symm

private theorem monomial_mul (xs ys : List Site) :
    (fun φ => spinMonomial xs φ * spinMonomial ys φ) = spinMonomial (xs ++ ys) := by
  funext φ
  simp [spinMonomial]

public theorem spinPolynomial_one : (1 : Field → ℝ) ∈ spinPolynomials :=
  spinMonomial_mem []

public theorem spinPolynomial_eval (x : Site) : (fun φ : Field => φ x) ∈ spinPolynomials := by
  have h : spinMonomial [x] = fun φ => φ x := by funext φ; simp [spinMonomial]
  rw [← h]
  exact spinMonomial_mem [x]

public theorem spinPolynomial_mul {f h : Field → ℝ} (hf : f ∈ spinPolynomials)
    (hh : h ∈ spinPolynomials) : f * h ∈ spinPolynomials := by
  induction hf, hh using Submodule.span_induction₂ with
  | mem_mem f h hf hh =>
    obtain ⟨xs, rfl⟩ := hf
    obtain ⟨ys, rfl⟩ := hh
    change (fun φ => spinMonomial xs φ * spinMonomial ys φ) ∈ spinPolynomials
    rw [monomial_mul]
    exact spinMonomial_mem (xs ++ ys)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ ih ih' => rw [add_mul]; exact Submodule.add_mem _ ih ih'
  | add_right _ _ _ _ _ _ ih ih' => rw [mul_add]; exact Submodule.add_mem _ ih ih'
  | smul_left _ _ _ _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
  | smul_right _ _ _ _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih

public theorem spinPolynomial_pow {f : Field → ℝ} (hf : f ∈ spinPolynomials) (n : ℕ) :
    f ^ n ∈ spinPolynomials := by
  induction n with
  | zero => simpa only [pow_zero] using spinPolynomial_one
  | succ n ih => rw [pow_succ]; exact spinPolynomial_mul ih hf

public theorem spinMonomial_envelope (xs : List Site) :
    SpinEnvelope xs.toFinset 1 xs.length (spinMonomial xs) := by
  classical
  refine ⟨zero_le_one, Nat.cast_nonneg _, ?_, fun φ => ?_⟩
  · rw [show spinMonomial xs = fun φ => ∏ i : Fin xs.length, φ (xs.get i) from funext (monomial_fin xs)]
    fun_prop
  rw [monomial_fin, Finset.abs_prod, one_mul, Real.exp_nat_mul]
  rw [← show (∏ _ : Fin xs.length, Real.exp (spinSquares xs.toFinset φ)) =
    Real.exp (spinSquares xs.toFinset φ) ^ xs.length by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    abs_spin_le_envelope (List.mem_toFinset.mpr (List.get_mem xs i)) φ)

public theorem spinPolynomial_envelope {f : Field → ℝ} (hf : f ∈ spinPolynomials) :
    ∃ V B C, SpinEnvelope V B C f := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨xs, rfl⟩ := hf
    exact ⟨_, _, _, spinMonomial_envelope xs⟩
  | zero =>
    exact ⟨∅, 0, 0, le_rfl, le_rfl, measurable_const, by simp⟩
  | add f h _ _ h₁ h₂ =>
    obtain ⟨V, B, C, hF⟩ := h₁
    obtain ⟨W, b, c, hH⟩ := h₂
    refine ⟨V ∪ W, B + b, max C c, add_nonneg hF.1 hH.1,
      hF.2.1.trans (le_max_left _ _), hF.2.2.1.add hH.2.2.1, fun φ => ?_⟩
    rw [add_mul]
    refine (abs_add_le (f φ) (h φ)).trans (add_le_add (hF.2.2.2 φ |>.trans ?_) (hH.2.2.2 φ |>.trans ?_))
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_left _ _) (spinSquares_mono Finset.subset_union_left φ)
          (spinSquares_nonneg _ _) (hF.2.1.trans (le_max_left _ _)))) hF.1
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_right _ _) (spinSquares_mono Finset.subset_union_right φ)
          (spinSquares_nonneg _ _) (hH.2.1.trans (le_max_right _ _)))) hH.1
  | smul k f _ hF =>
    obtain ⟨V, B, C, h⟩ := hF
    refine ⟨V, |k| * B, C, mul_nonneg (abs_nonneg _) h.1, h.2.1,
      measurable_const.mul h.2.2.1, fun φ => ?_⟩
    change |k * f φ| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 φ) (abs_nonneg _)

public theorem free_polynomial_shift (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {f : Field → ℝ} (h : f ∈ spinPolynomials) (a : Site) :
    (∫ φ, f (shiftField a φ) ∂freeState g lam) = ∫ φ, f φ ∂freeState g lam := by
  have int {f : Field → ℝ} (h : f ∈ spinPolynomials) :
      Integrable f (freeState g lam) ∧ Integrable (f ∘ shiftField a) (freeState g lam) := by
    obtain ⟨_, _, _, hE⟩ := spinPolynomial_envelope h
    exact ⟨hE.integrable hm hf hg lam, (hE.shift a).integrable hm hf hg lam⟩
  induction h using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨xs, rfl⟩ := hf'
    simp only [monomial_fin]
    exact free_monomial_shift hm hGG hf hg lam xs.get a
  | zero => simp
  | add f h hF hH ih ih' =>
    change (∫ φ, f (shiftField a φ) + h (shiftField a φ) ∂freeState g lam) =
      ∫ φ, f φ + h φ ∂freeState g lam
    have hI := integral_add (int hF).2 (int hH).2
    simp only [Function.comp_apply] at hI
    rw [hI, integral_add (int hF).1 (int hH).1, ih, ih']
  | smul k f _ ih =>
    change (∫ φ, k * f (shiftField a φ) ∂freeState g lam) = ∫ φ, k * f φ ∂freeState g lam
    simp only [integral_const_mul, ih]

end Phi44.Proofs.GPPSLimit
