module

public import YMFlow.M2.Proofs.Polynomials.Decay
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.LatticeSym.PC1
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Poly.PC1
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import YMFlow.Lib.Misc.Misc05

/-!
# Constants uniform in the data

The class fact (the kernels of the data lie in one class of M1 Statement 4.9, library `exists_class`), the row sums
of `Γ^Λ` and `J^Λ`, powers of `log β` against powers of `β`, the coefficient sums of a local polynomial and of its
brackets `f_{[e]}` (library `sum_nrm_bracket_le` at the rate `0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ}

theorem classFact : ClassFact N := fun hc Cj C₂ => YMFlow.Lib.Resolvent.exists_class hc Cj C₂

/-- The row sums of a kernel with exponential decay on a torus. -/
theorem sum_abs_le_of_decay {L : ℕ+} {Γ : Link (Torus L) → Link (Torus L) → ℝ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) (h : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) (e : Link (Torus L)) :
    ∑ e', |Γ e e'| ≤ C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀) := by
  refine (Finset.sum_le_sum fun e' _ => h e e').trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (YMFlow.Lib.LatticeSym.sum_link_le L hc₀ e.1) hC₀

/-- The row sums of `J`. -/
theorem sum_abs_J_le_of_decay {b : ℕ} {Lc Lf : ℕ+} (hb : (Lf : ℕ) = b * Lc)
    {J : Link (Torus Lf) → Link (Torus Lc) → ℝ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (h : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (M2.coarsePosT b Lf f.1) : ℝ))))
    (e : Link (Torus Lf)) :
    ∑ f, |J e f| ≤ C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀) := by
  refine (Finset.sum_le_sum fun f _ => h e f).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (YMFlow.Lib.LatticeSym.sum_coarse_le b hb hc₀ e.1) hC₀

/-- The diagonal of a kernel with exponential decay. -/
theorem abs_le_of_decay {L : ℕ+} {Γ : Link (Torus L) → Link (Torus L) → ℝ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) (e e' : Link (Torus L)) :
    |Γ e e'| ≤ C₀ := by
  have hC₀ : 0 ≤ C₀ := by
    have := (abs_nonneg _).trans (h e e)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine (h e e').trans ?_
  have : Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ pdist e.1 e'.1 := Nat.cast_nonneg _; nlinarith)
  nlinarith

/-- The coefficient sum of a polynomial is at most its locality norm (rate `ν ≥ 0`). -/
theorem ofReal_sum_abs_le_polyLocNorm {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] (pos : X → Pt R)
    (Ys : Finset (Pt R)) {ν : ℝ} (hν : 0 ≤ ν) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ) :
    ENNReal.ofReal (∑ a ∈ Finset.range (D + 1), ∑ s, |P a s|) ≤ M2.polyLocNorm pos Ys ν P := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun s _ => abs_nonneg _]
  refine (ENNReal.sum_le_tsum _).trans' (Finset.sum_le_sum fun a _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => abs_nonneg _]
  refine (ENNReal.sum_le_tsum _).trans' (Finset.sum_le_sum fun s _ => ?_)
  rw [← Real.enorm_eq_ofReal_abs]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν * (M2.posRadius pos Ys fun i => (s i).1 : ℕ))) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  calc ‖P a s‖ₑ = 1 * (‖P a s‖₊ : ℝ≥0∞) := by rw [one_mul]; rfl
    _ ≤ _ := mul_le_mul' h1 le_rfl

/-- The row sums of the slot kernel of `A ↦ ϑA + (1-ϑ)JB`. -/
theorem sum_abs_slotTheta_le {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]
    {J : Fi → Co → ℝ} {RJ : ℝ} (hRJ0 : 0 ≤ RJ) (hRJ : ∀ x, ∑ c, |J x c| ≤ RJ) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (a : Fi ⊕ Co) :
    ∑ b, |slotTheta J ϑ a b| ≤ 1 + RJ := by
  rw [Fintype.sum_sum_type]
  rcases a with x | c'
  · simp only [slotTheta]
    have h1 : ∑ x' : Fi, |if x = x' then ϑ else 0| = ϑ := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [abs_of_nonneg hϑ.1]
    have h2 : ∑ c : Co, |(1 - ϑ) * J x c| = (1 - ϑ) * ∑ c, |J x c| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [abs_mul, abs_of_nonneg (by linarith [hϑ.2])]
    rw [h1, h2]
    nlinarith [hRJ x, hϑ.1, hϑ.2, Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => abs_nonneg (J x c)]
  · simp only [slotTheta, abs_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single c' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true, abs_one]
    linarith

end YMFlow.M2.Proofs.Polynomials
