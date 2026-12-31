module

public import SigmaModel.Proofs.Stable.Cumulants.Sources
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The squarefree coefficient in labelled source perturbations

A separate variable for each label gives the component cumulant in L6547–L6553,
including when different labels select the same spin coordinate.
-/

public section

open Finset MeasureTheory MvPolynomial
open scoped NNReal

namespace SigmaModel.RotorCumulantSources

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {N : ℕ}

private def labelPower {N : ℕ} : Option (Fin N) → Fin N →₀ ℕ
  | none => 0
  | some i => Finsupp.single i 1

private def powers (r : Fin N → Option (Fin N)) : Fin N →₀ ℕ :=
  ∑ j, labelPower (r j)

def squarefree (N : ℕ) : Fin N →₀ ℕ :=
  ∑ i, Finsupp.single i 1

private theorem permutation_of_powers {r : Fin N → Option (Fin N)}
    (hr : powers r = squarefree N) :
    ∃ e : Equiv.Perm (Fin N), ∀ j, r j = some (e j) := by
  classical
  have himage (i : Fin N) : ∃ j, r j = some i := by
    by_contra! h
    have hz (j : Fin N) : labelPower (r j) i = 0 := by
      cases hj : r j with
      | none => rfl
      | some a =>
        have hai : a ≠ i := fun he => h j (he ▸ hj)
        simp [labelPower, hai]
    have hh := congrArg (fun a : Fin N →₀ ℕ => a i) hr
    simp only [powers, squarefree, Finsupp.finsetSum_apply, hz, sum_const_zero,
      Finsupp.single_apply, sum_ite_eq', mem_univ, ite_true] at hh
    omega
  choose s hs using himage
  have hinj : Function.Injective s := fun i j hij => by
    have he := (hs i).symm.trans ((congrArg r hij).trans (hs j))
    exact Option.some.inj he
  let e := Equiv.ofBijective s ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e.symm, fun j => ?_⟩
  have h := hs (e.symm j)
  change r (e (e.symm j)) = _ at h
  simpa only [Equiv.apply_symm_apply] using h

private def valid (g : Fin N → Bool) (r : Fin N → Option (Fin N)) : Prop :=
  ∀ j i, r j = some i → g j = g i

private def assignment (H Y : Fin N → Ω → ℂ) (j : Fin N) :
    Option (Fin N) → Ω → ℂ :=
  fun o => o.elim (H j) Y

open Classical in
def labelPolynomial (μ : Measure Ω) (g : Fin N → Bool) (H Y : Fin N → Ω → ℂ) :
    MvPolynomial (Fin N) ℂ :=
  ∑ r ∈ univ.filter (valid g),
    monomial (powers r) (Bg.jointCumulant μ (fun j => assignment H Y j (r j)))

open Classical in
theorem labelPolynomial_degree (μ : Measure Ω) (g : Fin N → Bool) (H Y : Fin N → Ω → ℂ) :
    (labelPolynomial μ g H Y).totalDegree ≤ N := by
  apply totalDegree_finsetSum_le
  intro r _
  refine (totalDegree_monomial_le _ _).trans ?_
  change (powers r).sum (fun _ k => k) ≤ N
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [powers, Finsupp.finsetSum_apply]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin N, 1 := sum_le_sum fun j _ => by
      cases r j <;> simp [labelPower]
    _ = N := by simp

private theorem eval_powers (z : Fin N → ℂ) (r : Fin N → Option (Fin N)) (c : ℂ) :
    eval z (monomial (powers r) c) = c * ∏ j, (r j).elim 1 z := by
  rw [powers, monomial_sum_index, map_mul, eval_C, map_prod]
  congr 1
  apply prod_congr rfl
  intro j _
  cases r j <;> simp [labelPower, eval_monomial]

theorem labelPolynomial_eval (hlin : Bg.JointCumulantLinearCombination.Stmt.{0,0,0,0})
    [Nonempty (Fin N)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Fin N → Bool) (H Y : Fin N → Ω → ℂ)
    (hH : ∀ j, ∀ p : ℝ≥0, MemLp (H j) p μ) (hY : ∀ j, ∀ p : ℝ≥0, MemLp (Y j) p μ)
    (z : Fin N → ℂ) :
    eval z (labelPolynomial μ g H Y) =
      Bg.jointCumulant μ (fun j x => H j x + ∑ i, if g j = g i then z i * Y i x else 0) := by
  classical
  let a (j : Fin N) (o : Option (Fin N)) : ℂ :=
    o.elim 1 fun i => if g j = g i then z i else 0
  have hmem (j : Fin N) (o : Option (Fin N)) (p : ℝ≥0) :
      MemLp (assignment H Y j o) p μ := by
    cases o with
    | none => exact hH _ _
    | some i => exact hY i _
  have hsum (j : Fin N) (x : Ω) :
      (∑ o, a j o * assignment H Y j o x) =
        H j x + ∑ i, if g j = g i then z i * Y i x else 0 := by
    rw [Fintype.sum_option]
    simp only [a, assignment, Option.elim_none, Option.elim_some, one_mul, ite_mul, zero_mul]
  have he := hlin μ (assignment H Y) a inferInstance hmem
  simp_rw [hsum] at he
  rw [he, labelPolynomial, map_sum, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : valid g r
  · rw [ite_eq_left hr, eval_powers, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    cases hj : r j with
    | none => rfl
    | some i => simp [a, hr j i hj]
  · rw [ite_eq_right hr]
    unfold valid at hr
    push Not at hr
    obtain ⟨j, i, hij, hgi⟩ := hr
    have hz : a j (r j) = 0 := by simp [a, hij, hgi]
    rw [prod_eq_zero (mem_univ j) hz, zero_mul]

theorem norm_cumulant_le_squarefree_coeff (μ : Measure Ω)
    (g : Fin N → Bool) (H Y : Fin N → Ω → ℂ) :
    ‖Bg.jointCumulant μ Y‖ ≤ ‖(labelPolynomial μ g H Y).coeff (squarefree N)‖ := by
  classical
  let s := (univ : Finset (Fin N → Option (Fin N))).filter
    (fun r => valid g r ∧ powers r = squarefree N)
  have hs : s.Nonempty := by
    refine ⟨some, mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩⟩
    intro j i h
    rw [Option.some.inj h]
  have hc : (labelPolynomial μ g H Y).coeff (squarefree N) =
      (s.card : ℂ) * Bg.jointCumulant μ Y := by
    unfold labelPolynomial
    simp only [coeff_sum, coeff_monomial]
    rw [← sum_filter]
    rw [filter_filter]
    change (∑ r ∈ s, _) = _
    rw [sum_congr rfl (g := fun _ => Bg.jointCumulant μ Y)]
    · simp
    · intro r hr
      obtain ⟨e, he⟩ := permutation_of_powers ((mem_filter.mp hr).2.2)
      simp only [he, assignment, Option.elim_some]
      exact jointCumulant_reindex μ Y e
  rw [hc, norm_mul, Complex.norm_natCast]
  conv_lhs => rw [← one_mul ‖Bg.jointCumulant μ Y‖]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.card_pos) (norm_nonneg _)

end

end SigmaModel.RotorCumulantSources
