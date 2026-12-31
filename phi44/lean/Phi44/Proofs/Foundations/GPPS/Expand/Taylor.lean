module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute Taylor expansion of a product of finitely many bond exponentials. -/

public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs.GPPSExpand

private theorem hasSum_exp_fin : ∀ {d : ℕ} (a : Fin d → ℝ),
    HasSum (fun n : Fin d → ℕ => ∏ i, a i ^ n i / (n i).factorial)
      (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : Fin d → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖)
      (Real.exp (∑ i, |a i|)) := by
  intro d
  induction d with
  | zero =>
    intro a
    let : Unique (Fin 0 → ℕ) := ⟨⟨fun _ => 0⟩, fun n => funext fun i => i.elim0⟩
    constructor <;> simp
  | succ d ih =>
    intro a
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    have h₀ (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have h₁ : HasSum (fun n : ℕ => ‖a 0 ^ n / (n.factorial : ℝ)‖) (Real.exp |a 0|) := by
      simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        using h₀ |a 0|
    obtain ⟨ht, ht'⟩ := ih (fun i => a i.succ)
    let f (n : ℕ) := a 0 ^ n / (n.factorial : ℝ)
    let k (n : Fin d → ℕ) := ∏ i, a i.succ ^ n i / ((n i).factorial : ℝ)
    have hnormF : Summable (fun n => ‖f n‖) := h₁.summable
    have hnormK : Summable (fun n => ‖k n‖) := ht'.summable
    have hm : HasSum (fun p : ℕ × (Fin d → ℕ) => f p.1 * k p.2)
        (Real.exp (a 0) * Real.exp (∑ i : Fin d, a i.succ)) :=
      (h₀ (a 0)).mul ht (summable_mul_of_summable_norm hnormF hnormK)
    have hp : Summable (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖) :=
      hnormF.mul_of_nonneg (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) hnormK
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hm' : HasSum (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖)
        (Real.exp |a 0| * Real.exp (∑ i : Fin d, |a i.succ|)) :=
      h₁.mul (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) ht' hp
    constructor
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ,
        e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, f, k] using hm
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ,
        e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, norm_mul, f, k] using hm'

/-- The Taylor series on a finite set of bonds, together with the sum of its absolute values. -/
theorem hasSum_exp_bonds {E : Type*} [Fintype E] (a : E → ℝ) :
    HasSum (fun n : E → ℕ => ∏ i, a i ^ n i / (n i).factorial)
      (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : E → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖)
      (Real.exp (∑ i, |a i|)) := by
  let e := (Fintype.equivFin E).symm
  let en := Equiv.piCongrLeft' (fun _ : E => ℕ) e.symm
  obtain ⟨h, hn⟩ := hasSum_exp_fin (a ∘ e)
  constructor
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Function.comp_def, ← e.prod_comp, ← e.sum_comp] using h
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Function.comp_def, ← e.prod_comp, ← e.sum_comp] using hn

/-- Integrating the Taylor expansion with an integrable absolute majorant. -/
theorem hasSum_integral_exp_bonds {X E : Type*} [MeasurableSpace X] [Fintype E]
    {μ : Measure X} {m : X → ℝ} {a : E → X → ℝ} (hm : Measurable m)
    (ha : ∀ i, Measurable (a i))
    (hbound : Integrable (fun x => ‖m x‖ * Real.exp (∑ i, |a i x|)) μ) :
    HasSum (fun n : E → ℕ => ∫ x, m x * ∏ i, a i x ^ n i / (n i).factorial ∂μ)
      (∫ x, m x * Real.exp (∑ i, a i x) ∂μ) := by
  let F (n : E → ℕ) (x : X) := m x * ∏ i, a i x ^ n i / (n i).factorial
  have hs (x : X) := hasSum_exp_bonds (fun i => a i x)
  have hn (x : X) : HasSum (fun n => ‖F n x‖) (‖m x‖ * Real.exp (∑ i, |a i x|)) := by
    simpa only [F, norm_mul] using (hs x).2.mul_left ‖m x‖
  change HasSum (fun n => ∫ x, F n x ∂μ) _
  apply hasSum_integral_of_dominated_convergence (fun n x => ‖F n x‖)
  · intro n
    exact (hm.mul (Finset.measurable_prod _ fun i _ =>
      ((ha i).pow_const _).div_const _)).aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => le_rfl
  · exact Filter.Eventually.of_forall fun x => (hn x).summable
  · simpa only [funext fun x => (hn x).tsum_eq] using hbound
  · exact Filter.Eventually.of_forall fun x => (hs x).1.mul_left (m x)

end Phi44.Proofs.GPPSExpand
