module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring

/-!
# Cumulant algebra for the fifth-order estimates

Multilinearity is used after exponential integrability has supplied
all the moments, as required in the expansions of Steps 2 and 6.
-/

open Filter MeasureTheory Finset
open scoped NNReal ENNReal

namespace Phi44.Proofs

variable {X : Type} [Fintype X]

/-- An exponentially growing factor has every finite moment under a law
with all exponential moments of the field norm. -/
public theorem ordFive_memLp {μ : Measure (X → ℝ)}
    (hμ : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) (p : ℝ≥0) : MemLp F p μ := by
  obtain ⟨hc, C, a, hC⟩ := hF
  have hC₀ : 0 ≤ C := by simpa using (abs_nonneg (F 0)).trans (hC 0)
  by_cases hp : p = 0
  · simpa only [hp, ENNReal.coe_zero, memLp_zero_iff_aestronglyMeasurable] using hc.aestronglyMeasurable
  · have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
    refine (integrable_norm_rpow_iff hc.aestronglyMeasurable hp' ENNReal.coe_ne_top).mp ?_
    have hI := (hμ ((p : ℝ) * a)).const_mul (C ^ (p : ℝ))
    apply hI.mono' (hc.norm.rpow_const (fun _ => Or.inr ENNReal.toReal_nonneg)).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    simp only [ENNReal.coe_toReal, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ (C * Real.exp (a * ‖x‖)) ^ (p : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hC x) p.coe_nonneg
      _ = _ := by
        rw [Real.mul_rpow hC₀ (Real.exp_nonneg _), ← Real.exp_mul]
        congr 2
        ring

section Linear

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (hlin : JointCumulant.multilinear.Stmt)

include hlin

/-- Linearity in the first factor, in the `Fin.cons` ordering of the
parameter derivative rule. -/
public theorem ordFive_cumulant_cons_add {l : ℕ} (F : Fin l → Ω → ℝ)
    (A B : Ω → ℝ) (a : ℝ)
    (hm : ∀ i, ∀ p : ℝ≥0, MemLp (F i) p μ) (hA : ∀ p : ℝ≥0, MemLp A p μ)
    (hB : ∀ p : ℝ≥0, MemLp B p μ) :
    jointCumulant μ (Fin.cons (fun x => a * A x + B x) F) =
      a * jointCumulant μ (Fin.cons A F) + jointCumulant μ (Fin.cons B F) := by
  have hup (C : Ω → ℝ) : Function.update (Fin.cons A F : Fin (l + 1) → Ω → ℝ) 0 C = Fin.cons C F := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ, Fin.cons_succ]
  have hmem (i : Fin (l + 1)) (p : ℝ≥0) : MemLp ((Fin.cons A F : Fin (l + 1) → Ω → ℝ) i) p μ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hA p
    · simpa only [Fin.cons_succ] using hm j p
  simpa only [hup] using hlin Ω μ (l + 1) (Fin.cons A F) 0 A B a hmem hA hB

/-- Finite linear combinations in any one factor can be expanded inside
the cumulant. -/
public theorem ordFive_cumulant_update_sum {ι : Type} {l : ℕ} (F : Fin l → Ω → ℝ)
    (j : Fin l) (A : Finset ι) (G : ι → Ω → ℝ) (c : ι → ℝ)
    (hF : ∀ i, ∀ p : ℝ≥0, MemLp (F i) p μ)
    (hG : ∀ i, ∀ p : ℝ≥0, MemLp (G i) p μ) :
    jointCumulant μ (Function.update F j fun x => ∑ i ∈ A, c i * G i x) =
      ∑ i ∈ A, c i * jointCumulant μ (Function.update F j (G i)) := by
  classical
  have hSum (P : Finset ι) (p : ℝ≥0) : MemLp (fun x => ∑ i ∈ P, c i * G i x) p μ := by
    induction P using Finset.induction_on with
    | empty => simpa only [sum_empty] using (memLp_const (μ := μ) (p := (p : ℝ≥0∞)) (0 : ℝ))
    | insert i P hi ih =>
      have h := ((hG i p).const_mul (c i)).add ih
      have he : ((fun x => c i * G i x) + fun x => ∑ j ∈ P, c j * G j x) =
          fun x => ∑ j ∈ insert i P, c j * G j x := by
        funext x
        rw [Pi.add_apply, sum_insert hi]
      rwa [he] at h
  induction A using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have h := hlin Ω μ l F j (fun _ => 0) (fun _ => 0) 1 hF
      (fun p => memLp_const (μ := μ) (p := (p : ℝ≥0∞)) (0 : ℝ))
      (fun p => memLp_const (μ := μ) (p := (p : ℝ≥0∞)) (0 : ℝ))
    simp only [mul_zero, add_zero, one_mul] at h
    linarith
  | insert i P hi ih =>
    simp only [sum_insert hi]
    rw [hlin Ω μ l F j (G i) (fun x => ∑ t ∈ P, c t * G t x) (c i) hF (hG i) (hSum P), ih]

end Linear

end Phi44.Proofs
