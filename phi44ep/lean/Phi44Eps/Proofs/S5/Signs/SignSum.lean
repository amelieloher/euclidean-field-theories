module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators

/-!
# The Ising model as a finite sum over sign vectors

Paper `paper/phi44eps.tex`, line 749: "If `g = ∞`, then `φ = √b σ` with signs `σ(x) ∈ {-1,1}`, and the quartic term is left out."

For `g = ⊤` the measure `ferroMeasure ⊤ b J h` is the finite sum over the sign vectors `s : X → ℤˣ` of `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩) • δ_φ` with `φ = √b s`
(`ferroMeasure_top`). The partition function, the law and all expectations are finite sums; no function has to be measurable or bounded. The formulas hold for every
real `b`, since the definition of `singleSpin ⊤ b` reads `√b` only.

* `signField b s` is the field `√b s`, `signWeight b J h s` its weight `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)`.
* `ferroMeasure_top`, `ferroPartition_top`, `ferroPartition_top_toReal`, `ferroLaw_top`, `isProbabilityMeasure_ferroLaw_top`.
* `integral_ferroMeasure_top`, `partition_mul_ferroExpect_top` (`Z E[F] = ∑ F w`), `ferroExpect_top` (`E[F] = ∑ F w / ∑ w`), and `integrable_ferroLaw_top`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Signs

variable {X : Type*}

/-- The field `φ = √b s` of a sign vector `s`. -/
def signField (b : ℝ) (s : X → ℤˣ) : X → ℝ := fun x => √b * ((s x : ℤ) : ℝ)

theorem signField_apply (b : ℝ) (s : X → ℤˣ) (x : X) : signField b s x = √b * ((s x : ℤ) : ℝ) := rfl

theorem signField_one_apply (s : X → ℤˣ) (x : X) : signField 1 s x = ((s x : ℤ) : ℝ) := by
  rw [signField_apply, Real.sqrt_one, one_mul]

/-- The square of a sign is one. -/
theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `φ(x)² = b` (line 756). -/
theorem signField_mul_self {b : ℝ} (hb : 0 ≤ b) (s : X → ℤˣ) (x : X) : signField b s x * signField b s x = b := by
  rw [signField_apply, mul_mul_mul_comm, Real.mul_self_sqrt hb, sign_mul_self, mul_one]

/-- A sum over one sign. -/
theorem sum_sign {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) : ∑ u, f u = f 1 + f (-1) := by
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]

theorem singleSpin_top_eq_sum (b : ℝ) : singleSpin ⊤ b = ∑ u : ℤˣ, Measure.dirac (√b * ((u : ℤ) : ℝ)) := by
  rw [singleSpin_top, sum_sign]
  simp

variable [Fintype X]

/-- The product of the single-spin measures is the sum of the unit masses at the fields `√b s`. -/
theorem pi_singleSpin_top [DecidableEq X] (b : ℝ) :
    (Measure.pi fun _ : X => singleSpin ⊤ b) = ∑ s : X → ℤˣ, Measure.dirac (signField b s) := by
  refine Measure.pi_eq fun t ht => ?_
  simp only [singleSpin_top_eq_sum, Measure.finsetSum_apply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
  simp only [Measure.dirac_apply' _ (ht _)]
  by_cases h : signField b s ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    refine (Finset.prod_eq_one fun x _ => ?_).symm
    exact Set.indicator_of_mem (h x (Set.mem_univ x)) _
  · rw [Set.indicator_of_notMem h]
    obtain ⟨x, hx⟩ : ∃ x, signField b s x ∉ t x := by
      by_contra hc
      exact h fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (Set.indicator_of_notMem hx _)).symm

/-- The weight `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` of the field `φ = √b s`. -/
def signWeight (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (s : X → ℤˣ) : ℝ := Real.exp (ferroExponent J h (signField b s))

theorem signWeight_pos (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (s : X → ℤˣ) : 0 < signWeight b J h s := Real.exp_pos _

/-- **The Ising model is a finite sum over sign vectors** (line 749). -/
theorem ferroMeasure_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroMeasure ⊤ b J h =
      ∑ s : X → ℤˣ, ENNReal.ofReal (Real.exp (ferroExponent J h (signField b s))) • Measure.dirac (signField b s) := by
  rw [ferroMeasure, pi_singleSpin_top, ← Measure.sum_fintype, withDensity_sum, Measure.sum_fintype]
  exact Finset.sum_congr rfl fun s _ => dirac_withDensity _ _

theorem ferroPartition_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroPartition ⊤ b J h = ENNReal.ofReal (∑ s : X → ℤˣ, signWeight b J h s) := by
  rw [ferroPartition, ferroMeasure_top, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg fun s _ => (signWeight_pos b J h s).le]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, signWeight]

theorem sum_signWeight_pos [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : 0 < ∑ s : X → ℤˣ, signWeight b J h s :=
  Finset.sum_pos (fun s _ => signWeight_pos b J h s) Finset.univ_nonempty

/-- The partition function of the Ising model is the sum of the weights of the sign vectors. -/
theorem ferroPartition_top_toReal [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroPartition ⊤ b J h).toReal = ∑ s : X → ℤˣ, signWeight b J h s := by
  rw [ferroPartition_top, ENNReal.toReal_ofReal (sum_signWeight_pos b J h).le]

theorem ferroPartition_top_ne_zero (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroPartition ⊤ b J h ≠ 0 := by
  classical
  rw [ferroPartition_top]
  exact (ENNReal.ofReal_pos.2 (sum_signWeight_pos b J h)).ne'

theorem ferroPartition_top_ne_top (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroPartition ⊤ b J h ≠ ⊤ := by
  classical
  rw [ferroPartition_top]
  exact ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_ferroLaw_top (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : IsProbabilityMeasure (ferroLaw ⊤ b J h) :=
  ferroLaw_isProbabilityMeasure (ferroPartition_top_ne_zero b J h) (ferroPartition_top_ne_top b J h)

/-- The law of the Ising model gives the sign vector `s` the probability `w(s) / ∑ w`. -/
theorem ferroLaw_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw ⊤ b J h =
      ∑ s : X → ℤˣ, ENNReal.ofReal (signWeight b J h s / ∑ t : X → ℤˣ, signWeight b J h t) • Measure.dirac (signField b s) := by
  rw [ferroLaw, ferroMeasure_top, ferroPartition_top, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, ENNReal.ofReal_div_of_pos (sum_signWeight_pos b J h), ENNReal.div_eq_inv_mul, signWeight]

/-- Every real function is integrable with respect to the Ising model. -/
theorem integrable_ferroMeasure_top (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) : Integrable F (ferroMeasure ⊤ b J h) := by
  classical
  rw [ferroMeasure_top, integrable_finsetSum_measure]
  exact fun s _ => (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integrable_ferroLaw_top (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) : Integrable F (ferroLaw ⊤ b J h) :=
  (integrable_ferroMeasure_top b J h F).smul_measure (ENNReal.inv_ne_top.2 (ferroPartition_top_ne_zero b J h))

theorem integral_ferroMeasure_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂ferroMeasure ⊤ b J h = ∑ s : X → ℤˣ, signWeight b J h s * F (signField b s) := by
  rw [ferroMeasure_top, integral_finsetSum_measure fun s _ => (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, signWeight]

/-- `E[F] = ∑ w F / ∑ w` in the Ising model. -/
theorem ferroExpect_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ferroExpect ⊤ b J h F = (∑ s : X → ℤˣ, signWeight b J h s * F (signField b s)) / ∑ s : X → ℤˣ, signWeight b J h s := by
  rw [ferroExpect, ferroLaw, integral_smul_measure, integral_ferroMeasure_top, ENNReal.toReal_inv, ferroPartition_top_toReal, smul_eq_mul,
    div_eq_inv_mul]

/-- `Z E[F] = ∑ w F` in the Ising model. -/
theorem partition_mul_ferroExpect_top [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    (ferroPartition ⊤ b J h).toReal * ferroExpect ⊤ b J h F = ∑ s : X → ℤˣ, signWeight b J h s * F (signField b s) := by
  rw [ferroExpect_top, ferroPartition_top_toReal, mul_div_cancel₀ _ (sum_signWeight_pos b J h).ne']

end Phi44Eps.Proofs.Signs
