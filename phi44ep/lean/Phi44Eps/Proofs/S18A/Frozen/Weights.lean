module

public import Phi44Eps.Defs.S9.Chain
public import Mathlib.MeasureTheory.Function.L2Space
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S18A.Frozen.SquareMeans
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Functions with a Lipschitz weight, and the step of the recursion

Paper `paper/phi44eps.tex`, lines 7750–7768. `HasWeight w F` says `|F(h) - F(h')| ≤ ∑ₓ w(x) |h(x) - h'(x)|` with `w ≥ 0`. If the drift `M` satisfies `|M(h) - M(h')| ≤ A |h - h'|` at every site, for a matrix `A ≥ 0`
with row sums at most `2`, then one step of the recursion maps a function with the weight `w` to one with a weight whose sum is at most `(1+σ) ∑ w`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenDrift

variable {X : Type} [Fintype X]

/-- `|F(h) - F(h')| ≤ ∑ₓ w(x) |h(x) - h'(x)|`, with nonnegative weights. -/
structure HasWeight (w : X → ℝ) (F : (X → ℝ) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  le : ∀ h h' : X → ℝ, |F h - F h'| ≤ ∑ x, w x * |h x - h' x|

/-- The step of the recursion with the drift `-h + M(h)` and the noise with the covariance `S`, as an operator on functions. -/
@[expose] noncomputable def step [DecidableEq X] (M : (X → ℝ) → X → ℝ) (S : Matrix X X ℝ) (σ : ℝ) (F : (X → ℝ) → ℝ) (h : X → ℝ) : ℝ :=
  ∫ z, F (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h + √(1 - Real.exp (-2 * σ)) • z) ∂centredGaussian S

namespace HasWeight

variable {w : X → ℝ} {F : (X → ℝ) → ℝ}

theorem continuous (hF : HasWeight w F) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun h => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Continuous fun h' : X → ℝ => ∑ x, w x * |h' x - h x| := by fun_prop
  have h2 := h1.tendsto h
  simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero] at h2
  exact squeeze_zero (fun _ => dist_nonneg) (fun h' => (Real.dist_eq _ _).trans_le (hF.le h' h)) h2

/-- A function with a weight of fields with second moments has a second moment. -/
theorem memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hF : HasWeight w F) {φ : Ω → X → ℝ} (hφ : ∀ x, MemLp (fun ω => φ ω x) 2 P) : MemLp (fun ω => F (φ ω)) 2 P := by
  have h0 (x : X) : MemLp (fun ω => w x * |φ ω x|) 2 P := (hφ x).abs.const_mul (w x)
  have h0' : MemLp (fun ω => ∑ x, w x * |φ ω x|) 2 P := memLp_finsetSum Finset.univ fun x _ => h0 x
  have h1 : MemLp (fun ω => |F 0| + ∑ x, w x * |φ ω x|) 2 P := (memLp_const |F 0|).add h0'
  have hm : AEStronglyMeasurable φ P := (AEMeasurable.of_eval fun x => (hφ x).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine h1.mono' (hF.continuous.comp_aestronglyMeasurable hm) (ae_of_all _ fun ω => ?_)
  have h2 := hF.le (φ ω) 0
  simp only [Pi.zero_apply, sub_zero] at h2
  rw [Real.norm_eq_abs]
  linarith only [h2, abs_sub_abs_le_abs_sub (F (φ ω)) (F 0)]

variable [DecidableEq X] {M : (X → ℝ) → X → ℝ} {S : Matrix X X ℝ} {A : Matrix X X ℝ}

theorem memLp_gaussian (hF : HasWeight w F) (S : Matrix X X ℝ) (a : X → ℝ) (c : ℝ) : MemLp (fun z => F (a + c • z)) 2 (centredGaussian S) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine hF.memLp fun x => (memLp_const (a x)).add ?_
  exact ((memLp_pi_iff.1 (IsGaussian.memLp_id (centredGaussian S) 2 (by simp))) x).const_mul c

/-- **One step of the recursion** on functions with a weight. -/
theorem step (hF : HasWeight w F) (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y ≤ 2) (hM : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ w' : X → ℝ, HasWeight w' (step M S σ F) ∧ ∑ x, w' x ≤ (1 + σ) * ∑ x, w x := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have he0 : 0 ≤ Real.exp (-σ) := (Real.exp_pos _).le
  have he1 : 0 ≤ 1 - Real.exp (-σ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hσ))
  refine ⟨fun y => Real.exp (-σ) * w y + (1 - Real.exp (-σ)) * ∑ x, w x * A x y, ⟨fun y => ?_, fun h h' => ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg he0 (hF.nonneg y)) (mul_nonneg he1 (Finset.sum_nonneg fun x _ => mul_nonneg (hF.nonneg x) (hA x y)))
  · have hi (h : X → ℝ) := (hF.memLp_gaussian S (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h) (√(1 - Real.exp (-2 * σ)))).integrable one_le_two
    rw [FrozenDrift.step, FrozenDrift.step, ← integral_sub (hi h) (hi h'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := centredGaussian S) (C := ∑ y, (Real.exp (-σ) * w y + (1 - Real.exp (-σ)) * ∑ x, w x * A x y) * |h y - h' y|)
      (ae_of_all _ fun z => ?_)).trans_eq (by rw [probReal_univ, mul_one])
    refine (hF.le _ _).trans ?_
    calc _ ≤ ∑ x, w x * (Real.exp (-σ) * |h x - h' x| + (1 - Real.exp (-σ)) * ∑ y, A x y * |h y - h' y|) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hF.nonneg x)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have e : Real.exp (-σ) * h x + (1 - Real.exp (-σ)) * M h x + √(1 - Real.exp (-2 * σ)) * z x - (Real.exp (-σ) * h' x + (1 - Real.exp (-σ)) * M h' x + √(1 - Real.exp (-2 * σ)) * z x) =
              Real.exp (-σ) * (h x - h' x) + (1 - Real.exp (-σ)) * (M h x - M h' x) := by ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg he0]
          · rw [abs_mul, abs_of_nonneg he1]
            exact mul_le_mul_of_nonneg_left (hM h h' x) he1
      _ = _ := by
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun x _ => by ring
          · simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · have h1 : ∑ y, ∑ x, w x * A x y ≤ 2 * ∑ x, w x := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (hrow x) (hF.nonneg x)
    have h2 : 0 ≤ ∑ x, w x := Finset.sum_nonneg fun x _ => hF.nonneg x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left h1 he1
    have h4 : 1 - Real.exp (-σ) ≤ σ := by linarith only [Real.add_one_le_exp (-σ)]
    have h5 := mul_le_mul_of_nonneg_right h4 h2
    linarith only [h3, h5]

end HasWeight

end Phi44Eps.Proofs.FrozenDrift
