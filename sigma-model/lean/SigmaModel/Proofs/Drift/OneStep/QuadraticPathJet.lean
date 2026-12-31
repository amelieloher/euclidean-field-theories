module

public import SigmaModel.Proofs.Drift.OneStep.DirectionalLine
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The time jet of a quadratic path in affine coordinates

L2387 and L2406. The first derivative uses the first direction.
The second derivative is the sum of its curvature and twice the
first derivative in the second direction.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadratic_path_jets (x v w : E) :
    let g (t : ℝ) := x + t • v + t^2 • w
    ContDiffAt ℝ 2 g 0 ∧ g 0 = x ∧
      deriv g 0 = v ∧ iteratedDeriv 2 g 0 = (2 : ℝ) • w := by
  intro g
  have hid : ContDiffAt ℝ 2 (fun t : ℝ => t) 0 := contDiffAt_id
  have hS : ContDiffAt ℝ 2 g 0 :=
    (contDiffAt_const.add (hid.smul contDiffAt_const)).add ((hid.pow 2).smul contDiffAt_const)
  have h₀ : g 0 = x := by simp [g]
  have hd (t : ℝ) : HasDerivAt g (v + (2*t) • w) t := by
    have h : HasDerivAt ((fun _ : ℝ => x) + (fun t : ℝ => t • v) + fun t : ℝ => t^2 • w)
        (0 + (1 : ℝ) • v + ((2 : ℝ) * t^(2-1 : ℕ)) • w) t :=
      HasDerivAt.add (HasDerivAt.add (hasDerivAt_const t x) ((hasDerivAt_id t).smul_const v))
        ((hasDerivAt_pow 2 t).smul_const w)
    change HasDerivAt ((fun _ : ℝ => x) + (fun t : ℝ => t • v) + fun t : ℝ => t^2 • w)
      (v + (2*t) • w) t
    simpa only [zero_add, one_smul, Nat.reduceSub, pow_one] using h
  have h₁ : deriv g 0 = v := (hd 0).deriv.trans (by simp)
  have hd' : deriv g = fun t => v + (2*t) • w := funext fun t => (hd t).deriv
  have h₂ : iteratedDeriv 2 g 0 = (2 : ℝ) • w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have he := congrArg (fun f : ℝ → E => deriv f 0) hd'
    refine he.trans ?_
    have h : HasDerivAt ((fun _ : ℝ => v) + fun t : ℝ => (2*t) • w)
        (0 + ((2 : ℝ)*1) • w) 0 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) v)
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const w)
    change deriv ((fun _ : ℝ => v) + fun t : ℝ => (2*t) • w) 0 = _
    exact h.deriv.trans (by simp)
  exact ⟨hS, h₀, h₁, h₂⟩

theorem quadratic_path_first (f : E → ℝ) (x v w : E) (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun t : ℝ => f (x + t • v + t^2 • w)) 0 =
      deriv (fun t : ℝ => f (x + t • v)) 0 := by
  let g (t : ℝ) := x + t • v + t^2 • w
  obtain ⟨hS, h₀, h₁, _⟩ := quadratic_path_jets x v w
  change g 0 = x at h₀
  have hf' : DifferentiableAt ℝ f (g 0) := h₀ ▸ hf.differentiableAt (by decide)
  have h := hf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hS.differentiableAt (by decide)).hasDerivAt
  rw [h₁, h₀] at h
  exact h.deriv.trans (line_deriv _ _ _ (hf.differentiableAt (by decide))).symm

theorem quadratic_path_second (f : E → ℝ) (x v w : E) (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v + t^2 • w)) 0 =
      iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 +
      2 * deriv (fun t : ℝ => f (x + t • w)) 0 := by
  let g (t : ℝ) := x + t • v + t^2 • w
  obtain ⟨hS, h₀, h₁, h₂⟩ := quadratic_path_jets x v w
  change g 0 = x at h₀
  have hf' : ContDiffAt ℝ 2 f (g 0) := h₀ ▸ hf
  have h := iteratedDeriv_vcomp_two hf' hS
  rw [h₀, h₁, h₂, iteratedFDeriv_two_apply] at h
  rw [line_second_deriv _ _ _ hf, line_deriv _ _ _ (hf.differentiableAt (by decide))]
  change iteratedDeriv 2 (f ∘ g) 0 = _
  simpa only [Fin.isValue, map_smul, smul_eq_mul] using h

end

end SigmaModel.DriftMapOneStepBounds
