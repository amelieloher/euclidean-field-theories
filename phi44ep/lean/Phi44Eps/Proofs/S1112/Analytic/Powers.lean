module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Phi44Eps.Proofs.Foundations.Hankel.Powers
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Powers of a shift for a positive kernel

Paper `paper/phi44eps.tex`, lines 4117–4141, the part of the proof of Lemma 11.6 that does not use the model. Let `K` be a bounded symmetric kernel on a set `H`, and `σ` a map of `H` into itself with
`K(y,σy') = K(σy,y')`. If the forms of `K(y,y')` and `K(y,σy')` on the functions with finite support are nonnegative, then the shift by `σ` is a contraction between zero and one, and
`j ↦ K(y₀,σ^{2l+j}z₀)` extends to a holomorphic function `F` for `Re w > 0` with `|F(w)|² ≤ K(y₀,σ^{2l}y₀) K(z₀,σ^{2l}z₀)` (`exists_holomorphic_shift`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LatticeAnalytic

variable {H : Type}

/-- The bilinear form `∑ a(y) b(y') K(y,y')` on the functions with finite support. -/
private noncomputable def kernelForm (K : H → H → ℝ) : LinearMap.BilinForm ℝ (H →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun y => Finsupp.linearCombination ℝ (K y)

private theorem kernelForm_single (K : H → H → ℝ) (y y' : H) (r s : ℝ) : kernelForm K (Finsupp.single y r) (Finsupp.single y' s) = r * (s * K y y') := by
  simp [kernelForm, Finsupp.linearCombination_single]

private theorem kernelForm_apply (K : H → H → ℝ) (a b : H →₀ ℝ) : kernelForm K a b = ∑ y ∈ a.support, ∑ y' ∈ b.support, a y * (b y' * K y y') := by
  simp [kernelForm, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, mul_sum]

/-- The shift by `σ`. -/
private noncomputable def shiftMap (σ : H → H) : (H →₀ ℝ) →ₗ[ℝ] (H →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ σ

private theorem shiftMap_pow_single (σ : H → H) (n : ℕ) (y : H) (r : ℝ) : (shiftMap σ ^ n) (Finsupp.single y r) = Finsupp.single (σ^[n] y) r := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply', shiftMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem kernelForm_shift_pow (K : H → H → ℝ) (σ : H → H) (n : ℕ) (a b : H →₀ ℝ) :
    kernelForm K a ((shiftMap σ ^ n) b) = kernelForm (fun y y' => K y (σ^[n] y')) a b := by
  have h : (kernelForm K).compl₂ (shiftMap σ ^ n) = kernelForm fun y y' => K y (σ^[n] y') := by
    refine Finsupp.lhom_ext fun y r => Finsupp.lhom_ext fun y' s => ?_
    rw [LinearMap.compl₂_apply, shiftMap_pow_single, kernelForm_single, kernelForm_single]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

private theorem kernelForm_symm {K : H → H → ℝ} (hK : ∀ y y', K y y' = K y' y) (a b : H →₀ ℝ) : kernelForm K a b = kernelForm K b a := by
  rw [kernelForm_apply, kernelForm_apply, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  rw [hK y' y]
  ring

private theorem iterate_kernel {K : H → H → ℝ} {σ : H → H} (hσ : ∀ y y', K y (σ y') = K (σ y) y') (n : ℕ) (y y' : H) : K y (σ^[n] y') = K (σ^[n] y) y' := by
  induction n generalizing y' with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, hσ, Function.iterate_succ_apply']

private theorem kernelForm_le {K : H → H → ℝ} {M : ℝ} (hM : ∀ y y', |K y y'| ≤ M) (a : H →₀ ℝ) :
    kernelForm K a a ≤ ∑ y ∈ a.support, ∑ y' ∈ a.support, |a y| * (|a y'| * M) := by
  rw [kernelForm_apply]
  refine sum_le_sum fun y _ => sum_le_sum fun y' _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exact hM y y'

/-- **Interpolation of the powers of a shift** (lines 4119–4141). -/
theorem exists_holomorphic_shift (K : H → H → ℝ) (σ : H → H) (M : ℝ) (hsymm : ∀ y y', K y y' = K y' y) (hσ : ∀ y y', K y (σ y') = K (σ y) y')
    (hpos : ∀ (s : Finset H) (a : H → ℝ), 0 ≤ ∑ y ∈ s, ∑ y' ∈ s, a y * (a y' * K y y'))
    (hpos' : ∀ (s : Finset H) (a : H → ℝ), 0 ≤ ∑ y ∈ s, ∑ y' ∈ s, a y * (a y' * K y (σ y'))) (hM : ∀ y y', |K y y'| ≤ M) (l : ℕ) (y₀ z₀ : H) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {w | 0 < w.re} ∧ (∀ j : ℕ, 1 ≤ j → F j = (K y₀ (σ^[2 * l + j] z₀) : ℝ)) ∧
      ∀ w : ℂ, 0 < w.re → ‖F w‖ ^ 2 ≤ K y₀ (σ^[2 * l] y₀) * K z₀ (σ^[2 * l] z₀) := by
  have hadj (n : ℕ) (a b : H →₀ ℝ) : kernelForm K ((shiftMap σ ^ n) a) b = kernelForm K a ((shiftMap σ ^ n) b) := by
    rw [kernelForm_symm hsymm, kernelForm_shift_pow, kernelForm_shift_pow]
    refine (kernelForm_symm (fun y y' => ?_) b a)
    rw [iterate_kernel hσ, hsymm]
  have hone (a b : H →₀ ℝ) : kernelForm K a (shiftMap σ b) = kernelForm (fun y y' => K y (σ y')) a b := by
    simpa using kernelForm_shift_pow K σ 1 a b
  have hval (n m : ℕ) (y z : H) : kernelForm K ((shiftMap σ ^ n) (Finsupp.single y 1)) ((shiftMap σ ^ m) (Finsupp.single z 1)) = K y (σ^[n + m] z) := by
    rw [hadj, ← Module.End.mul_apply, ← pow_add, shiftMap_pow_single, kernelForm_single, one_mul, one_mul]
  obtain ⟨F, h1, h2, h3⟩ := symmetricContractionPowers (H →₀ ℝ) (kernelForm K) (shiftMap σ) (kernelForm_symm hsymm)
    (fun a => by rw [kernelForm_apply]; exact hpos _ _) (fun a b => by simpa using hadj 1 a b) (fun a => by rw [hone, kernelForm_apply]; exact hpos' _ _)
    (fun a => ⟨∑ y ∈ a.support, ∑ y' ∈ a.support, |a y| * (|a y'| * M), fun k => by
      rw [hadj, ← Module.End.mul_apply, ← pow_add, kernelForm_shift_pow]
      exact kernelForm_le (fun y y' => hM _ _) a⟩)
    ((shiftMap σ ^ l) (Finsupp.single y₀ 1)) ((shiftMap σ ^ l) (Finsupp.single z₀ 1))
  refine ⟨F, h1, fun j hj => ?_, fun w hw => ?_⟩
  · rw [h2 j hj, ← Module.End.mul_apply, ← pow_add, hval, show l + (j + l) = 2 * l + j by ring]
  · refine (h3 w hw).trans_eq ?_
    rw [hval, hval, ← two_mul]

end Phi44Eps.Proofs.LatticeAnalytic
