module

public import SigmaModel.Proofs.Drift.OneStep.MixedJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Reading directional derivatives from affine line bounds

L2341–L2348 and L2418. The mixed second derivative estimate uses
the line estimate after an arbitrarily small rescaling of a direction.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_deriv (f : E → ℝ) (x v : E) (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have he : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hf.hasFDerivAt
  have h := hg.comp_hasDerivAt (0 : ℝ) he
  exact h.deriv

theorem line_second_deriv (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  let g (t : ℝ) := x + t • v
  have hg : ContDiffAt ℝ 2 g 0 := by dsimp [g]; fun_prop
  have hg₀ : g 0 = x := by simp [g]
  have hd (t : ℝ) : deriv g t = v := by
    have h : HasDerivAt g v t := by
      simpa only [g, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    exact h.deriv
  have hdd : iteratedDeriv 2 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd, deriv_const]
  have hh : ContDiffAt ℝ 2 f (g 0) := hg₀ ▸ hf
  have h := iteratedDeriv_vcomp_two hh hg
  rw [hg₀, hd, hdd, iteratedFDeriv_two_apply] at h
  change iteratedDeriv 2 (f ∘ g) 0 = _
  rw [h, map_zero, add_zero]

/-- A first derivative and second diagonal bound on all sufficiently
short rays gives the mixed derivative change at the full scale. -/
theorem first_jet_change_of_short_lines (p : Seminorm ℝ E) (f : E → ℝ) (x y v : E)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (hx : p (y - x) ≤ a) (hv : p v ≤ b)
    (hSmooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (y - x)))
    (hShort : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : E, ∃ e : ℝ, 0 < e ∧
      |iteratedDeriv 2 (fun z : ℝ => f (x + t • (y - x) + z • (e • u))) 0| ≤
        C * (p (e • u)) ^ 2) :
    |fderiv ℝ f y v - fderiv ℝ f x v| ≤ 2 * C * a * b := by
  apply first_derivative_change p f x y v hC ha hb hx hv hSmooth
  intro t ht u
  obtain ⟨e, he, hbnd⟩ := hShort t ht u
  rw [line_second_deriv _ _ _ (hSmooth t ht)] at hbnd
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos he, map_smul_eq_mul,
    Real.norm_eq_abs, mul_pow] at hbnd
  have h := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos he)).mp
    (show e ^ 2 * |fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) u u| ≤
      e ^ 2 * (C * p u ^ 2) by nlinarith only [hbnd])
  exact h

end

end SigmaModel.DriftMapOneStepBounds
