module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second derivatives for Lemma A (P2:L4162–4171 replaced)
Product and square-root rules for real-parameter curves.
-/

public section

namespace SigmaModel.JoinVariationTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second derivative of the inner product of two curves. -/
theorem deriv_inner_second {f g : ℝ → E} {t : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : DifferentiableAt ℝ (deriv f) t) (hg' : DifferentiableAt ℝ (deriv g) t) :
    deriv (deriv (fun s => inner ℝ (f s) (g s))) t =
      inner ℝ (deriv (deriv f) t) (g t) +
      2 * inner ℝ (deriv f t) (deriv g t) +
      inner ℝ (f t) (deriv (deriv g) t) := by
  have h : deriv (fun s => inner ℝ (f s) (g s)) =
      fun s => inner ℝ (f s) (deriv g s) + inner ℝ (deriv f s) (g s) :=
    funext fun s => ((hf s).hasDerivAt.inner ℝ (hg s).hasDerivAt).deriv
  rw [h]
  have h' := (((hf t).hasDerivAt.inner ℝ hg'.hasDerivAt).add
    (hf'.hasDerivAt.inner ℝ (hg t).hasDerivAt)).deriv
  rw [show deriv (fun s => inner ℝ (f s) (deriv g s) +
    inner ℝ (deriv f s) (g s)) t = _ from h']
  ring

/-- Second derivative of a scalar times a vector-valued curve. -/
theorem deriv_smul_second {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ} {g : ℝ → F} {t : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : DifferentiableAt ℝ (deriv f) t) (hg' : DifferentiableAt ℝ (deriv g) t) :
    deriv (deriv (fun s => f s • g s)) t =
      deriv (deriv f) t • g t + (2 * deriv f t) • deriv g t +
      f t • deriv (deriv g) t := by
  have h : deriv (fun s => f s • g s) =
      fun s => f s • deriv g s + deriv f s • g s :=
    funext fun s => ((hf s).hasDerivAt.smul (hg s).hasDerivAt).deriv
  rw [h]
  have h' := (((hf t).hasDerivAt.smul hg'.hasDerivAt).add
    (hf'.hasDerivAt.smul (hg t).hasDerivAt)).deriv
  rw [show deriv (fun s => f s • deriv g s + deriv f s • g s) t = _ from h',
    two_mul, add_smul]
  abel

/-- Second derivative of the positive square root of a real curve. -/
theorem deriv_sqrt_second {f : ℝ → ℝ} {t : ℝ}
    (hf : Differentiable ℝ f) (hf' : DifferentiableAt ℝ (deriv f) t)
    (hp : ∀ s, 0 < f s) :
    deriv (deriv (fun s => Real.sqrt (f s))) t =
      deriv (deriv f) t / (2 * Real.sqrt (f t)) -
      (deriv f t) ^ 2 / (4 * Real.sqrt (f t) ^ 3) := by
  have h : deriv (fun s => Real.sqrt (f s)) =
      fun s => deriv f s / (2 * Real.sqrt (f s)) :=
    funext fun s => ((hf s).hasDerivAt.sqrt (ne_of_gt (hp s))).deriv
  rw [h]
  have hs := (hf t).hasDerivAt.sqrt (ne_of_gt (hp t))
  have hn : Real.sqrt (f t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hp t))
  have h' := (hf'.hasDerivAt.div (hs.const_mul 2) (by positivity)).deriv
  rw [show deriv (fun s => deriv f s / (2 * Real.sqrt (f s))) t = _ from h']
  field_simp
  ring

/-- Radial normalization preserves the velocity of a curve tangent to the unit sphere.
Its acceleration subtracts the radial term determined by the original velocity. -/
theorem normalized_derivatives {r : ℝ → E} {t : ℝ}
    (hr : ContDiff ℝ (↑(⊤ : ℕ∞)) r) (hn : ∀ s, r s ≠ 0)
    (hunit : ‖r t‖ = 1) (htan : inner ℝ (r t) (deriv r t) = 0)
    : let q := fun s => ‖r s‖⁻¹ • r s
      ContDiff ℝ (↑(⊤ : ℕ∞)) q ∧ q t = r t ∧ deriv q t = deriv r t ∧
      deriv (deriv q) t = deriv (deriv r) t -
        (‖deriv r t‖ ^ 2 + inner ℝ (r t) (deriv (deriv r) t)) • r t := by
  intro q
  let n : ℝ → ℝ := fun s => ‖r s‖
  have hnpos (s : ℝ) : 0 < n s := norm_pos_iff.mpr (hn s)
  have hns : ContDiff ℝ (↑(⊤ : ℕ∞)) n := by
    rw [contDiff_iff_contDiffAt]
    exact fun s => hr.contDiffAt.norm ℝ (hn s)
  have hqs : ContDiff ℝ (↑(⊤ : ℕ∞)) q := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (hns.contDiffAt.inv (ne_of_gt (hnpos s))).smul hr.contDiffAt
  have hq0 : q t = r t := by simp [q, hunit]
  have hr1 := (contDiff_infty_iff_deriv.mp hr).1
  have hr2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hr).2).1
  have hn1 := (contDiff_infty_iff_deriv.mp hns).1
  have hn2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hns).2).1
  have hq1 := (contDiff_infty_iff_deriv.mp hqs).1
  have hq2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hqs).2).1
  have he : r = fun s => n s • q s := by
    funext s
    simp [n, q, smul_smul, ne_of_gt (hnpos s) ]
  have hn0 : n t = 1 := hunit
  have hsq : (fun s => n s ^ 2) = fun s => inner ℝ (r s) (r s) := by
    funext s
    exact (real_inner_self_eq_norm_sq (r s)).symm
  have hnd : deriv n t = 0 := by
    have h : deriv (fun s => n s ^ 2) t = _ := ((hn1 t).hasDerivAt.pow 2).deriv
    rw [hsq, ((hr1 t).hasDerivAt.inner ℝ (hr1 t).hasDerivAt).deriv,
      htan, real_inner_comm (r t) (deriv r t), htan, hn0] at h
    norm_num at h
    exact h
  have hqv : deriv q t = deriv r t := by
    have h := ((hn1 t).hasDerivAt.smul (hq1 t).hasDerivAt).deriv
    have h' : deriv r t = n t • deriv q t + deriv n t • q t := by
      rw [he]
      exact h
    simpa [hn0, hnd] using h'.symm
  have hna : deriv (deriv n) t =
      ‖deriv r t‖ ^ 2 + inner ℝ (r t) (deriv (deriv r) t) := by
    have hleft := deriv_smul_second hn1 hn1 (hn2 t) (hn2 t)
    have hright := deriv_inner_second hr1 hr1 (hr2 t) (hr2 t)
    have hsq' : (fun s => n s • n s) = fun s => inner ℝ (r s) (r s) := by
      simpa only [smul_eq_mul, pow_two] using hsq
    rw [hsq', hright, hn0, hnd, real_inner_comm (r t) (deriv (deriv r) t),
      real_inner_self_eq_norm_sq] at hleft
    simp only [smul_eq_mul] at hleft
    linarith
  refine ⟨hqs, hq0, hqv, ?_⟩
  have h := deriv_smul_second hn1 hq1 (hn2 t) (hq2 t)
  rw [← he, hn0, hnd, hna, hq0] at h
  simp only [mul_zero, zero_smul, add_zero, one_smul] at h
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact h.symm

end SigmaModel.JoinVariationTools

