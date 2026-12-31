module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Jets for `JoinContVariation` (A5, P2:L4162–4171 replaced)

The derivative of a radially normalized curve, and the second order time jet of the squared
norm of that derivative for a quadratic family of positions and velocities.
-/

public section

namespace SigmaModel.JoinContVariationJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the radial normalization of a curve with nonzero value. -/
theorem exists_hasDerivAt_normalize {g : ℝ → E} {s : E} {t : ℝ}
    (hg : HasDerivAt g s t) (h0 : g t ≠ 0) :
    ∃ q : E, HasDerivAt (fun x => ‖g x‖⁻¹ • g x) q t ∧
      ‖q‖ ^ 2 = ‖s‖ ^ 2 / ‖g t‖ ^ 2 - inner ℝ (g t) s ^ 2 / ‖g t‖ ^ 4 := by
  have hn : ‖g t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hnorm : HasDerivAt (fun x => ‖g x‖) (inner ℝ (g t) s / ‖g t‖) t := by
    have h := hg.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    rwa [mul_div_mul_left _ _ two_ne_zero] at h
  refine ⟨_, (hnorm.inv hn).smul hg, ?_⟩
  simp only [Pi.inv_apply]
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (g t) s]
  field_simp
  ring

/-- First and second derivative at zero of a quadratic plus a cubic remainder. -/
theorem jet_of_cubic_remainder {f h : ℝ → ℝ} (a0 a1 a2 : ℝ) (hh : ContDiff ℝ 2 h)
    (hf : ∀ t, f t = a0 + a1 * t + a2 * t ^ 2 + t ^ 3 * h t) :
    deriv f 0 = a1 ∧ deriv (deriv f) 0 = 2 * a2 := by
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hh2 : Differentiable ℝ (deriv h) := by
    have h2 : ContDiff ℝ (1 + 1) h := by rw [one_add_one_eq_two]; exact hh
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable one_ne_zero
  have hd : deriv f = fun t =>
      a1 + a2 * (2 * t) + (3 * t ^ 2 * h t + t ^ 3 * deriv h t) := by
    funext t
    rw [funext hf]
    have h1 := (((hasDerivAt_id t).const_mul a1).const_add a0).add
      ((hasDerivAt_pow 2 t).const_mul a2)
    have h2 := (hasDerivAt_pow 3 t).mul (hh1 t).hasDerivAt
    refine (h1.add h2).deriv.trans ?_
    norm_num
  refine ⟨by rw [hd]; simp, ?_⟩
  rw [hd]
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul a2).const_add a1
  have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul (hh1 0).hasDerivAt
  have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul (hh2 0).hasDerivAt
  refine (h1.add (h2.add h3)).deriv.trans ?_
  norm_num
  ring

/-- Squared norm of the normalized velocity, for a quadratic family of positions `r` and
velocities `s` in the time variable. -/
noncomputable def speedSq (r0 r1 r2 s0 s1 s2 : E) (t : ℝ) : ℝ :=
  ‖s0 + t • s1 + t ^ 2 • s2‖ ^ 2 / ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 2 -
    inner ℝ (r0 + t • r1 + t ^ 2 • r2) (s0 + t • s1 + t ^ 2 • s2) ^ 2 /
      ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 4

theorem speedSq_apply (r0 r1 r2 s0 s1 s2 : E) (t : ℝ) :
    speedSq r0 r1 r2 s0 s1 s2 t =
      ‖s0 + t • s1 + t ^ 2 • s2‖ ^ 2 / ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 2 -
        inner ℝ (r0 + t • r1 + t ^ 2 • r2) (s0 + t • s1 + t ^ 2 • s2) ^ 2 /
          ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 4 :=
  (rfl)

/-- The position family does not vanish when the corrections are tangent. -/
theorem position_ne_zero {r0 r1 r2 : E} (h0 : ‖r0‖ = 1) (h1 : inner ℝ r0 r1 = 0)
    (h2 : inner ℝ r0 r2 = 0) (t : ℝ) : r0 + t • r1 + t ^ 2 • r2 ≠ 0 := by
  intro h
  have h' : inner ℝ r0 (r0 + t • r1 + t ^ 2 • r2) = 1 := by
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2,
      real_inner_self_eq_norm_sq, h0]
    ring
  rw [h, inner_zero_right] at h'
  exact zero_ne_one h'

/-- The time jet at zero of `speedSq`. -/
theorem speedSq_jet {r0 r1 r2 s0 s1 s2 : E} (h0 : ‖r0‖ = 1) (h1 : inner ℝ r0 r1 = 0)
    (h2 : inner ℝ r0 r2 = 0) (ht : inner ℝ r0 s0 = 0)
    (ht' : inner ℝ r0 s1 + inner ℝ r1 s0 = 0) :
    ContDiff ℝ 2 (speedSq r0 r1 r2 s0 s1 s2) ∧
      speedSq r0 r1 r2 s0 s1 s2 0 = ‖s0‖ ^ 2 ∧
      deriv (speedSq r0 r1 r2 s0 s1 s2) 0 = 2 * inner ℝ s0 s1 ∧
      deriv (deriv (speedSq r0 r1 r2 s0 s1 s2)) 0 =
        2 * (‖s1‖ ^ 2 + 2 * inner ℝ s0 s2 - ‖s0‖ ^ 2 * ‖r1‖ ^ 2) := by
  let n0 := ‖s0‖ ^ 2
  let n1 := 2 * inner ℝ s0 s1
  let n2 := ‖s1‖ ^ 2 + 2 * inner ℝ s0 s2
  let n3 := 2 * inner ℝ s1 s2
  let n4 := ‖s2‖ ^ 2
  let m2 := ‖r1‖ ^ 2
  let m3 := 2 * inner ℝ r1 r2
  let m4 := ‖r2‖ ^ 2
  let M : ℝ → ℝ := fun t => 1 + m2 * t ^ 2 + m3 * t ^ 3 + m4 * t ^ 4
  let N : ℝ → ℝ := fun t => n0 + n1 * t + n2 * t ^ 2 + n3 * t ^ 3 + n4 * t ^ 4
  let Q : ℝ → ℝ := fun t => (inner ℝ r0 s2 + inner ℝ r1 s1 + inner ℝ r2 s0) +
    (inner ℝ r1 s2 + inner ℝ r2 s1) * t + inner ℝ r2 s2 * t ^ 2
  have hM (t : ℝ) : ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 2 = M t := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [M, m2, m3, m4, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm r0 r1, real_inner_comm r0 r2, real_inner_comm r1 r2, h1, h2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0]
    ring
  have hN (t : ℝ) : ‖s0 + t • s1 + t ^ 2 • s2‖ ^ 2 = N t := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [N, n0, n1, n2, n3, n4, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm s0 s1, real_inner_comm s0 s2, real_inner_comm s1 s2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hP (t : ℝ) :
      inner ℝ (r0 + t • r1 + t ^ 2 • r2) (s0 + t • s1 + t ^ 2 • s2) = t ^ 2 * Q t := by
    simp only [Q, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination ht + t * ht'
  have hMpos (t : ℝ) : 0 < M t := by
    rw [← hM]
    exact pow_pos (norm_pos_iff.mpr (position_ne_zero h0 h1 h2 t)) 2
  have hMne (t : ℝ) : M t ≠ 0 := (hMpos t).ne'
  have hf (t : ℝ) : speedSq r0 r1 r2 s0 s1 s2 t = N t / M t - (t ^ 2 * Q t) ^ 2 / M t ^ 2 := by
    rw [speedSq, show ‖r0 + t • r1 + t ^ 2 • r2‖ ^ 4 =
      (‖r0 + t • r1 + t ^ 2 • r2‖ ^ 2) ^ 2 by ring, hM, hN, hP]
  have hMs : ContDiff ℝ 2 M := by unfold M; fun_prop
  have hNs : ContDiff ℝ 2 N := by unfold N; fun_prop
  have hQs : ContDiff ℝ 2 Q := by unfold Q; fun_prop
  refine ⟨?_, by simp [hf, N, M, n0], ?_⟩
  · rw [funext hf]
    exact (hNs.div hMs hMne).sub
      ((((contDiff_id.pow 2).mul hQs).pow 2).div (hMs.pow 2) fun t => pow_ne_zero 2 (hMne t))
  · let a2 := n2 - n0 * m2
    let R : ℝ → ℝ := fun t => (n3 - n0 * m3 - n1 * m2) +
      (n4 - n0 * m4 - n1 * m3 - a2 * m2) * t - (n1 * m4 + a2 * m3) * t ^ 2 - a2 * m4 * t ^ 3
    have hRs : ContDiff ℝ 2 R := by unfold R; fun_prop
    have hrem : ContDiff ℝ 2 (fun t => R t / M t - t * Q t ^ 2 / M t ^ 2) :=
      (hRs.div hMs hMne).sub
        ((contDiff_id.mul (hQs.pow 2)).div (hMs.pow 2) fun t => pow_ne_zero 2 (hMne t))
    refine jet_of_cubic_remainder n0 n1 a2 hrem fun t => ?_
    have hN' : N t = (n0 + n1 * t + a2 * t ^ 2) * M t + t ^ 3 * R t := by
      simp only [N, M, R, a2]
      ring
    have := hMne t
    rw [hf, hN']
    field_simp
    ring

/-- The regularized root estimate when the second derivatives cancel. -/
theorem root_bound (P η : ℝ) (hP : 0 ≤ P) (hη : 0 < η) :
    -(4 * P ^ 2) / (4 * Real.sqrt (P + η) ^ 3) ≤
      -Real.sqrt (P + η) + 2 * Real.sqrt η := by
  let t := Real.sqrt (P + η)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = P + η := Real.sq_sqrt (by positivity)
  have hst : Real.sqrt η ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hη2 : η ≤ Real.sqrt η * t := by
    calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg _)
  change -(4 * P ^ 2) / (4 * t ^ 3) ≤ -t + 2 * Real.sqrt η
  rw [div_le_iff₀ (by positivity), show P = t ^ 2 - η by linarith]
  nlinarith [mul_le_mul_of_nonneg_left hη2 (show 0 ≤ 8 * t ^ 2 by positivity), sq_nonneg η]

end SigmaModel.JoinContVariationJet
