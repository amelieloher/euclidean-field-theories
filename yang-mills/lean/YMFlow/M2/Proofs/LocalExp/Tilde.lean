module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import YMFlow.Paper.Defs.S12

/-!
# p.local: `s̃_i` and `ϱ̃_i` as restrictions of analytic functions (Step 3, 12:354)

`z_i(z) = z u_i(z)` with `u_0 = 1`, `u_{i+1} = u_i / (1 + Σ_h a_{m+i,h} (z u_i)^h)`, so
`s̃_i(s) = s u_i(s²)^{1/2}` and `ϱ̃_i(s) = (u_{i+1}(s²)/u_i(s²))^{1/2}` for every real `s` (no singular
point). By l.betaexp (i), `|u_i - 1| ≤ 1/4` on the disc `|z| ≤ c/(1+i)`, so the complex functions with the
principal root are complex differentiable on the disc `|s|² ≤ c/(2+i)`, with `|s̃_i(s)| ≤ 2|s|` and
`|ϱ̃_i(s)| ≤ 2`, and they restrict to `s̃_i` and `ϱ̃_i` on the real line.
-/

public section

open Metric

namespace YMFlow.M2.Proofs.LocalExp

/-- `u_i`, real: `z_i(z) = z u_i(z)`. -/
noncomputable def uR (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, z => uR a m n i z / (1 + ∑ h ∈ Finset.Icc 1 n, a (m + i) h * (z * uR a m n i z) ^ h)

/-- `u_i`, complex. -/
noncomputable def uC (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | i + 1, z => uC a m n i z / (1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i) h : ℂ) * (z * uC a m n i z) ^ h)

variable (a : ℕ → ℕ → ℝ) (m n : ℕ)

theorem zflow_eq : ∀ i z, zflow a m n i z = z * uR a m n i z
  | 0, z => by simp [zflow, uR]
  | i + 1, z => by
    simp only [zflow, uR, zflow_eq i z]
    ring

theorem zflowC_eq : ∀ i z, zflowC a m n i z = z * uC a m n i z
  | 0, z => by simp [zflowC, uC]
  | i + 1, z => by
    simp only [zflowC, uC, zflowC_eq i z]
    ring

theorem uC_ofReal : ∀ i (x : ℝ), uC a m n i (x : ℂ) = (uR a m n i x : ℂ)
  | 0, x => by simp [uC, uR]
  | i + 1, x => by
    simp only [uC, uR, uC_ofReal i x]
    push_cast
    rfl

theorem uR_zero : ∀ i, uR a m n i 0 = 1
  | 0 => by simp [uR]
  | i + 1 => by
    simp only [uR, uR_zero i, zero_mul]
    rw [Finset.sum_eq_zero fun h hh => by
      rw [zero_pow (by simp at hh; omega), mul_zero]]
    simp

theorem uC_zero (i : ℕ) : uC a m n i 0 = 1 := by
  have := uC_ofReal a m n i 0
  rw [Complex.ofReal_zero] at this
  rw [this, uR_zero]; simp

theorem sTilde_eq (i : ℕ) (s : ℝ) : sTilde a m n i s = s * Real.sqrt (uR a m n i (s ^ 2)) := by
  unfold sTilde
  split_ifs with h
  · simp [h]
  · rw [zflow_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

theorem rhoTilde_eq (i : ℕ) (s : ℝ) :
    rhoTilde a m n i s = Real.sqrt (uR a m n (i + 1) (s ^ 2) / uR a m n i (s ^ 2)) := by
  unfold rhoTilde
  split_ifs with h
  · simp [h, uR_zero]
  · rw [zflow_eq, zflow_eq, mul_div_mul_left _ _ (pow_ne_zero 2 h)]

/-- `u_{i'}`, `i' ≤ i`, is complex differentiable where the denominators of the steps `< i` do not vanish. -/
theorem differentiableAt_uC (i : ℕ) (z : ℂ)
    (hden : ∀ i' < i, 1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i') h : ℂ) * zflowC a m n i' z ^ h ≠ 0) :
    ∀ i' ≤ i, DifferentiableAt ℂ (uC a m n i') z := by
  intro i'
  induction i' with
  | zero => intro _; exact differentiableAt_const _
  | succ i' ih =>
    intro hi
    have hd := ih (by omega)
    have h : uC a m n (i' + 1) = fun w => uC a m n i' w /
        (1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i') h : ℂ) * (w * uC a m n i' w) ^ h) := by
      funext w; rfl
    rw [h]
    refine hd.div ?_ ?_
    · refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun h _ => ?_)
      exact (differentiableAt_const _).mul ((differentiableAt_id.mul hd).pow _)
    · have := hden i' (by omega)
      rwa [zflowC_eq] at this

/-- `|u_i - 1| ≤ 1/4` where `|z_i(z) - z| ≤ |z|/4`. -/
theorem norm_uC_sub_one (i : ℕ) (z : ℂ) (hb : ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4) :
    ‖uC a m n i z - 1‖ ≤ 1 / 4 := by
  by_cases hz : z = 0
  · rw [hz, uC_zero]; norm_num
  · rw [zflowC_eq, show z * uC a m n i z - z = z * (uC a m n i z - 1) by ring, norm_mul] at hb
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    nlinarith

theorem mem_slitPlane_of_near_one {w : ℂ} (hw : ‖w - 1‖ < 1) : w ∈ Complex.slitPlane := by
  have := Complex.mem_slitPlane_of_norm_lt_one hw
  rwa [add_sub_cancel] at this

theorem norm_sqrt_le {w : ℂ} {B : ℝ} (hw : ‖w‖ ≤ B ^ 2) (hB : 0 ≤ B) : ‖w ^ (1 / 2 : ℂ)‖ ≤ B := by
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_cpow_real]
  calc ‖w‖ ^ (1 / 2 : ℝ) ≤ (B ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = B := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hB]

theorem ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  push_cast; rfl

/-- **The complex `s̃_i`, `ϱ̃_i`**: complex differentiable on the closed disc of radius `r` with
`r² ≤ c/(2+i)`, bounded by `2|s|` and `2`, and equal to `s̃_i`, `ϱ̃_i` on the real points. -/
theorem tilde_package (c : ℝ) (hc : 0 < c) (i : ℕ)
    (hden : ∀ z : ℂ, ‖z‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) → ∀ i' < i + 1,
      1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i') h : ℂ) * zflowC a m n i' z ^ h ≠ 0)
    (hb0 : ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hb1 : ∀ z : ℂ, ‖z‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) → ‖zflowC a m n (i + 1) z - z‖ ≤ ‖z‖ / 4)
    (r : ℝ) (hr2 : r ^ 2 ≤ c / (2 + (i : ℝ))) :
    ∃ S Rh : ℂ → ℂ, DifferentiableOn ℂ S (closedBall 0 r) ∧ DifferentiableOn ℂ Rh (closedBall 0 r) ∧
      (∀ s ∈ closedBall (0 : ℂ) r, ‖S s‖ ≤ 2 * ‖s‖ ∧ ‖Rh s‖ ≤ 2) ∧
      ∀ x : ℝ, |x| ≤ r → S x = (sTilde a m n i x : ℂ) ∧ Rh x = (rhoTilde a m n i x : ℂ) := by
  have hi1 : c / (2 + (i : ℝ)) = c / (1 + ((i + 1 : ℕ) : ℝ)) := by push_cast; ring_nf
  have hi0 : c / (1 + ((i + 1 : ℕ) : ℝ)) ≤ c / (1 + (i : ℝ)) := by
    push_cast; gcongr; linarith
  -- the disc of `s` maps into the disc of `z = s²`
  have hsq : ∀ s ∈ closedBall (0 : ℂ) r, ‖s ^ 2‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) := fun s hs => by
    rw [mem_closedBall_zero_iff] at hs
    rw [norm_pow, ← hi1]
    exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hr2
  have hu0 : ∀ s ∈ closedBall (0 : ℂ) r, ‖uC a m n i (s ^ 2) - 1‖ ≤ 1 / 4 := fun s hs =>
    norm_uC_sub_one a m n i _ (hb0 _ ((hsq s hs).trans hi0))
  have hu1 : ∀ s ∈ closedBall (0 : ℂ) r, ‖uC a m n (i + 1) (s ^ 2) - 1‖ ≤ 1 / 4 := fun s hs =>
    norm_uC_sub_one a m n (i + 1) _ (hb1 _ (hsq s hs))
  have hdiff : ∀ s ∈ closedBall (0 : ℂ) r, ∀ i' ≤ i + 1, DifferentiableAt ℂ (uC a m n i') (s ^ 2) :=
    fun s hs => differentiableAt_uC a m n (i + 1) _ (hden _ (hsq s hs))
  have hnorm0 : ∀ s ∈ closedBall (0 : ℂ) r, 3 / 4 ≤ ‖uC a m n i (s ^ 2)‖ := fun s hs => by
    have h := norm_sub_norm_le (1 : ℂ) (1 - uC a m n i (s ^ 2))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h
    linarith [hu0 s hs]
  have hratio : ∀ s ∈ closedBall (0 : ℂ) r,
      ‖uC a m n (i + 1) (s ^ 2) / uC a m n i (s ^ 2) - 1‖ ≤ 2 / 3 := fun s hs => by
    have hne : uC a m n i (s ^ 2) ≠ 0 := by
      intro h; have := hnorm0 s hs; rw [h, norm_zero] at this; linarith
    rw [div_sub_one hne, norm_div]
    rw [div_le_iff₀ (by linarith [hnorm0 s hs])]
    have h := norm_sub_le (uC a m n (i + 1) (s ^ 2) - 1) (uC a m n i (s ^ 2) - 1)
    rw [sub_sub_sub_cancel_right] at h
    linarith [hu0 s hs, hu1 s hs, hnorm0 s hs]
  refine ⟨fun s => s * uC a m n i (s ^ 2) ^ (1 / 2 : ℂ),
    fun s => (uC a m n (i + 1) (s ^ 2) / uC a m n i (s ^ 2)) ^ (1 / 2 : ℂ), ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine (differentiableAt_id.mul ?_).differentiableWithinAt
    refine DifferentiableAt.cpow_const ?_ (mem_slitPlane_of_near_one (by linarith [hu0 s hs]))
    exact DifferentiableAt.comp (f := fun s : ℂ => s ^ 2) s (hdiff s hs i (by omega)) (differentiableAt_pow 2)
  · intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.cpow_const ?_ (mem_slitPlane_of_near_one (by linarith [hratio s hs]))
    refine DifferentiableAt.div ?_ ?_ ?_
    · exact DifferentiableAt.comp (f := fun s : ℂ => s ^ 2) s (hdiff s hs (i + 1) le_rfl) (differentiableAt_pow 2)
    · exact DifferentiableAt.comp (f := fun s : ℂ => s ^ 2) s (hdiff s hs i (by omega)) (differentiableAt_pow 2)
    · intro h; have := hnorm0 s hs; rw [h, norm_zero] at this; linarith
  · intro s hs
    constructor
    · simp only [norm_mul]
      rw [mul_comm 2]
      refine mul_le_mul_of_nonneg_left (norm_sqrt_le ?_ (by norm_num)) (norm_nonneg _)
      have := norm_le_norm_add_norm_sub' (uC a m n i (s ^ 2)) 1
      rw [norm_one] at this
      linarith [hu0 s hs]
    · refine norm_sqrt_le ?_ (by norm_num)
      have := norm_le_norm_add_norm_sub' (uC a m n (i + 1) (s ^ 2) / uC a m n i (s ^ 2)) 1
      rw [norm_one] at this
      linarith [hratio s hs]
  · intro x hx
    have hxb : (x : ℂ) ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have h0 := hu0 _ hxb
    have h1 := hu1 _ hxb
    rw [← Complex.ofReal_pow, uC_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h0 h1
    have p0 : 0 ≤ uR a m n i (x ^ 2) := by linarith [(abs_le.1 h0).1]
    have p1 : 0 ≤ uR a m n (i + 1) (x ^ 2) := by linarith [(abs_le.1 h1).1]
    constructor
    · simp only
      rw [sTilde_eq, ← Complex.ofReal_pow, uC_ofReal, Complex.ofReal_mul, ofReal_sqrt p0]
    · simp only
      rw [rhoTilde_eq, ← Complex.ofReal_pow, uC_ofReal, uC_ofReal, ← Complex.ofReal_div,
        ofReal_sqrt (div_nonneg p1 p0)]

end YMFlow.M2.Proofs.LocalExp
