module

public import YMFlow.M2.Proofs.FixedField.P2.Coef2
public import YMFlow.M2.Proofs.FixedField.P1.Maxwell

/-!
# l.fixedfield (i), helper: the density `𝔣` and the hypotheses of l.fieldmaxwell

`dens F` is the density with `𝔣_2 = F` and `𝔣_l = 0` otherwise. For `F` symmetric with
`‖F(e₁,e₂)‖ ≤ Ce^{-m(|e₁|+|e₂|)}` it is a density (`isDensity_dens`); `densityForm` is evaluated termwise
(`densityForm_apply'`); `HasMaxwellFull` depends only on the coefficients at the basis pairs (`hmf_congr`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1 YMFlow.M2.Proofs.FixedField.P2

variable {N : ℕ}

/-- The density with `𝔣_2 = F` and `𝔣_l = 0` otherwise. -/
def dens (F : Form N 2) : (l : ℕ) → Form N l
  | 2 => F
  | _ => 0

theorem dens_two (F : Form N 2) : dens F 2 = F := rfl

theorem dens_ne (F : Form N 2) {l : ℕ} (h : l ≠ 2) : dens F l = 0 := by
  match l, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 3, _ => rfl

theorem norm_zero_form {l : ℕ} (es : Fin l → Link ℤ) : ‖(0 : Form N l) es‖ = 0 :=
  ContinuousMultilinearMap.opNorm_zero

theorem isDensity_dens {F : Form N 2} (hS : F.IsSymm) {C m : ℝ} (hm : 0 < m)
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) :
    IsDensity (dens F) := by
  intro l hl
  by_cases h2 : l = 2
  · subst h2
    exact ⟨hS, m / 4, by positivity, summable_density hm hF⟩
  · rw [dens_ne F h2]
    refine ⟨fun σ es X => rfl, 1, one_pos, ?_⟩
    simp_rw [norm_zero_form, mul_zero]
    exact summable_zero

/-- The sum of two forms. -/
def fadd (F G : Form N 2) : Form N 2 := fun es => F es + G es

theorem fadd_apply (F G : Form N 2) (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    fadd F G es Ys = F es Ys + G es Ys := rfl

theorem fadd_isSymm {F G : Form N 2} (hF : F.IsSymm) (hG : G.IsSymm) : (fadd F G).IsSymm := by
  intro σ es Ys
  rw [fadd_apply, fadd_apply, hF, hG]

theorem norm_fadd_le {F G : Form N 2} {C m C' m' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (hG : ∀ es : Fin 2 → Link ℤ, ‖G es‖ ≤ C' * Real.exp (-(m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (es : Fin 2 → Link ℤ) :
    ‖fadd F G es‖ ≤ (C + C') * Real.exp (-(min m m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) := by
  have hs : (0 : ℝ) ≤ (pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0 := by positivity
  have h1 : Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) ≤
      Real.exp (-(min m m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))
  have h2 : Real.exp (-(m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) ≤
      Real.exp (-(min m m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs))
  refine (ContinuousMultilinearMap.opNorm_add_le _ _).trans ?_
  calc ‖F es‖ + ‖G es‖ ≤ C * Real.exp (-(min m m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) +
        C' * Real.exp (-(min m m' * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) :=
      add_le_add ((hF es).trans (mul_le_mul_of_nonneg_left h1 hC))
        ((hG es).trans (mul_le_mul_of_nonneg_left h2 hC'))
    _ = _ := by ring

/-- The values along a field of linear growth are summable. -/
theorem summable_eval {F : Form N 2} {C m : ℝ} (hm : 0 < m)
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    {A : Field ℤ (Lie N)} {CA : ℝ} (hA : ∀ e, ‖A e‖ ≤ CA * (1 + pdist e.1 0)) :
    Summable fun es : Fin 2 → Link ℤ => F es (fun i => A (es i)) := by
  have hP : Summable fun p : Link ℤ × Link ℤ =>
      |C| * CA ^ 2 * (((1 + (pdist p.1.1 0 : ℝ)) ^ 1 * Real.exp (-(m * pdist p.1.1 0))) *
        ((1 + (pdist p.2.1 0 : ℝ)) ^ 1 * Real.exp (-(m * pdist p.2.1 0)))) :=
    (Summable.mul_of_nonneg (summable_link_pow_exp hm 1) (summable_link_pow_exp hm 1)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  have hP' := (piFinTwoEquiv fun _ => Link ℤ).summable_iff.2 hP
  refine Summable.of_norm_bounded hP' fun es => ?_
  simp only [Function.comp, piFinTwoEquiv_apply]
  rw [Real.norm_eq_abs]
  refine ((F es).le_opNorm _).trans ?_
  rw [Fin.prod_univ_two]
  have hA0 := (norm_nonneg _).trans (hA (es 0))
  have hCA : 0 ≤ CA := by
    by_contra h; push Not at h
    have : CA * (1 + (pdist (es 0).1 0 : ℝ)) < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hb := mul_le_mul (mul_le_mul ((hF es).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (hA (es 0)) (norm_nonneg _) (by positivity)) (hA (es 1)) (norm_nonneg _) (by positivity)
  have e1 : Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) =
      Real.exp (-(m * pdist (es 0).1 0)) * Real.exp (-(m * pdist (es 1).1 0)) := by
    rw [← Real.exp_add]; ring_nf
  rw [← mul_assoc]
  refine hb.trans (le_of_eq ?_)
  rw [e1]; ring

/-- `densityForm` evaluated termwise. -/
theorem densityForm_apply' {f : (l : ℕ) → Form N l} {es : Fin 2 → Link ℤ}
    (hs : Summable fun x : Pt ℤ => ‖f 2 (fun i => (es i).shiftBy x)‖) (Ys : Fin 2 → Lie N) :
    densityForm f es Ys = ∑' x : Pt ℤ, f 2 (fun i => (es i).shiftBy x) Ys := by
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
    (f := fun x : Pt ℤ => f 2 (fun i => (es i).shiftBy x)) hs
  exact ContinuousMultilinearMap.tsum_eval hsm Ys

/-- The translates of a decaying form are summable. -/
theorem summable_shift {F : Form N 2} {C m : ℝ} (hm : 0 < m)
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))))
    (es : Fin 2 → Link ℤ) : Summable fun x : Pt ℤ => ‖F (fun i => (es i).shiftBy x)‖ := by
  have h0 := (YMFlow.Lib.Series.summable_pow_exp hm 0).mul_left |C|
  have h1 := (Equiv.subLeft (es 0).1).summable_iff.2 h0
  refine Summable.of_nonneg_of_le (fun _ => ContinuousMultilinearMap.opNorm_nonneg _) (fun x => ?_) h1
  refine (hF _).trans ?_
  simp only [Function.comp, Equiv.subLeft_apply, pow_zero, one_mul, Link.shiftBy]
  have hle : Real.exp (-(m * ((pdist ((es 0).1 - x) 0 : ℝ) + pdist ((es 1).1 - x) 0))) ≤
      Real.exp (-(m * pdist ((es 0).1 - x) 0)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hm.le))
    have : (0 : ℝ) ≤ pdist ((es 1).1 - x) 0 := by positivity
    linarith
  exact mul_le_mul (le_abs_self C) hle (by positivity) (abs_nonneg _)

/-- **`HasMaxwellFull` depends only on the coefficients at the basis pairs.** -/
theorem hmf_congr {F G : Form N 2} {π : ℝ}
    (h : ∀ (i i' : Dir) (z : Pt ℤ) (α β : LieIdx N),
      F ![((0 : Pt ℤ), i), (z, i')] ![lieBasis N α, lieBasis N β] =
        G ![((0 : Pt ℤ), i), (z, i')] ![lieBasis N α, lieBasis N β])
    (hF : F.HasMaxwellFull π) : G.HasMaxwellFull π := by
  obtain ⟨hs, C, hC⟩ := hF
  have hsym : ∀ k, G.symbolMat k = F.symbolMat k := fun k => by
    ext p q
    simp only [Form.symbolMat, Matrix.of_apply]
    exact tsum_congr fun z => by rw [h]
  refine ⟨fun p q => ?_, C, fun k => ?_⟩
  · have := hs p q
    simp only [h] at this
    exact this
  · rw [hsym]; exact hC k

end YMFlow.M2.Proofs.FixedField.P3
