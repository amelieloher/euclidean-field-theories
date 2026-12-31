module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# l.annulus, helper: the mixed second difference (B:980-988)

For `G` of class `C³` on `ℝ²` with `‖D³G‖ ≤ M` on the unit square,
`|G(1,1) - G(0,1) - G(1,0) + G(0,0) - D²G(0)[(0,1),(1,0)]| ≤ M`. With `G(s,s')` the product of the lines at the
offsets `su`, `s'u'` of the two vertices, the terms of degree zero at one vertex vanish after the sum over its
configurations (l.vertex: `Φ̂'''(0) = 0`), so only this mixed difference remains; its main term is the part of degree
one at each vertex (B:988) and the rest is bounded by the third derivatives (B:982).
-/

@[expose] public section

noncomputable section

open Set

namespace YMFlow.M3.Proofs.Annulus

/-- The unit square. -/
def sq01 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma mem_sq01 {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) : ((s, s') : ℝ × ℝ) ∈ sq01 :=
  ⟨hs, hs'⟩

lemma norm_le_one_of_sq01 {z : ℝ × ℝ} (hz : z ∈ sq01) : ‖z‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg hz.1.1]; exact hz.1.2
  · rw [Real.norm_eq_abs, abs_of_nonneg hz.2.1]; exact hz.2.2

variable {G : ℝ × ℝ → ℝ} {M : ℝ}

/-- The mixed second derivative `D²G(z)[(0,1),(1,0)]`. -/
def mixQ (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := iteratedFDeriv ℝ 2 G z ![(0, 1), (1, 0)]

private lemma mixQ_eq (z : ℝ × ℝ) : mixQ G z = fderiv ℝ (fderiv ℝ G) z (0, 1) (1, 0) := by
  rw [mixQ, iteratedFDeriv_two_apply]; rfl

/-- `D²G` varies by at most `M‖z‖` on the square. -/
private lemma mixQ_sub (hG : ContDiff ℝ 3 G) (hM : ∀ z ∈ sq01, ‖iteratedFDeriv ℝ 3 G z‖ ≤ M) {z : ℝ × ℝ}
    (hz : z ∈ sq01) : |mixQ G z - mixQ G 0| ≤ M := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 G) := hG.differentiable_iteratedFDeriv (by norm_num)
  set Q : ℝ × ℝ → ℝ := fun z => iteratedFDeriv ℝ 2 G z ![(0, 1), (1, 0)]
  have hQ : ∀ z, HasFDerivAt Q ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ ![(0, 1), (1, 0)]).comp
      (fderiv ℝ (iteratedFDeriv ℝ 2 G) z)) z := fun z =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ ![(0, 1), (1, 0)]).hasFDerivAt.comp z
      (hd z).hasFDerivAt
  have hb : ∀ w ∈ sq01, ‖fderiv ℝ Q w‖ ≤ M := by
    intro w hw
    rw [(hQ w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM w hw)) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    have e : fderiv ℝ (iteratedFDeriv ℝ 2 G) w v ![(0, 1), (1, 0)] =
        iteratedFDeriv ℝ 3 G w (Fin.cons v ![(0, 1), (1, 0)]) := by
      rw [iteratedFDeriv_succ_apply_left]; rfl
    rw [e]
    refine ((iteratedFDeriv ℝ 3 G w).le_opNorm _).trans ?_
    rw [Fin.prod_univ_three]
    have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h3 : (Fin.cons v ![((0 : ℝ), (1 : ℝ)), (1, 0)] : Fin 3 → ℝ × ℝ) 2 = (1, 0) := rfl
    have h4 : (Fin.cons v ![((0 : ℝ), (1 : ℝ)), (1, 0)] : Fin 3 → ℝ × ℝ) 1 = (0, 1) := rfl
    have h5 : (Fin.cons v ![((0 : ℝ), (1 : ℝ)), (1, 0)] : Fin 3 → ℝ × ℝ) 0 = v := rfl
    rw [h5, h4, h3, h1, h2, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)
  have h0 : (0 : ℝ × ℝ) ∈ sq01 := mem_sq01 (s := 0) (s' := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hQ w).differentiableAt) hb h0 hz
  rw [sub_zero] at this
  rw [← Real.norm_eq_abs]
  refine this.trans ?_
  calc M * ‖z‖ ≤ M * 1 := mul_le_mul_of_nonneg_left (norm_le_one_of_sq01 hz) ((norm_nonneg _).trans (hM 0 h0))
    _ = M := mul_one M

/-- The derivative of `G` along the first variable. -/
private lemma hasDeriv_fst (hG : ContDiff ℝ 3 G) (s c : ℝ) :
    HasDerivAt (fun s => G (s, c)) (fderiv ℝ G (s, c) (1, 0)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, c) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s c)
  exact ((hG.differentiable (by norm_num)) (s, c)).hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative of `∂₁G` along the second variable. -/
private lemma hasDeriv_snd (hG : ContDiff ℝ 3 G) (s s' : ℝ) :
    HasDerivAt (fun s' => fderiv ℝ G (s, s') (1, 0)) (mixQ G (s, s')) s' := by
  have hd : Differentiable ℝ (fderiv ℝ G) := (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s' : ℝ => ((s, s') : ℝ × ℝ)) (0, 1) s' := (hasDerivAt_const s' s).prodMk (hasDerivAt_id s')
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s, s')
    (hd (s, s')).hasFDerivAt).comp_hasDerivAt s' h1
  rw [mixQ_eq]
  exact h2

/-- **The mixed second difference.** -/
theorem mixed_diff (hG : ContDiff ℝ 3 G) (hM : ∀ z ∈ sq01, ‖iteratedFDeriv ℝ 3 G z‖ ≤ M) :
    |G (1, 1) - G (0, 1) - G (1, 0) + G (0, 0) - mixQ G 0| ≤ M := by
  -- the difference of `∂₁G` along the second variable
  have hB : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ G (s, 1) (1, 0) - fderiv ℝ G (s, 0) (1, 0) - mixQ G 0| ≤ M := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun s' => fderiv ℝ G (s, s') (1, 0) - s' * mixQ G 0) (f' := fun s' => mixQ G (s, s') - mixQ G 0)
      (C := M) (fun s' _ => (((hasDeriv_snd hG s s').sub ((hasDerivAt_id s').mul_const (mixQ G 0))).congr_deriv
        (by simp)).hasDerivWithinAt)
      (fun s' hs' => by
        rw [Real.norm_eq_abs]
        exact mixQ_sub hG hM (mem_sq01 hs ⟨hs'.1, hs'.2.le⟩)) 1 ⟨zero_le_one, le_rfl⟩
    rw [Real.norm_eq_abs, sub_zero, mul_one] at this
    convert this using 2; ring
  -- the difference along the first variable
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (f := fun s => G (s, 1) - G (s, 0) - s * mixQ G 0)
    (f' := fun s => fderiv ℝ G (s, 1) (1, 0) - fderiv ℝ G (s, 0) (1, 0) - mixQ G 0) (C := M)
    (fun s _ => ((((hasDeriv_fst hG s 1).sub (hasDeriv_fst hG s 0)).sub
      ((hasDerivAt_id s).mul_const (mixQ G 0))).congr_deriv (by simp)).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hB s ⟨hs.1, hs.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero, mul_one] at this
  convert this using 2; ring

/-- The mixed term is the derivative `∂_s∂_{s'}G(0,0)` (the order of x.lineframe (iii)). -/
theorem mixQ_zero_eq (hG : ContDiff ℝ 3 G) : mixQ G 0 = deriv (fun s => deriv (fun s' => G (s, s')) 0) 0 := by
  have h1 : ∀ s, deriv (fun s' => G (s, s')) 0 = fderiv ℝ G (s, 0) (0, 1) := fun s => by
    have h : HasDerivAt (fun s' : ℝ => ((s, s') : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    exact (((hG.differentiable (by norm_num)) (s, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).deriv
  simp_rw [h1]
  have hd : Differentiable ℝ (fderiv ℝ G) := (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hF : HasFDerivAt (fun z : ℝ × ℝ => fderiv ℝ G z (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ G) (0, 0))) ((0 : ℝ), (0 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ)) (hd (0, 0)).hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (0 : ℝ) hF hl
  have e : deriv (fun s => fderiv ℝ G (s, 0) (0, 1)) 0 = fderiv ℝ (fderiv ℝ G) (0, 0) (1, 0) (0, 1) := by
    rw [show (fun s => fderiv ℝ G (s, 0) (0, 1)) =
      (fun z : ℝ × ℝ => fderiv ℝ G z (0, 1)) ∘ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) from rfl, h2.deriv]
    rfl
  rw [e, mixQ_eq]
  have hs := (hG.contDiffAt (x := ((0 : ℝ), (0 : ℝ)))).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  exact (hs _ _).symm

end YMFlow.M3.Proofs.Annulus
