module

public import SigmaModel.Proofs.Spin.Divergence.ChartScore

/-!
# Mixed coordinate derivatives of local summands

L3349–L3356. Mixed derivatives of a local action term vanish when
one of the two coordinates is outside its site support.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordDeriv_of_translation (F : (I → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (i : I) (z : I → ℝ) (h : ∀ t : ℝ, F (z + t • Pi.single i 1) = F z) :
    coordDeriv i F z = 0 := by
  let a : I → ℝ := Pi.single i 1
  have ha : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
  have hd := (hF (z + (0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [zero_smul, add_zero] at hd
  change HasDerivAt (fun t => F (z + t • a)) _ 0 at hd
  have h' : ∀ t : ℝ, F (z + t • a) = F z := h
  simp_rw [h'] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (F z))

theorem coordDeriv_translation (F : (I → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (j : I) (h : ∀ z (t : ℝ), F (z + t • Pi.single j 1) = F z)
    (i : I) (z : I → ℝ) (t : ℝ) :
    coordDeriv i F (z + t • Pi.single j 1) = coordDeriv i F z := by
  have hd := (hF (z + t • Pi.single j 1)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const (t • Pi.single j 1))
  have he : F ∘ (fun x => x + t • Pi.single j 1) = F := funext fun x => h x t
  simp only [id_eq] at hd
  rw [he] at hd
  have hf := hd.unique (hF z).hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id, coordDeriv] using
    congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) hf

theorem coordDeriv_smooth (F : (I → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (i : I) :
    ContDiff ℝ 1 (coordDeriv i F) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hF.fderiv_right (m := 1) (by decide))

/-- The mixed derivative is zero if the summand ignores either coordinate. -/
theorem mixed_coordDeriv_zero (F : (I → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (i j : I) (z : I → ℝ)
    (h : (∀ w (t : ℝ), F (w + t • Pi.single i 1) = F w) ∨
      (∀ w (t : ℝ), F (w + t • Pi.single j 1) = F w)) :
    coordDeriv j (coordDeriv i F) z = 0 := by
  rcases h with h | h
  · rw [show coordDeriv i F = 0 from funext fun w =>
      coordDeriv_of_translation F (hF.differentiable (by decide)) i w (h w)]
    simp [coordDeriv]
  · exact coordDeriv_of_translation _ ((coordDeriv_smooth F hF i).differentiable one_ne_zero)
      j z (coordDeriv_translation F (hF.differentiable (by decide)) j h i z)

theorem coordDeriv_sum {K : Type} (s : Finset K) (F : K → (I → ℝ) → ℝ)
    (hF : ∀ k ∈ s, Differentiable ℝ (F k)) (i : I) (z : I → ℝ) :
    coordDeriv i (fun w => ∑ k ∈ s, F k w) z = ∑ k ∈ s, coordDeriv i (F k) z := by
  rw [coordDeriv, fderiv_fun_sum (fun k hk => hF k hk z), _root_.sum_apply]
  rfl

/-- Mixed coordinate derivatives commute with finite smooth sums. -/
theorem mixed_coordDeriv_sum {K : Type} (s : Finset K) (F : K → (I → ℝ) → ℝ)
    (hF : ∀ k ∈ s, ContDiff ℝ 2 (F k)) (i j : I) (z : I → ℝ) :
    coordDeriv j (coordDeriv i (fun w => ∑ k ∈ s, F k w)) z =
      ∑ k ∈ s, coordDeriv j (coordDeriv i (F k)) z := by
  have he : coordDeriv i (fun w => ∑ k ∈ s, F k w) =
      fun w => ∑ k ∈ s, coordDeriv i (F k) w :=
    funext (coordDeriv_sum s F (fun k hk => (hF k hk).differentiable (by decide)) i)
  rw [he, coordDeriv_sum s _ (fun k hk =>
    (coordDeriv_smooth (F k) (hF k hk) i).differentiable one_ne_zero)]

theorem mixed_coordDeriv_add (F H : (I → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (i j : I) (z : I → ℝ) :
    coordDeriv j (coordDeriv i (fun w => F w + H w)) z =
      coordDeriv j (coordDeriv i F) z + coordDeriv j (coordDeriv i H) z := by
  have he : coordDeriv i (fun w => F w + H w) =
      fun w => coordDeriv i F w + coordDeriv i H w := by
    funext w
    simp only [coordDeriv, fderiv_fun_add (hF.differentiable (by decide) w)
      (hH.differentiable (by decide) w), _root_.add_apply]
  rw [he, coordDeriv, fderiv_fun_add
    ((coordDeriv_smooth F hF i).differentiable one_ne_zero z)
    ((coordDeriv_smooth H hH i).differentiable one_ne_zero z), _root_.add_apply]
  rfl

theorem mixed_coordDeriv_sub (F H : (I → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (i j : I) (z : I → ℝ) :
    coordDeriv j (coordDeriv i (fun w => F w - H w)) z =
      coordDeriv j (coordDeriv i F) z - coordDeriv j (coordDeriv i H) z := by
  have he : coordDeriv i (fun w => F w - H w) =
      fun w => coordDeriv i F w - coordDeriv i H w := by
    funext w
    simp only [coordDeriv, fderiv_fun_sub (hF.differentiable (by decide) w)
      (hH.differentiable (by decide) w), _root_.sub_apply]
  rw [he, coordDeriv, fderiv_fun_sub
    ((coordDeriv_smooth F hF i).differentiable one_ne_zero z)
    ((coordDeriv_smooth H hH i).differentiable one_ne_zero z), _root_.sub_apply]
  rfl

theorem mixed_coordDeriv_const_mul (F : (I → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (c : ℝ) (i j : I) (z : I → ℝ) :
    coordDeriv j (coordDeriv i (fun w => c*F w)) z = c*coordDeriv j (coordDeriv i F) z := by
  have he : coordDeriv i (fun w => c*F w) = fun w => c*coordDeriv i F w := by
    funext w
    simp only [coordDeriv, fderiv_const_mul (hF.differentiable (by decide) w),
      _root_.smul_apply, smul_eq_mul]
  rw [he, coordDeriv, fderiv_const_mul
    ((coordDeriv_smooth F hF i).differentiable one_ne_zero z), _root_.smul_apply, smul_eq_mul]
  rfl

theorem mixed_coordDeriv_add_const (F : (I → ℝ) → ℝ) (c : ℝ) (i j : I) (z : I → ℝ) :
    coordDeriv j (coordDeriv i (fun w => F w+c)) z = coordDeriv j (coordDeriv i F) z := by
  have he : coordDeriv i (fun w => F w+c) = coordDeriv i F := by
    funext w
    rw [coordDeriv, fderiv_add_const]
    rfl
  rw [he]

end

end SigmaModel.SpinDivergence
