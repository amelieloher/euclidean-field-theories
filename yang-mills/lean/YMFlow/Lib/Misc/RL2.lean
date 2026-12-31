module

public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Misc.PE1
public import YMFlow.Lib.Taylor.Taylor17

/-!
# YMFlow.Lib.Misc.RL2

Library subject `Misc`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compare.Weight`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {χ : ℝ → ℝ}

theorem esq_eq_sq (y : Dir → ℝ) : esq y = enorm4 y ^ 2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem enorm4_sub_comm (y y' : Dir → ℝ) : enorm4 (y' - y) = enorm4 (y - y') := by
  rw [← neg_sub, YMFlow.Lib.Taylor.enorm4_neg]

theorem enorm4_le_add (y y' : Dir → ℝ) : enorm4 y ≤ enorm4 (y - y') + enorm4 y' := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (y - y') y'
  rwa [sub_add_cancel] at this

/-- The cutoff is Lipschitz on `[0,∞)`. -/
theorem cutoff_lip (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |χ a - χ b| ≤ L * |a - b| := by
  have hd : Continuous (deriv χ) := hχ.1.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 5)).exists_bound_of_continuousOn hd.continuousOn
  have hdiff : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.1.differentiable (by simp)) x
  have hbd : ∀ x ∈ Set.Ici (0 : ℝ), ‖deriv χ x‖ ≤ max L₀ 0 := by
    intro x hx
    by_cases h5 : x ≤ 5
    · exact (hL₀ x ⟨hx, h5⟩).trans (le_max_left _ _)
    · push Not at h5
      have hz : χ =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (show (4 : ℝ) < x by linarith)] with r hr
        exact hχ.2.2.2 r (le_of_lt hr)
      rw [hz.deriv_eq, deriv_const, norm_zero]
      exact le_max_right _ _
  refine ⟨max L₀ 0, le_max_right _ _, fun a b ha hb => ?_⟩
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x) hbd hb ha
  simpa [Real.norm_eq_abs] using this

/-- **`|χ_R(y) - χ_R(y')| ≤ C|y - y'|/R`.** -/
theorem chiR_sub_le (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ y y' : Dir → ℝ,
    |chiR χ R y - chiR χ R y'| ≤ L * enorm4 (y - y') / R := by
  obtain ⟨L₀, hL₀, hL⟩ := cutoff_lip hχ
  refine ⟨max (6 * L₀) 2, by positivity, fun R hR y y' => ?_⟩
  have hd0 := YMFlow.Lib.Misc.enorm4_nonneg (y - y')
  have hy0 := YMFlow.Lib.Misc.enorm4_nonneg y
  have hy0' := YMFlow.Lib.Misc.enorm4_nonneg y'
  have h1 := enorm4_le_add y y'
  have h2 := enorm4_le_add y' y
  rw [enorm4_sub_comm] at h2
  by_cases hfar : R ≤ enorm4 (y - y')
  · have hab : |chiR χ R y - chiR χ R y'| ≤ 2 := abs_sub_le_iff.2 ⟨by linarith [(_root_.abs_le.1 (YMFlow.Lib.Misc.chiR_abs hχ R y)).2,
      (_root_.abs_le.1 (YMFlow.Lib.Misc.chiR_abs hχ R y')).1], by linarith [(_root_.abs_le.1 (YMFlow.Lib.Misc.chiR_abs hχ R y')).2,
      (_root_.abs_le.1 (YMFlow.Lib.Misc.chiR_abs hχ R y)).1]⟩
    calc |chiR χ R y - chiR χ R y'| ≤ 2 := hab
      _ ≤ 2 * enorm4 (y - y') / R := by rw [le_div_iff₀ hR]; linarith
      _ ≤ max (6 * L₀) 2 * enorm4 (y - y') / R := by
          gcongr; exact le_max_right _ _
  · push Not at hfar
    by_cases hout : 2 * R ≤ enorm4 y ∧ 2 * R ≤ enorm4 y'
    · have hz : ∀ z : Dir → ℝ, 2 * R ≤ enorm4 z → chiR χ R z = 0 := by
        intro z hz
        refine hχ.2.2.2 _ ?_
        rw [esq_eq_sq, le_div_iff₀ (by positivity)]
        nlinarith
      rw [hz y hout.1, hz y' hout.2, sub_self, abs_zero]
      positivity
    · have hy3 : enorm4 y ≤ 3 * R ∧ enorm4 y' ≤ 3 * R := by
        rcases not_and_or.1 hout with h | h <;> push Not at h <;> constructor <;> linarith
      have hsq : |esq y / R ^ 2 - esq y' / R ^ 2| ≤ 6 * enorm4 (y - y') / R := by
        rw [esq_eq_sq, esq_eq_sq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
          div_le_div_iff₀ (by positivity) hR]
        have hf : enorm4 y ^ 2 - enorm4 y' ^ 2 = (enorm4 y - enorm4 y') * (enorm4 y + enorm4 y') := by ring
        rw [hf, abs_mul, abs_of_nonneg (by linarith : 0 ≤ enorm4 y + enorm4 y')]
        have hdd : |enorm4 y - enorm4 y'| ≤ enorm4 (y - y') := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        calc |enorm4 y - enorm4 y'| * (enorm4 y + enorm4 y') * R ≤ enorm4 (y - y') * (6 * R) * R := by
              gcongr; linarith
          _ = 6 * enorm4 (y - y') * R ^ 2 := by ring
      have hp : ∀ z : Dir → ℝ, 0 ≤ esq z / R ^ 2 := fun z =>
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      calc |chiR χ R y - chiR χ R y'| ≤ L₀ * |esq y / R ^ 2 - esq y' / R ^ 2| := hL _ _ (hp y) (hp y')
        _ ≤ L₀ * (6 * enorm4 (y - y') / R) := mul_le_mul_of_nonneg_left hsq hL₀
        _ = 6 * L₀ * enorm4 (y - y') / R := by ring
        _ ≤ max (6 * L₀) 2 * enorm4 (y - y') / R := by gcongr; exact le_max_left _ _

/-- **The difference of two values of `χ_R` vanishes outside the annulus** `R - |y - y'| ≤ |y| ≤ 2R + |y - y'|`. -/
theorem chiR_ne_annulus (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y y' : Dir → ℝ}
    (h : chiR χ R y - chiR χ R y' ≠ 0) :
    R - enorm4 (y - y') ≤ enorm4 y ∧ enorm4 y ≤ 2 * R + enorm4 (y - y') := by
  have h1 := enorm4_le_add y y'
  have h2 := enorm4_le_add y' y
  rw [enorm4_sub_comm] at h2
  have hy0' := YMFlow.Lib.Misc.enorm4_nonneg y'
  have hy0 := YMFlow.Lib.Misc.enorm4_nonneg y
  constructor
  · by_contra hc
    push Not at hc
    have hone : ∀ z : Dir → ℝ, enorm4 z ≤ R → chiR χ R z = 1 := by
      intro z hz
      have hz0 := YMFlow.Lib.Misc.enorm4_nonneg z
      refine hχ.2.2.1 _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_
      rw [esq_eq_sq, div_le_one (by positivity)]
      nlinarith
    exact h (by rw [hone y (by linarith), hone y' (by linarith), sub_self])
  · by_contra hc
    push Not at hc
    have hz : ∀ z : Dir → ℝ, 2 * R ≤ enorm4 z → chiR χ R z = 0 := by
      intro z hz
      refine hχ.2.2.2 _ ?_
      rw [esq_eq_sq, le_div_iff₀ (by positivity)]
      nlinarith
    exact h (by rw [hz y (by linarith), hz y' (by linarith), sub_self])

end YMFlow.Lib.Misc
