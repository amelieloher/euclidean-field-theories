module

public import Phi44.Defs.P1b.Critical

/-!
# Sanity lemmas for the definitions of `Phi44.P1b`

* `SlowOperatorApply.unique`: when the gradient is closable, `SlowOperatorApply μ F ·` is the graph of a function (the value
  `ℬF` is unique), so it is the graph of an operator.
* `InSlowSpectralRange.exists_slowOperatorApply`: the paper's class of (e.BL) (the Lean statement's) is contained in the class
  `‖ℬF‖ ≤ R^{-2}‖F‖` used by the paper's proof.
* `mobility_nonneg`: `η_∞ ≥ 0` for every measure.
* `spin_mem_mobilityRatios`: the set of line 270 contains `‖∂F‖²/‖∂ΠF‖²` whenever `∂ΠF ≠ 0`.
* `toPath_of_continuous`: on continuous paths `toPath` is the path itself.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Phi44

variable {μ : Measure Field}

/-- With a closable gradient, `ℬF` is determined by `F`. -/
theorem SlowOperatorApply.unique [IsFiniteMeasure μ] (hcl : GradientClosable μ) {F H H' : L2 μ}
    (h : SlowOperatorApply μ F H) (h' : SlowOperatorApply μ F H') : H = H' := by
  obtain ⟨-, hH, V, hV, hq⟩ := h
  obtain ⟨-, hH', V', hV', hq'⟩ := h'
  have hVV : V = V' := by
    have hmem : ((0 : L2 μ), V - V') ∈ gradGraph μ := by
      simpa using (gradGraph μ).sub_mem hV hV'
    exact sub_eq_zero.mp (hcl _ hmem)
  subst hVV
  have horth : ∀ G ∈ slowFormDomain μ, ⟪H - H', G⟫_ℝ = 0 := by
    intro G hG
    obtain ⟨hGd, hGo⟩ := Submodule.mem_inf.mp hG
    obtain ⟨⟨G', W⟩, hGW, rfl⟩ := Submodule.mem_map.mp hGd
    simp only [LinearMap.fst_apply] at hGo ⊢
    rw [inner_sub_left, ← hq _ _ hGW hGo, ← hq' _ _ hGW hGo, sub_self]
  have hclosed : IsClosed {G : L2 μ | ⟪H - H', G⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : ((slowFormDomain μ).topologicalClosure : Set (L2 μ)) ⊆ {G | ⟪H - H', G⟫_ℝ = 0} := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal horth hclosed
  have h0 : ⟪H - H', H - H'⟫_ℝ = 0 := hsub ((slowFormDomain μ).topologicalClosure.sub_mem hH hH')
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The range of the spectral projection of `ℬ` on `[0, a]` (the class of (e.BL) in Theorem E) is contained in the class
`{F ∈ dom ℬ : ‖ℬF‖ ≤ a‖F‖}` used by the paper's proof (line 5056). -/
theorem InSlowSpectralRange.exists_slowOperatorApply [IsFiniteMeasure μ] {a : ℝ} {F : L2 μ}
    (h : InSlowSpectralRange μ a F) : ∃ H, SlowOperatorApply μ F H ∧ ‖H‖ ≤ a * ‖F‖ := by
  obtain ⟨u, hu0, hu⟩ := h
  refine ⟨u 1, hu0 ▸ (hu 0).1, ?_⟩
  simpa using (hu 1).2

/-- The mobility of any measure is nonnegative (an infimum of nonnegative ratios, `0` if the set is empty). -/
theorem mobility_nonneg (μ : Measure Field) : 0 ≤ mobility μ := by
  apply Real.sInf_nonneg
  rintro r ⟨F, V, W, -, -, -, rfl⟩
  positivity

/-- `‖∂F‖²/‖∂ΠF‖²` lies in the set of line 270 when `∂ΠF ≠ 0`, so `η_∞ ≤ ‖∂F‖²/‖∂ΠF‖²`. -/
theorem mobility_le {F : L2 μ} {V W : VecL2 μ} (hV : (F, V) ∈ gradGraph μ) (hW : (linearPart μ F, W) ∈ gradGraph μ)
    (hW0 : W ≠ 0) : mobility μ ≤ ‖V‖ ^ 2 / ‖W‖ ^ 2 :=
  csInf_le ⟨0, by rintro r ⟨F, V, W, -, -, -, rfl⟩; positivity⟩ ⟨F, V, W, hV, hW, hW0, rfl⟩

/-- On a continuous path, `toPath` is the path itself. -/
theorem toPath_of_continuous {E : Type*} [TopologicalSpace E] [Zero E] {X : ℝ≥0 → E} (hX : Continuous X) :
    (toPath X : C(ℝ≥0, E)) = ⟨X, hX⟩ := by
  unfold toPath
  exact dite_eq_left_of_eq_true (eq_true hX)

end Phi44
