module

public import YMFlow.M2.Proofs.HSEquation.Kern
public import YMFlow.M2.Statements.OneStep
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.XS1
import YMFlow.Lib.OneStep.PC1

/-!
# HSEquation, helper: the fields on the support of `χ` and bounds of the averages

On `χ(U,V) ≠ 0` and `V ∈ 𝒰`: `A(U,V)` vanishes on the tree, `|A_e| ≤ 2(log β)^{2D+7}` and
`|B_e| ≤ (log β)^D ≤ 2(log β)^{2D+7}`. Hence a function bounded by `M` at these fields has an average of
size at most `M` (`P̃_V` has mass at most one), and, Borel in the fine field, an integrable integrand. Two
functions which agree on the fields vanishing on the tree have the same averages.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The fields where the hypotheses of the statement bound `f_{[e]}` and `G`. -/
def InBall (b : ℕ) {Lf Lc : ℕ+} (ρ : ℝ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    Prop :=
  (∀ e, inTreeT b e → A e = 0) ∧ (∀ e, ‖A e‖ ≤ ρ) ∧ ∀ f, ‖B f‖ ≤ ρ

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem Afld_le (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D) (hL : 0 < Real.log (F.βs m))
    (U V) (h : S.chi U V ≠ 0) (e : Link (Torus (F.side m))) :
    ‖S.Afld U V e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
  classical
  have hL7 : 0 < Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_pos_of_pos hL _
  by_cases he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · have h1 : χ₀ (‖S.Afld U V e‖ / Real.log (F.βs m) ^ (2 * D + 7)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 h e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    by_contra hc
    push Not at hc
    refine h1 (hχ.2.2.2 _ ?_)
    rw [le_div_iff₀ hL7]
    linarith
  · simp only [EventSetting.Afld, he, if_false, norm_zero]
    positivity

theorem logD_le (S : EventSetting F m hm1 c₁ χ₀ D) (hL1 : 1 ≤ Real.log (F.βs m)) :
    Real.log (F.βs m) ^ D ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
  have h6 := S.six_le_D
  have h1 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs m) ^ (2 * D + 7) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg (by linarith) _
  linarith

/-- **The fields on the support of `χ`.** -/
theorem inBall_of_chi (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) (hL1 : 1 ≤ Real.log (F.βs m)) {V} (U) (h : S.chi U V ≠ 0) :
    InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) (S.Afld U V) (S.Bfld V) :=
  ⟨fun e he => Lib.OneStep.Afld_tree hN hc S U V e he, Afld_le hχ S (by linarith) U V h,
    fun f => (Lib.OneStep.Bfld_le S (by linarith) V f).trans (logD_le S hL1)⟩

/-- **A bounded function has a bounded average.** -/
theorem abs_avg_le (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) (hL1 : 1 ≤ Real.log (F.βs m))
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ A B, InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B → |g A B| ≤ M)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : |S.avg g V| ≤ M := by
  have hpt : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)),
      ‖S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)‖ ≤ M := fun p => by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Lib.Misc.chi_nonneg hχ S _ _)]
    by_cases h0 : S.chi p.1 V = 0
    · rw [h0, zero_mul]; exact hM
    · exact (mul_le_of_le_one_left (abs_nonneg _) (Lib.Misc.chi_le_one hχ S _ _)).trans
        (hg _ _ (inBall_of_chi hN hc hχ S hL1 p.1 h0))
  have h1 := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V)
    (Filter.Eventually.of_forall hpt)
  have h2 : (F.condLaw m hm1 V).real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((Lib.Misc.condLaw_univ_le F m hm1 V).trans ENNReal.ofReal_one.symm.le)
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_of_le_one_right hM h2)

/-- **A bounded Borel function has an integrable average.** -/
theorem avgIntegrable_of_bound (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) (hL1 : 1 ≤ Real.log (F.βs m))
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {M : ℝ}
    (hg : ∀ A B, InBall K.b (2 * Real.log (F.βs m) ^ (2 * D + 7)) A B → |g A B| ≤ M)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hgm : Measurable fun A => g A (S.Bfld V)) :
    M2.AvgIntegrable S g V := by
  refine Integrable.of_bound (measurable_integrand hc hχ.1.continuous S g V hgm).aestronglyMeasurable
    (max M 0) (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Lib.Misc.chi_nonneg hχ S _ _)]
  by_cases h0 : S.chi p.1 V = 0
  · rw [h0, zero_mul]; exact le_max_right _ _
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Lib.Misc.chi_le_one hχ S _ _)).trans
      ((hg _ _ (inBall_of_chi hN hc hχ S hL1 p.1 h0)).trans (le_max_left _ _))

/-- Functions which agree on the fields vanishing on the tree have the same integrand. -/
theorem integrand_congr (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g g' : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → E)
    (hg : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → g A B = g' A B) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)) =
      fun p => S.chi p.1 V • g' (S.Afld p.1 V) (S.Bfld V) := by
  funext p
  rw [hg _ _ fun e he => Lib.OneStep.Afld_tree hN hc S p.1 V e he]

theorem avg_congr (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g g' : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → E)
    (hg : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → g A B = g' A B) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.avg g V = S.avg g' V := by
  unfold EventSetting.avg
  rw [integrand_congr hN hc S g g' hg V]

theorem avgIntegrable_congr (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g g' : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → E)
    (hg : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → g A B = g' A B) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    M2.AvgIntegrable S g V ↔ M2.AvgIntegrable S g' V := by
  unfold M2.AvgIntegrable
  rw [integrand_congr hN hc S g g' hg V]

end YMFlow.M2.Proofs.HSEquation
