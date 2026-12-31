module

public import SigmaModel.Statements.Gap.Lower

/-!
# Assembly of t.gap.lower and t.gap
P2:L6236–6241, L6330–6331, L285–292. The upper bound is Paper 1 L444–451.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem assembleGapSmooth (higher : GapTorusHigher.Stmt) (three : GapTorusThree.Stmt)
    (plane : RelaxGapPlane.Stmt) : RelaxGapLower.Stmt := by
  intro n hn a ha
  have hTor : ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → a*rBeta n β ≤ R →
      ∀ (F : LocalFun (Site R R) n)
        (p : WithLp 2 (FunL2 (torusLaw β R R n) × FormL2 (torusLaw β R R n))),
        p.fst =ᵐ[torusLaw β R R n] F.val →
        p.snd =ᵐ[(torusLaw β R R n).prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 (torusLaw β R R n) p.fst ≤ C*tBeta n β*‖p.snd‖^2 := by
    by_cases h : n = 3
    · subst n
      obtain ⟨C,b,hC,hb,hf⟩ := three a ha
      exact ⟨C,b,hC,hb,fun β hβ R _ hR => hf β hβ R hR⟩
    · obtain ⟨C,b,hC,hb,hf⟩ := higher n (by omega) a ha
      exact ⟨C,b,hC,hb,fun β hβ R _ hR => hf β hβ R hR⟩
  obtain ⟨C,β₀,hC,hβ₀,hTor⟩ := hTor
  refine ⟨C,β₀,hC,hβ₀,fun β hβ R μ _ hμ => ?_⟩
  have hβpos := hβ₀.trans_le hβ
  have hT : 0 < tBeta n β := by unfold tBeta rBeta; positivity
  cases hμ with
  | torus R h3 hR => exact hTor β hβ R h3 hR
  | plane μ hpl =>
    exact plane n hn β (C*tBeta n β) hβpos (by positivity) ⌈a*rBeta n β⌉₊
      (fun R _ h3 hR => hTor β hβ R h3 (Nat.ceil_le.1 hR)) μ hpl

theorem assembleGapLower (higher : GapTorusHigher.Stmt) (three : GapTorusThree.Stmt)
    (plane : RelaxGapPlane.Stmt) (close : RelaxGapClosure.Stmt) : GapLower.Stmt := by
  intro n hn a ha
  obtain ⟨C,β₀,hC,hβ₀,h⟩ := assembleGapSmooth higher three plane n hn a ha
  refine ⟨C,β₀,hC,hβ₀,fun β hβ R μ _ hμ => ?_⟩
  have hβpos := hβ₀.trans_le hβ
  have hT : 0 < tBeta n β := by unfold tBeta rBeta; positivity
  exact close μ (C*tBeta n β) (by positivity) (h β hβ R μ hμ)

/-- The Range input is an immediate consequence of the full form-domain bound. -/
theorem gapLowerToRange (h : GapLower.Stmt) : RelaxGapLower.Stmt := by
  intro n hn a ha
  obtain ⟨C,β₀,hC,hβ₀,h⟩ := h n hn a ha
  refine ⟨C,β₀,hC,hβ₀,fun β hβ R μ _ hμ F p hF hD => ?_⟩
  apply h β hβ R μ hμ p
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F,hF,hD⟩)

/-- The full lower bound of Section 11 plus the invariant upper bound of
Paper 1, Theorem E. P2:L285–292. -/
theorem assembleGap (h : GapLower.Stmt) (upper : TheoremE.Stmt) : TheoremGap.Stmt := by
  intro n hn a ha
  obtain ⟨K,b₁,hK,hb₁,h⟩ := h n hn a ha
  obtain ⟨C,b₂,hb₂,hu⟩ := upper n hn a ha
  refine ⟨K⁻¹,max 1 C,max b₁ b₂,inv_pos.mpr hK,by positivity,
    hb₁.trans_le (le_max_left _ _),?_⟩
  intro β hβ R μ _ hμ
  have hb₁β := (le_max_left b₁ b₂).trans hβ
  have hb₂β := (le_max_right b₁ b₂).trans hβ
  have hβpos := hb₁.trans_le hb₁β
  have hT : 0 < tBeta n β := by unfold tBeta rBeta; positivity
  obtain ⟨h1,h2⟩ := hu β hb₂β R μ hμ
  refine ⟨?_,h1,h2.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_max_right _ _) hT.le))⟩
  unfold gap
  refine le_iInf fun p => le_iInf fun hp => le_iInf fun hv => ?_
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hv).mpr
  calc
    K⁻¹ / tBeta n β * varL2 μ p.fst = varL2 μ p.fst / (K*tBeta n β) := by field_simp
    _ ≤ ‖p.snd‖^2 := (div_le_iff₀ (mul_pos hK hT)).mpr
      (by simpa only [mul_comm] using h β hb₁β R μ hμ p hp)

/-- The remaining Section 11 inputs, plane transfer and Paper 1 upper bound
give the main theorem. The same lower estimate supplies the Range input. -/
theorem assembleGapMain (higher : GapTorusHigher.Stmt) (three : GapTorusThree.Stmt)
    (plane : RelaxGapPlane.Stmt) (close : RelaxGapClosure.Stmt)
    (upper : TheoremE.Stmt) : TheoremGap.Stmt :=
  assembleGap (assembleGapLower higher three plane close) upper

end SigmaModel
