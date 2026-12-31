module

public import SigmaModel.Proofs.Mob.TrialGradient.Moments
public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality

/-! Conditional Jensen and exterior measurability for L5537–L5539. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobTrialGradientProof

theorem conditional_abs_error {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) {p : ℝ≥0} (hp : 1 ≤ p) {C : ℝ}
    (f g : Config (Site R R) n → ℝ) (hf : Continuous f) (hg : Measurable g)
    (hgb : ∃ K, ∀ q, ‖g q‖ ≤ K)
    (hgext : ∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → g η = g η')
    (hm : SpinLpLe (torusLaw β R R n) p (fun q => |f q - g q|) C) :
    MobExteriorBound (n := n) β Q (p : ℝ) C
      (fun η E => |(∫ q, f (glue Q q η) ∂condLaw β Q η) - g η| ≤ E) := by
  let F (η : Config (Site R R) n) := |f η - g η|
  have hF : Measurable F := by
    simpa only [F, ← Real.norm_eq_abs, Pi.sub_apply] using (hf.measurable.sub hg).norm
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨Kf, hKf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Kg, hKg⟩ := hgb
  have hFb : ∀ q, ‖F q‖ ≤ Kf + Kg := fun q => by
    simpa [F, Real.norm_eq_abs] using (abs_sub (f q) (g q)).trans
      (add_le_add (by simpa [Real.norm_eq_abs] using hKf q (Set.mem_univ q))
        (by simpa [Real.norm_eq_abs] using hKg q))
  have hc := CostTraceLow.conditional_moment hn β Q (p : ℝ) (by exact_mod_cast hp)
    F hF ⟨Kf+Kg, hFb⟩
  let E (η : Config (Site R R) n) := ∫ q, F (glue Q q η) ∂condLaw β Q η
  have glue_congr (η η' : Config (Site R R) n)
      (h : Set.EqOn η η' (Q : Set (Site R R))ᶜ) (q : Config Q n) :
      glue Q q η = glue Q q η' := by
    funext x
    by_cases hx : x ∈ Q
    · simp [glue, hx]
    · simp only [glue, hx]
      exact h hx
  refine ⟨E, hc.1, ?_, ?_, ?_⟩
  · intro η η' hη
    have hlaw : condLaw β Q η = condLaw β Q η' := by
      apply Bg.CondLawLocality.proof
      intro x hx
      exact hη hx.1
    unfold E
    rw [hlaw]
    congr 1
    funext q
    rw [glue_congr η η' hη q]
  · exact hc.2.trans (by simpa using hm.2)
  · filter_upwards [] with η
    let := isProbabilityMeasure_condLaw hn β Q η
    have hg' (q : Config Q n) : g (glue Q q η) = g η :=
      hgext _ _ (fun x hx => glue_of_notMem q η hx)
    have hfi : Integrable (fun q => f (glue Q q η)) (condLaw β Q η) :=
      (hf.comp (continuous_glue Q η)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine ⟨integral_nonneg fun _ => abs_nonneg _, ?_⟩
    unfold E F
    simp_rw [hg']
    have hsub := integral_sub hfi (integrable_const (g η))
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at hsub
    rw [← hsub]
    exact abs_integral_le_integral_abs

end SigmaModel.MobTrialGradientProof
