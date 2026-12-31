module

public import YMFlow.M2.Statements.Main

/-!
# t.xi.transfer: a slab witness with floor `a` gives `ξ ≥ 2h / log(8/a)`

Plan: centre `Hh` at its mean, use translation invariance (M1 Murp (i)) to
identify the covariance with `E[H · H ∘ sh]`, apply M1 LastStep, and pass to the supremum which
defines `correlationLength`.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.XiTransfer

open YMFlow

variable {N : ℕ}

/-- A continuous function of the field with values in `[0, 2]` is integrable. -/
private theorem integrable_of_bdd (μ : ProbabilityMeasure (Field ℤ (SU N)))
    {f : Field ℤ (SU N) → ℝ} (hc : Continuous f) (hb : ∀ U, 0 ≤ f U ∧ f U ≤ 2) :
    Integrable f (μ : Measure (Field ℤ (SU N))) :=
  Integrable.of_bound hc.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb U])

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.LinkRP.Stmt N) → (_root_.YMFlow.Murp.Stmt N) →
    (_root_.YMFlow.LastStep.Stmt N) → _root_.YMFlow.M2.XiTransfer.Stmt N := by
  intro N _ hMurp hLast _ β hβ L₂ hL₂ μ hμ h hh Hh hc hg hY hb a ha hcov
  have hP := hMurp β hβ L₂ hL₂ μ hμ
  set m := ∫ U, Hh U ∂(μ : Measure (Field ℤ (SU N))) with hm
  have hint := integrable_of_bdd μ hc hb
  have hm0 : 0 ≤ m := integral_nonneg fun U => (hb U).1
  have hm2 : m ≤ 2 := by
    have := integral_mono hint (integrable_const (2 : ℝ)) fun U => (hb U).2
    simpa using this
  set v : Pt ℤ := Pi.single 3 (4 * (h : ℤ))
  have hloc : IsLocalObservable Hh := ⟨hc, hY.choose, hY.choose_spec.2⟩
  have hshift : ∫ U, Hh (translate v U) ∂(μ : Measure (Field ℤ (SU N))) = m :=
    (hP.1 Hh hloc v).1
  have hcov' : ProbabilityTheory.covariance Hh (fun U => Hh (translate v U))
      (μ : Measure (Field ℤ (SU N))) =
      ∫ U, (Hh U - m) * (Hh (translate v U) - m) ∂(μ : Measure (Field ℤ (SU N))) := by
    unfold ProbabilityTheory.covariance
    rw [hshift]
  obtain ⟨Y, hYs, hYd⟩ := hY
  have hL := hLast μ hP h hh (fun U => Hh U - m) (hc.sub continuous_const)
    (fun g U => by simp only [hg g U])
    ⟨Y, hYs, fun U U' hUU => by simp only [hYd U U' hUU]⟩
    (fun U => by rw [abs_le]; constructor <;> linarith [hb U])
    (by rw [integral_sub hint (integrable_const m)]; simp [← hm])
    a ha (by rw [← hcov']; exact hcov)
  refine ⟨hL.1, ?_⟩
  have hlog : 0 < Real.log (8 / a) :=
    Real.log_pos (by rw [lt_div_iff₀ ha]; linarith [hL.1])
  have hX : 0 < 2 * (h : ℝ) / Real.log (8 / a) := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    positivity
  unfold correlationLength
  exact le_iSup₂ (f := fun (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X) => ENNReal.ofReal X)
    (2 * (h : ℝ) / Real.log (8 / a)) ⟨hX, hL.2 _ hX le_rfl⟩

end YMFlow.M2.Proofs.XiTransfer
