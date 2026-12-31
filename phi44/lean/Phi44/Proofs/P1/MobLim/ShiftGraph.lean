module

public import Phi44.Defs.P1b.Gradient
public import Phi44.Defs.S9.FiniteVolume

/-!
# Lattice translations of the closed gradient

The covariance of the gradient under spatial translations is used at
paper line 5019.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.MobLim

private noncomputable def shiftSequence {E : Type*} [NormedAddCommGroup E]
    (a : Site) (v : lp (fun _ : Site => E) 2) : lp (fun _ : Site => E) 2 :=
  ⟨fun x => v (x - a), by
    apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2
    exact (Equiv.addRight (-a)).summable_iff.2
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 v.property)⟩

/-- Shift of a square-summable sequence by a lattice site. -/
public noncomputable def realShift (a : Site) : Ell2 →ₗᵢ[ℝ] Ell2 where
  toFun := shiftSequence a
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' v := by
    change ‖shiftSequence a v‖ = ‖v‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact (Equiv.addRight (-a)).tsum_eq (fun x : Site => ‖v x‖ ^ (2 : ℝ≥0∞).toReal)

/-- The shift pulls the coefficient at x back to x − a. -/
public theorem realShift_apply (a x : Site) (v : Ell2) :
    (realShift a v : Site → ℝ) x = v (x - a) := by
  rfl

variable {μ : Measure Field}

/-- Shift by a acts on the translation-invariant field law. -/
public theorem fieldShift_preserving (hμ : IsTranslationInvariant μ) (a : Site) :
    MeasurePreserving (shiftField a) μ μ :=
  ⟨Measurable.of_eval fun x => measurable_pi_apply (x + a), hμ a⟩

/-- Pullback of a scalar observable by the spatial translation. -/
public noncomputable def shiftObservable (hμ : IsTranslationInvariant μ) (a : Site) :
    L2 μ →ₗᵢ[ℝ] L2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftField a) (fieldShift_preserving hμ a)

/-- Formula for the translated scalar representative. -/
public theorem shiftObservable_ae (hμ : IsTranslationInvariant μ) (a : Site) (F : L2 μ) :
    shiftObservable hμ a F =ᵐ[μ] (F : Field → ℝ) ∘ shiftField a :=
  Lp.coeFn_compMeasurePreserving F (fieldShift_preserving hμ a)

/-- Translation of a real point mass. -/
public theorem realShift_single (a x : Site) : realShift a (lp.single 2 x 1) = lp.single 2 (a + x) 1 := by
  classical
  ext y
  rw [realShift_apply]
  by_cases h : y = a + x
  · subst y
    simp [add_comm a x]
  · have hy : y - a ≠ x := fun he => h (by simpa only [add_comm] using (sub_eq_iff_eq_add).1 he)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hy]

/-- Translation of a vector observable also shifts the vector index. -/
public noncomputable def shiftVector (hμ : IsTranslationInvariant μ) (a : Site) :
    VecL2 μ →L[ℝ] VecL2 μ :=
  ((realShift a).toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (shiftField a) (fieldShift_preserving hμ a)).toContinuousLinearMap

/-- Formula for the translated vector representative. -/
public theorem shiftVector_ae (hμ : IsTranslationInvariant μ) (a : Site) (V : VecL2 μ) :
    shiftVector hμ a V =ᵐ[μ] fun φ => realShift a (V (shiftField a φ)) := by
  filter_upwards [(realShift a).toContinuousLinearMap.coeFn_compLpL
    (Lp.compMeasurePreserving (shiftField a) (fieldShift_preserving hμ a) V),
    Lp.coeFn_compMeasurePreserving V (fieldShift_preserving hμ a)] with φ h₁ h₂
  exact h₁.trans (congrArg (realShift a) h₂)

private theorem partial_shift (a x : Site) (F : Field → ℝ) (φ : Field) :
    spinPartial (F ∘ shiftField a) x φ = spinPartial F (x - a) (shiftField a φ) := by
  classical
  unfold spinPartial
  congr 1
  funext r
  apply congrArg F
  funext y
  by_cases h : y = x - a
  · subst y
    simp [shiftField]
  · have hy : y + a ≠ x := fun he => h (eq_sub_of_add_eq he)
    simp [shiftField, Function.update_of_ne hy, Function.update_of_ne h]

private theorem cylinderGraph_shift (hμ : IsTranslationInvariant μ) (a : Site)
    {p : L2 μ × VecL2 μ} (hp : p ∈ cylinderGraph μ) :
    (shiftObservable hμ a p.1, shiftVector hμ a p.2) ∈ cylinderGraph μ := by
  obtain ⟨F, ⟨n, xs, f, hf, hc, hF⟩, hL, hV⟩ := hp
  have hpres := fieldShift_preserving hμ a
  refine ⟨F ∘ shiftField a, ⟨n, fun i => xs i + a, f, hf, hc, ?_⟩, ?_, ?_⟩
  · rw [hF]
    rfl
  · exact (Lp.coeFn_compMeasurePreserving _ hpres).trans (hpres.quasiMeasurePreserving.ae_eq_comp hL)
  · filter_upwards [shiftVector_ae hμ a p.2, hpres.quasiMeasurePreserving.tendsto_ae.eventually hV] with φ hφ hh x
    change (↑(shiftVector hμ a p.2 φ) : Site → ℝ) x = _
    rw [hφ, realShift_apply, hh, partial_shift]

/-- Simultaneous translation of an observable and its gradient preserves the
closed gradient graph. -/
public theorem gradGraph_shift (hμ : IsTranslationInvariant μ) (a : Site)
    {p : L2 μ × VecL2 μ} (hp : p ∈ gradGraph μ) :
    (shiftObservable hμ a p.1, shiftVector hμ a p.2) ∈ gradGraph μ := by
  let A : (L2 μ × VecL2 μ) →L[ℝ] L2 μ × VecL2 μ :=
    ((shiftObservable hμ a).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((shiftVector hμ a).comp (ContinuousLinearMap.snd ℝ _ _))
  have hs : cylinderGraph μ ⊆ (gradGraph μ).comap A.toLinearMap := by
    intro q hq
    exact (Submodule.le_topologicalClosure _) (Submodule.subset_span (cylinderGraph_shift hμ a hq))
  have hspan := Submodule.span_le.2 hs
  have hc : IsClosed ((gradGraph μ).comap A.toLinearMap : Set (L2 μ × VecL2 μ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  exact closure_minimal hspan hc hp

end Phi44.Proofs.MobLim
