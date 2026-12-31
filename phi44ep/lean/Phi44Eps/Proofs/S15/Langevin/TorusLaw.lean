module

public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FiniteLangevin.Main
import Phi44Eps.Proofs.S15.Langevin.Moments
import Phi44Eps.Proofs.S15.Langevin.PathSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The dynamics on a torus has one law

The target is `torusDynamicsLawUnique` (`paper/phi44eps.tex`, line 5673). For `g < ∞` the law on the torus is the law with the density proportional to `e^{-H}`, so
`finiteLangevinReversible` applies. The law of the periodic field on `ℤ³` is the image of the law of the field on the torus. The solution on the torus is recovered from its periodic
continuation at the representatives of the sites, so uniqueness passes to the image.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

namespace TorusLimit

/-- For `g < ∞` the law on the torus is that of the finite system with the energy `H`. -/
private theorem torusLaw_eq (n : ℕ) [NeZero n] (ε : ℝ) {g : ℝ≥0∞} (hg : g < ⊤) (lam : ℝ) :
    torusLaw n ε g lam 0 0 = ferroLaw g 0 (-(Matrix.of (torusInteraction n ε) + Matrix.diagonal fun _ => lam)) 0 := by
  have h1 : torusMatrix n ε lam 0 = -(Matrix.of (torusInteraction n ε) + Matrix.diagonal fun _ => lam) := by
    ext x y
    simp only [torusMatrix, torusInteraction, Pi.zero_apply, add_zero, Matrix.neg_apply, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have h2 : singleSpin g (-lam) = singleSpin g 0 := by simp only [singleSpin, hg.ne, ite_false]
  simp only [torusLaw, ferroLaw, ferroPartition, ferroMeasure, h1, h2]

/-- The periodic continuation of a field on the torus. -/
@[expose] def periodicField (n : ℕ) (φ : TorusField n) : Field := fun x => φ (torusProj n x)

theorem continuous_periodicField (n : ℕ) : Continuous (periodicField n) := continuous_pi fun x => continuous_apply (torusProj n x)

theorem torusDynamics_reversible {ε : ℝ} {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) (n : ℕ) [NeZero n] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : TorusSite n → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField n}
    (h : IsLangevinFrom (torusInteraction n ε) lam g.toReal (torusLaw n ε g lam 0 0) W φ P) : IsStationaryProcess φ P ∧ IsReversibleProcess φ P := by
  rw [torusLaw_eq n ε hg'] at h
  exact (finiteLangevinReversible (TorusSite n) (Matrix.of (torusInteraction n ε)) lam g
    (Matrix.IsSymm.ext fun x y => by rw [Matrix.of_apply, Matrix.of_apply, torusInteraction, torusInteraction, ← neg_sub x y, torusKineticKernel_neg]) hg hg').1 Ω P W φ h

/-- The law of the paths exists and is unique. -/
private theorem exists_law {ε : ℝ} {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) (n : ℕ) [NeZero n] :
    ∃ Q : Measure C(ℝ≥0, Field), IsProbabilityMeasure Q ∧ ∀ Q', IsTorusDynamicsLaw ε g lam n Q' ↔ Q' = Q := by
  obtain ⟨Q₀, ⟨Ω, mΩ, P, W, φ, hP, hφ, Z, hZ, hZφ⟩, huniq⟩ := (finiteLangevinReversible (TorusSite n) (Matrix.of (torusInteraction n ε)) lam g
    (Matrix.IsSymm.ext fun x y => by rw [Matrix.of_apply, Matrix.of_apply, torusInteraction, torusInteraction, ← neg_sub x y, torusKineticKernel_neg]) hg hg').2
  rw [← torusLaw_eq n ε hg'] at hφ huniq
  let I : C(ℝ≥0, TorusField n) → C(ℝ≥0, Field) := fun u => (⟨periodicField n, continuous_periodicField n⟩ : C(TorusField n, Field)).comp u
  have hI : Measurable I := ContinuousMap.measurable_iff_eval.2 fun t => (continuous_periodicField n).measurable.comp (ContinuousMap.measurable_eval t)
  let R : C(ℝ≥0, Field) → C(ℝ≥0, TorusField n) := fun u =>
    (⟨fun ψ x => ψ (torusRep x), continuous_pi fun x => continuous_apply _⟩ : C(Field, TorusField n)).comp u
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun t =>
    (Measurable.of_eval fun x => measurable_pi_apply (torusRep x) : Measurable fun (ψ : Field) (x : TorusSite n) => ψ (torusRep x)).comp (ContinuousMap.measurable_eval t)
  have hZP : IsProbabilityMeasure Q₀ := by
    rw [← hZ.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hP
  refine ⟨Q₀.map I, (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 hZP, fun Q' => ⟨?_, ?_⟩⟩
  · rintro ⟨Ω', mΩ', P', W', φ', hP', hφ', Z', hZ', hZφ'⟩
    have hRZ : ∀ᵐ ω ∂P', ∀ t, R (Z' ω) t = φ' t ω := by
      filter_upwards [hZφ'] with ω hω t
      funext x
      change Z' ω t (torusRep x) = _
      rw [hω t]
      exact congrArg (φ' t ω) (torusProj_torusRep x)
    have h1 : P'.map (R ∘ Z') = Q₀ := huniq _ ⟨Ω', mΩ', P', W', φ', hP', hφ', R ∘ Z', ⟨hR.comp_aemeasurable hZ'.aemeasurable, rfl⟩, hRZ⟩
    rw [← hZ'.map_eq, ← h1, AEMeasurable.map_map_of_aemeasurable hI.aemeasurable (hR.comp_aemeasurable hZ'.aemeasurable)]
    refine Measure.map_congr ?_
    filter_upwards [hRZ, hZφ'] with ω h2 h3
    refine ContinuousMap.ext fun t => ?_
    rw [h3 t]
    exact funext fun x => (congrFun (h2 t) (torusProj n x)).symm
  · rintro rfl
    refine ⟨Ω, mΩ, P, W, φ, hP, hφ, I ∘ Z, ⟨hI.comp_aemeasurable hZ.aemeasurable, ?_⟩, ?_⟩
    · rw [← AEMeasurable.map_map_of_aemeasurable hI.aemeasurable hZ.aemeasurable, hZ.map_eq]
    · filter_upwards [hZφ] with ω hω t
      exact congrArg (periodicField n) (hω t)

end TorusLimit

open TorusLimit

/-- **The dynamics on a torus has one law**, and it is stationary and reversible (`Phi44Eps.TorusDynamicsLawUnique.Stmt`; paper, line 5673). -/
theorem torusDynamicsLawUnique : Phi44Eps.TorusDynamicsLawUnique.Stmt := by
  intro ε _ g hg hg' lam n
  obtain ⟨Q, hQ, h⟩ := exists_law (ε := ε) hg hg' lam n
  exact ⟨⟨⟨Q, hQ⟩, h⟩, fun Ω _ P _ W φ hφ => torusDynamics_reversible hg hg' lam n hφ⟩

end Phi44Eps.Proofs
