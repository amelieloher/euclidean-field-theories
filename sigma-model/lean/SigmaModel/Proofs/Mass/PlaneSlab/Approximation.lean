module

public import SigmaModel.Proofs.Mass.PlaneSlab.Orthogonal
public import SigmaModel.Defs.Mass.Plane
public import SigmaModel.Statements.Bg.Laws.Basic

/-! Supported local approximations, including the invariant sector, at L6623. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassPlaneSlab

private theorem measurable_rotation {ι : Type} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (rotConfig (ι := ι) g) := by
  apply Measurable.of_eval
  intro x
  exact ((g.continuous.comp continuous_subtype_val).subtype_mk _).measurable.comp
    (measurable_pi_apply x)

private theorem marginal_rotation {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    (A : Set (Site 0 0)) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : MeasurePreserving (rotConfig g) μ μ) :
    MeasurePreserving (rotConfig (ι := A) g)
      (μ.map (fun q x => q x)) (μ.map (fun q x => q x)) := by
  let r : Config (Site 0 0) n → Config A n := fun q x => q x
  have hr : Measurable r := Measurable.of_eval fun x => measurable_pi_apply x.1
  refine ⟨measurable_rotation g, ?_⟩
  change Measure.map (rotConfig g) (Measure.map r μ) = Measure.map r μ
  rw [Measure.map_map (measurable_rotation g) hr]
  change Measure.map (r ∘ rotConfig g) μ = _
  rw [← Measure.map_map hr hg.measurable, hg.map_eq]

private theorem marginal_invariant {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    {A : Set (Site 0 0)} {F : Config (Site 0 0) n → ℝ}
    {f : Config A n → ℝ} (hf : Measurable f)
    (hF : F =ᵐ[μ] fun q => f fun x => q x)
    (hg : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig g) μ μ)
    (hi : MassInvariantAE μ F) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (fun q => f (rotConfig g q)) =ᵐ[μ.map (fun q (x : A) => q x)] f := by
  let r : Config (Site 0 0) n → Config A n := fun q x => q x
  have hr : Measurable r := Measurable.of_eval fun x => measurable_pi_apply x.1
  apply (ae_map_iff hr.aemeasurable
    (measurableSet_eq_fun (hf.comp (measurable_rotation g)) hf)).2
  filter_upwards [hF, (hg g).quasiMeasurePreserving.ae_eq_comp hF, hi g]
    with q hq hrot hI
  change f (r (rotConfig g q)) = f (r q)
  exact hrot.symm.trans (hI.trans hq)

/-- Approximate an a.e. supported square-integrable test by bounded continuous
finite-coordinate tests on the same support, with pointwise invariance when requested. -/
theorem supported_approximation {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    [IsFiniteMeasure μ]
    (hμ : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig g) μ μ)
    (A : Set (Site 0 0)) {F : Config (Site 0 0) n → ℝ}
    (hF : MemLp F 2 μ) (hA : MassSupportedAE μ A F)
    (sector : Bool) (hI : sector = true → MassInvariantAE μ F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Config (Site 0 0) n → ℝ,
      Continuous P ∧ (∃ C, ∀ q, |P q| ≤ C) ∧
      (∃ I : Finset (Site 0 0), (∀ x ∈ I, x ∈ A) ∧ DependsOn P (I : Set _)) ∧
      (sector = true → IsOInvariant P) ∧
      eLpNorm (P - F) 2 μ < ENNReal.ofReal ε := by
  classical
  obtain ⟨f, hf, he⟩ := hA
  let r : Config (Site 0 0) n → Config A n := fun q x => q x
  have hr : Measurable r := Measurable.of_eval fun x => measurable_pi_apply x.1
  let ν := μ.map r
  have hp : MeasurePreserving r μ ν := ⟨hr, rfl⟩
  have hfm : MemLp f 2 ν :=
    (memLp_map_measure_iff hf.aestronglyMeasurable hr.aemeasurable).2 (hF.ae_eq he)
  obtain ⟨I, p, hpε⟩ := Bg.PolyDense.proof A ℝ n ν f hfm ε hε
  have hex : ∃ p' : MvPolynomial (I × Fin n) ℝ,
      (sector = true → ∀ g q, Bg.spinPolynomial I p' (rotConfig g q) =
        Bg.spinPolynomial I p' q) ∧
      eLpNorm (fun q => Bg.spinPolynomial I p' q - f q) 2 ν < ENNReal.ofReal ε := by
    by_cases hs : sector = true
    · obtain ⟨p', hi, hle⟩ := invariant_polynomial ν
        (fun g => marginal_rotation A g (hμ g)) f hfm
        (marginal_invariant hf he hμ (hI hs)) I p
      exact ⟨p', fun _ => hi, hle.trans_lt hpε⟩
    · exact ⟨p, fun h => False.elim (hs h), hpε⟩
  obtain ⟨p', hInv, hPε⟩ := hex
  let P := Bg.spinPolynomial I p' ∘ r
  have hcont : Continuous (Bg.spinPolynomial I p' : Config A n → ℝ) :=
    Bg.PolyDense.continuous_spinPolynomial I p'
  have hP : Continuous P := hcont.comp (continuous_pi fun x => continuous_apply x.1)
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · let C : C(Config (Site 0 0) n, ℝ) := ⟨P, hP⟩
    exact ⟨‖C‖, fun q => by simpa [C, Real.norm_eq_abs] using C.norm_coe_le_norm q⟩
  · refine ⟨I.image Subtype.val, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.2
    · intro q q' h
      change Bg.spinPolynomial I p' (r q) = Bg.spinPolynomial I p' (r q')
      unfold Bg.spinPolynomial
      apply congrArg (fun v : I × Fin n → ℝ => p'.eval v)
      funext i
      rw [show r q i.1 = r q' i.1 from
        h i.1.1 (Finset.mem_image.mpr ⟨i.1, i.1.2, rfl⟩)]
  · intro hs g q
    exact hInv hs g (r q)
  · have hnorm := eLpNorm_comp_measurePreserving (p := 2)
      (hcont.aestronglyMeasurable.sub hfm.aestronglyMeasurable) hp
    calc
      eLpNorm (P - F) 2 μ = eLpNorm ((fun q => Bg.spinPolynomial I p' q - f q) ∘ r) 2 μ :=
        eLpNorm_congr_ae (he.mono fun q hq => by simp [P, Function.comp_def, hq]; rfl)
      _ = _ := hnorm
      _ < _ := hPε

end SigmaModel.MassPlaneSlab
