module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.TheoremE.Reference
import KPZ.Proofs.SHF.TheoremE.Shrink
import KPZ.Proofs.SHF.TheoremE.Prelimit
import KPZ.Proofs.SHF.TheoremE.PartLimit

/-!
# Theorem E of the SHF paper (the continuum polymer) — tasks SHF-P65, SHF-P65b

`paper-shf/sections/01-introduction.tex:282-290` (`t.pol`), proofs `07-polymer.tex:67-72` ((b)) and
`07:123-129` ((c), (d)).

`KPZ.SHF.theoremE_partLimit : TheoremE.partLimit.Stmt` (Theorem E(a), `TheoremE/PartLimit.lean`,
and `KPZ.SHF.theoremE : TheoremE.Stmt` (Theorem E(b)-(d)).

`KPZ.SHF.theoremE_of : TheoremE.partLimit.Stmt → TheoremE.Stmt`: Theorem E(b)-(d) from Theorem
E(a), with no other premise.
* For a reference limit point (`θ = θ_*`, `b = 1`) this is `TheoremEProof.reference_bounds`
  (`TheoremE/Reference.lean`): the portmanteau theorem for the means of the polymers along the
  sequence of the limit point, `SampledPathTails` ((b)), Proposition 7.2 (`exit`, (c)) and
  `𝔯_{v_k}(T) → 𝔯_*(T)` (Proposition 2.4(i)).
* (d): a θ-limit point is `dilate R Z₀` with `R = R_*(θ)` and `Z₀` a reference limit point. The
  image of a polymer of `dilate R Z₀` (`b = R²`, time `T`) under `X ↦ (u ↦ R⁻¹ X_{R² u})` is a
  polymer of `Z₀` (`b = 1`, time `T/R²`) (`isPolymerOf_dilate`, pathwise from the definition
  (e.flow.gaps), as printed in `07:126`), `𝔯_θ(T) = R 𝔯_*(T/R²)` (`flowRadius_dilate`), and the
  exit events of radius `ρ` correspond to those of radius `R ρ`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

open TheoremEProof

/-- Theorem E(b)-(d) for the dilation `dilate R Z₀` of a reference limit point, from the
bounds for reference limit points. -/
theorem bounds_dilate {η : Mollifier} {C c T₀ : ℝ}
    (href : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
      ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1), 2 < T →
      ∀ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z₀ 1 T h Pol →
        (∀ z : ℝ, 0 ≤ z →
          ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1)))
              (strictExitEvent (z * flowRadius P Z₀ 1 T)) ∂P ≤
            ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
        (T₀ ≤ T →
          ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1)))
              (exitEvent (c * flowRadius P Z₀ 1 T)) ∂P ∧
          ENNReal.ofReal (c / 2) ≤
            P {ω | ENNReal.ofReal (c / 2) ≤
              (Pol ω : Measure (PathOn 1 (T - 1))) (exitEvent (c * flowRadius P Z₀ 1 T))}))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hZ₀ : IsRefLimitPoint η P Z₀) {R : ℝ} (hR : 0 < R) {T : ℝ} (h : R ^ 2 ≤ T - R ^ 2)
    (hT : 2 * R ^ 2 < T) {Pol : Ω → ProbabilityMeasure (PathOn (R ^ 2) (T - R ^ 2))}
    (hPol : IsPolymerOf P (dilate R Z₀) (R ^ 2) T h Pol) :
    (∀ z : ℝ, 0 ≤ z →
      ∫⁻ ω, (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2)))
          (strictExitEvent (z * flowRadius P (dilate R Z₀) (R ^ 2) T)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
    (T₀ * R ^ 2 ≤ T →
      ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2)))
          (exitEvent (c * flowRadius P (dilate R Z₀) (R ^ 2) T)) ∂P ∧
      ENNReal.ofReal (c / 2) ≤
        P {ω | ENNReal.ofReal (c / 2) ≤ (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2)))
          (exitEvent (c * flowRadius P (dilate R Z₀) (R ^ 2) T))}) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hT' : 2 < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    linarith
  have h' : (1 : ℝ) ≤ T / R ^ 2 - 1 := by linarith
  have hPol' := isPolymerOf_dilate hZ₀.1 hR h h' hPol
  obtain ⟨hb, hcc⟩ := href Ω P Z₀ hZ₀ (T / R ^ 2) h' hT' _ hPol'
  have hS := continuous_shrinkPath R T h
  have hstrict : ∀ ω ρ, (shrinkPolymer R T h Pol ω : Measure (PathOn 1 (T / R ^ 2 - 1)))
      (strictExitEvent ρ) = (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2)))
        (strictExitEvent (R * ρ)) := by
    intro ω ρ
    rw [coe_shrinkPolymer,
      Measure.map_apply hS.measurable (isOpen_strictExitEvent ρ).measurableSet,
      preimage_shrinkPath_strictExitEvent hR h]
  have hexit : ∀ ω ρ, (shrinkPolymer R T h Pol ω : Measure (PathOn 1 (T / R ^ 2 - 1)))
      (exitEvent ρ) = (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2))) (exitEvent (R * ρ)) := by
    intro ω ρ
    rw [coe_shrinkPolymer,
      Measure.map_apply hS.measurable (isClosed_exitEvent h' ρ).measurableSet,
      preimage_shrinkPath_exitEvent hR h]
  rw [flowRadius_dilate P Z₀ hR hT]
  refine ⟨fun z hz => ?_, fun hT₀ => ?_⟩
  · have := hb z hz
    have e : R * (z * flowRadius P Z₀ 1 (T / R ^ 2)) = z * (R * flowRadius P Z₀ 1 (T / R ^ 2)) := by
      ring
    simp_rw [hstrict, e] at this
    exact this
  · have hT₀' : T₀ ≤ T / R ^ 2 := by
      rw [le_div_iff₀ hR2]
      exact hT₀
    obtain ⟨h1, h2⟩ := hcc hT₀'
    have e : R * (c * flowRadius P Z₀ 1 (T / R ^ 2)) = c * (R * flowRadius P Z₀ 1 (T / R ^ 2)) := by
      ring
    simp_rw [hexit, e] at h1 h2
    exact ⟨h1, h2⟩

/-- **Theorem E(b)-(d) of the SHF paper, from Theorem E(a)** (`01-introduction.tex:282-290`,
`07-polymer.tex:67-72`, `07:123-129`). -/
public theorem theoremE_of (hA : TheoremE.partLimit.Stmt) : TheoremE.Stmt := by
  intro η
  obtain ⟨C, c, T₀, hC, hc, href⟩ := reference_bounds hA η
  refine ⟨C, c, T₀, hC, hc, ?_⟩
  intro θ Ω _ P _ Z hZ T h hT Pol hPol
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  exact bounds_dilate href hZ₀ (Real.exp_pos _) h hT hPol

/-- **Theorem E(a) of the SHF paper** (`01-introduction.tex:274-281`, `07-polymer.tex:47-65`):
along the sequence of a reference limit point, `(𝐏^{v_k}_T, K^1_{0,T}(0,0))` converges in law to
`(𝐏_T, K^{Z₀,1}_{0,T}(0,0))`. -/
public theorem TheoremE.partLimit.proof : TheoremE.partLimit.Stmt :=
  TheoremEProof.theoremE_partLimit

/-- **Theorem E(b)-(d) of the SHF paper** (`01-introduction.tex:282-290`), unconditionally. -/
public theorem TheoremE.proof : TheoremE.Stmt :=
  theoremE_of TheoremEProof.theoremE_partLimit

end KPZ.SHF
