module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.StartLaw
import KPZ.Proofs.SHF.Stationary.Proposition.StartIndep
import KPZ.Proofs.SHF.Stationary.Proposition.TorusLimit
import KPZ.Proofs.SHF.Stationary.Proposition.Product
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools
import KPZ.Proofs.SHF.Stationary.Proposition.Transfer

/-!
# Step 1 of Proposition 4.1: the joint limit of the initial measure and the kernels

`04-stationary.tex:136`. Along a further subsequence of every subsequence, the laws of
`ν^{(k)}_0` converge on the vague space (Prokhorov, `StartLaw.lean`) and the torus kernels
converge to a θ_*-limit point `Z` which is also the limit of the plane kernels with the same
parameters (`TorusLimit.lean`). Since `ν^{(k)}_0` is independent of the kernels after time `0`
(`StartIndep.lean`), the pair converges jointly to the product law (`Product.lean`): on
`Ω = (Radon measures) × Ω_Z`, `ν_0 = ω.1` and `Z` read on `ω.2`, which are independent. This is
(e.hypH) for `F = {0}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology KPZ.RandomMeasure
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- **Step 1 of Proposition 4.1** ((e.hypH) for `F = {0}`). Along a further subsequence `ψ` of
every subsequence `φ` there are, on one probability space, a random locally finite measure
`ν_0` and a θ_*-limit point `Z`, independent, such that `Z` is the limit of the plane kernels
along `φ ∘ ψ`, the torus kernels converge to `Z`, and `(ν^{(k)}_0, torus kernels)` converge
jointly to `(ν_0, Z)` (flow tests at nonnegative times). -/
public theorem start {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ν₀ : Ω → Measure Plane) (Z : Flow Ω),
      Measurable ν₀ ∧ (∀ ω, IsLocallyFiniteMeasure (ν₀ ω)) ∧ IsRandomFlow Z ∧
      IsLimitPoint η (thetaStar η) P Z ∧ IsLimitAlong η (S.eps ∘ (φ ∘ ψ)) (S.v ∘ (φ ∘ ψ)) P Z ∧
      Indep (measureSigma ν₀) (flowSigma Z Set.univ) P ∧
      FlowTendsto (fun k => S.P (φ (ψ k))) (fun k => S.kernels (φ (ψ k))) P Z ∧
      FddTendsto (fun k => S.P (φ (ψ k)))
        (fun k => basicObsOn {0} (fun t => S.measure (φ (ψ k)) t) (S.kernels (φ (ψ k)))) P
        (basicObsOn {0} (fun _ => ν₀) Z) := by
  have hside : ∀ k, 0 < S.side k := fun k => lt_of_lt_of_le (by norm_num) (hS.side_ge k)
  have hR : unitLength η (thetaStar η) ≠ 0 := by rw [unitLength_thetaStar]; exact one_ne_zero
  obtain ⟨ψ₁, hψ₁, μ, hμ⟩ := exists_tendsto_lawRadon hR S hside φ
  obtain ⟨ψ₂, hψ₂, ΩZ, mZ, PZ, hPZ, Z, hZr, hZlp, hZla, hZt⟩ := torusLimit hS (hφ.comp hψ₁)
  let P : Measure (PlaneRadonMeasure × ΩZ) := (μ : Measure PlaneRadonMeasure).prod PZ
  have hmp : MeasurePreserving Prod.snd P PZ := measurePreserving_snd
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, PlaneRadonMeasure × ΩZ, inferInstance, P, inferInstance,
    fun ω => (ω.1 : Measure Plane), flowComp Z Prod.snd,
    measurable_subtype_coe.comp measurable_fst, fun ω => ω.1.2,
    isRandomFlow_comp hZr measurable_snd, isLimitPoint_comp hZlp hmp, isLimitAlong_comp hZla hmp,
    ?_, flowTendsto_comp_limit hZt hmp, ?_⟩
  · -- independence of the two coordinates
    have h₀ : Indep (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) P :=
      (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (μ := (μ : Measure PlaneRadonMeasure))
        (ν := PZ) measurable_id measurable_id)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h₀ ?_) ?_
    · exact iSup₂_le fun q _ => ((measurable_flowPairings hZr.measurable q).comp
        (comap_measurable Prod.snd)).comap_le
    · exact (measurable_subtype_coe.comp (comap_measurable Prod.fst)).comap_le
  · -- the joint convergence
    have hX := fddTendsto_comp_index (fddTendsto_initial (hμ.comp hψ₂.tendsto_atTop))
      (fun q : {q : ℝ≥0 × C_c(Plane, ℝ) // q.1 ∈ ({0} : Set ℝ≥0)} => q.1.2)
    have hY := fddTendsto_comp_index hZt (fun q : FlowTestNonneg => q.1)
    have : Nonempty {q : ℝ≥0 × C_c(Plane, ℝ) // q.1 ∈ ({0} : Set ℝ≥0)} := ⟨⟨(0, 0), rfl⟩⟩
    have : Nonempty FlowTestNonneg := ⟨⟨⟨(0, 1, 0), zero_lt_one⟩, le_rfl⟩⟩
    have hsum := fddTendsto_sum_of_indepFun (fun k n j₁ j₂ =>
      indepFun_start hS (φ (ψ₁ (ψ₂ k))) n (fun i => (j₁ i).1.2) j₂) hX hY
    have e : ∀ k, basicObsOn {0} (fun t => S.measure (φ ((ψ₁ ∘ ψ₂) k)) t)
        (S.kernels (φ ((ψ₁ ∘ ψ₂) k))) =
        Sum.elim (fun q ω => measurePairing (S.measure (φ (ψ₁ (ψ₂ k))) 0 ω) q.1.2)
          (fun q ω => flowPairings (S.kernels (φ (ψ₁ (ψ₂ k)))) q.1 ω) := by
      intro k
      refine congrArg₂ Sum.elim ?_ rfl
      funext q ω
      change measurePairing (S.measure (φ (ψ₁ (ψ₂ k))) (q.1.1 : ℝ) ω) q.1.2 = _
      rw [Set.mem_singleton_iff.1 q.2, NNReal.coe_zero]
    simp only [e]
    exact hsum

end KPZ.SHF.StationaryProof
