module

public import SigmaModel.Proofs.Euclid.Recursion.ResponseMoment
public import SigmaModel.Proofs.Euclid.Recursion.RootContraction
public import SigmaModel.Proofs.Euclid.Recursion.MeanCalculus
public import SigmaModel.Proofs.Euclid.Recursion.MeanMoments

/-!
# EuclidRootEstimate
P2:L2625–2641. Differentiate the finite-time mean with the initial measure held
fixed, use the labelled root chain rule and subtract the stationary bare jet.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel

noncomputable section

namespace EuclidRecursion

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
variable [Fintype κ] [DecidableEq κ] {d : ℕ}

omit [PseudoMetricSpace ι] in
/-- Derivatives of the fixed-initial-law mean pass under the integral. -/
private theorem flow_mean_partial (hn : EuclidNormalize.Stmt) (hu : EuclidParamUniformMoments.Stmt)
    (γ b : ℝ) (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) (X : EuclidParamFlow κ N)
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (θ : κ → ℝ) (hθ : θ ∈ U)
    (k : κ) (t : ℝ) (ht : 0 ≤ t) (J : List κ) :
    letI := N.space
    euclidParamPartial (euclidFlowMean b W N X θ k t) J θ =
      ∫ z : EuclidCoords ι d × N.Ω,
        euclidParamPartial (fun u => euclidJet W [k] [] u (X u z.2 z.1 t)) J θ
          ∂((euclidLaw b (W θ)).prod N.law) := by
  let := N.space
  let μ := euclidLaw b (W θ)
  let ν := μ.prod N.law
  let Z := EuclidCoords ι d × N.Ω
  let P (z : Z) (u : κ → ℝ) := X u z.2 z.1 t
  let : IsProbabilityMeasure μ := (hn d γ b (W θ) hb (hW.2.1 θ hθ)).2.2.1
  let : IsProbabilityMeasure N.law := hN.1
  let : IsProbabilityMeasure ν := inferInstance
  obtain ⟨ε,hε,hεU,hMom⟩ := hu d γ b U W N X hb hN hW hX θ hθ
  obtain ⟨δ,hδ,hδU,hpoly⟩ := hW.1.2.2 θ hθ
  let V := Metric.ball θ (min ε δ)
  have hVε : V ⊆ Metric.ball θ ε := Metric.ball_subset_ball (min_le_left _ _)
  have hVδ : V ⊆ Metric.ball θ δ := Metric.ball_subset_ball (min_le_right _ _)
  have hVU : V ⊆ U := hVε.trans hεU
  have hθV : θ ∈ V := Metric.mem_ball_self (lt_min hε hδ)
  have hV : IsOpen V := Metric.isOpen_ball
  have hPm (u : κ → ℝ) (_hu : u ∈ V) : Measurable (P · u) :=
    hX.1.comp (show Measurable (fun z : Z => (u,z.2,z.1,t)) by dsimp [Z]; fun_prop)
  have hPs (z : Z) : ContDiffOn ℝ (⊤ : ℕ∞) (P z) U := hX.2.2 z.2 z.1 t ht
  have hM (J : List κ) (q : ℝ≥0) (_hq : 1 ≤ q) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ V, ∀ c : EuclidCoord ι d,
        MemLp (fun z => euclidParamPartial (fun w => P z w c) J u) (↑q) ν ∧
        euclidLp ν q (fun z => euclidParamPartial (fun w => P z w c) J u) ≤ C := by
    obtain ⟨C,hC,hM⟩ := hMom J (max q 2) (le_max_right _ _)
    refine ⟨C,hC,fun u hu c => ?_⟩
    have h := hM u (hVε hu) t c ht
    have hq' : (q : ℝ≥0∞) ≤ ((max q 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_max_left q 2
    exact ⟨h.1.mono_exponent hq',
      (ENNReal.toReal_mono h.1.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le hq')).trans h.2⟩
  let F (u : κ → ℝ) (z : Z) := euclidJet W [k] [] u (P z u)
  have hFs (z : Z) : ContDiffOn ℝ (⊤ : ℕ∞) (F · z) V := by
    exact ((mixed_smooth hW.1.1 hW.1.2.1 [Sum.inl k]).comp
      (contDiffOn_id.prodMk (hPs z)) (fun u hu => ⟨hu,Set.mem_univ _⟩)).mono hVU
  have hFm (u : κ → ℝ) (hu : u ∈ V) : Measurable (F u) :=
    (jet_continuous hW.1 (hVU hu) [k] []).measurable.comp (hPm u hu)
  have hMom' := uniform_composed_moments P hW.1 hVU hPm hM
    (fun J => by
      obtain ⟨C,n,hC,h⟩ := hpoly J
      exact ⟨C,n,hC,fun u hu z => h u (hVδ hu) z⟩) hPs k
  exact partial_integral hV F hFs hFm hMom' J θ hθV

private theorem root_of_response (hn : EuclidNormalize.Stmt) (hi : EuclidFlowInvariant.Stmt)
    (hu : EuclidParamUniformMoments.Stmt) (hr : EuclidResponseMoment.Stmt) :
    EuclidRootEstimate.Stmt := by
  intro ι κ _ _ _ _ _ d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA t ht
  let := N.space
  let μ := euclidLaw b (W θ)
  let ν := μ.prod N.law
  let Z := EuclidCoords ι d × N.Ω
  let P (z : Z) (u : κ → ℝ) := X u z.2 z.1 t
  have hpot := hW.2.1 θ hθ
  let : IsProbabilityMeasure μ := (hn d γ b (W θ) hb hpot).2.2.1
  let : IsProbabilityMeasure N.law := hN.1
  let : IsProbabilityMeasure ν := inferInstance
  have hstat : MeasurePreserving (fun z : Z => P z θ) ν μ :=
    ⟨hX.1.comp (show Measurable (fun z : Z => (θ,z.2,z.1,t)) by dsimp [Z]; fun_prop),
      hi d γ b (W θ) N (X θ) hb hN hpot (hX.2.1 θ hθ) t ht⟩
  rw [flow_mean_partial hn hu γ b U W N X hb hN hW hX θ hθ _ t ht]
  have hbare : (∫ z, euclidJet W (List.ofFn label) [] θ (P z θ) ∂ν) =
      ∫ z, euclidJet W (List.ofFn label) [] θ z ∂μ :=
    by
      have hj := (jet_continuous hW.1 hθ (List.ofFn label) []).measurable
      rw [← hstat.map_eq]
      exact (integral_map hstat.measurable.aemeasurable hj.aestronglyMeasurable).symm
  rw [← hbare]
  exact integrated_root W θ label A P (euclidKernel γ a M) U hW.1 hθ
    (fun z => (hX.2.2 z.2 z.1 t ht).contDiffAt (hW.1.1.mem_nhds hθ))
    (fun x y => mul_nonneg (div_nonneg (by norm_num) hpot.1.le) (Real.exp_pos _).le) hA.1
    (fun D C h1 h2 => stationary_jet hstat hA D C h1 h2)
    (fun E hEm hE c => by
      simpa only [responseP] using
        hr d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA E m hE hEm hEm t c ht)

end EuclidRecursion

theorem EuclidRootEstimate.proof_of
    (hi : EuclidFlowInvariant.Stmt) (hd : EuclidParamDuhamel.Stmt)
    (hu : EuclidParamUniformMoments.Stmt) : EuclidRootEstimate.Stmt :=
  EuclidRecursion.root_of_response EuclidNormalize.proof hi hu
    (EuclidResponseMoment.proof_of hi hd hu)

end

end SigmaModel
