module

public import SigmaModel.Proofs.Euclid.ParamMoments.ComposedJets
public import SigmaModel.Proofs.Euclid.ParamMoments.DerivativeLimit
public import SigmaModel.Proofs.Euclid.ParamMoments.StationaryLimit
public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets

/-!
# EuclidParamMeanLimit

P2:L2635. Contraction establishes convergence of the undifferentiated means;
local uniform higher integral moments pass every fixed derivative to the limit.
-/

public section

open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.ParamMoments

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {d : ℕ}

private theorem mixed_append (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (J L : List (κ ⊕ EuclidCoord ι d)) :
    euclidMixed (euclidMixed W J) L = euclidMixed W (L ++ J) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a <;> simp only [euclidMixed, List.cons_append, ih]

private theorem mixed_paramTest {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ} (hW : EuclidParamTest U W)
    (J : List (κ ⊕ EuclidCoord ι d)) : EuclidParamTest U (euclidMixed W J) := by
  refine ⟨hW.1, mixed_contDiffOn hW.1 hW.2.1 J, fun θ hθ => ?_⟩
  obtain ⟨r,hr,hrU,hB⟩ := hW.2.2 θ hθ
  exact ⟨r,hr,hrU, fun L => by rw [mixed_append]; exact hB (L++J)⟩

variable {U K : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
  {N : EuclidNoise ι d} {X : EuclidParamFlow κ N} {γ b : ℝ}

private theorem moving_test_measurable (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (k : κ) (θ : κ → ℝ) (hθ : θ ∈ U) (t : ℝ) :
    letI := N.space
    Measurable (fun q : EuclidCoords ι d × N.Ω =>
      euclidJet W [k] [] θ (X θ q.2 q.1 t)) := by
  let _ := N.space
  exact (mixed_continuous hW.1 [Sum.inl k] hθ).measurable.comp
    ((hX.2.1 θ hθ).1.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))

private theorem moving_test_smooth (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (k : κ) (t : ℝ) (ht : 0 ≤ t)
    (q : EuclidCoords ι d × N.Ω) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat)
      (fun u => euclidJet W [k] [] u (X u q.2 q.1 t)) U :=
  mixed_comp_contDiffOn hW.1 (hX.2.2 q.2 q.1 t ht) [Sum.inl k]

private theorem test_integral_family (inp : MomentInputs)
    (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidFamily U W γ) (hX : X.IsSolution N U W)
    (base : κ → ℝ) (hbase : base ∈ U) (k : κ) (t : ℝ) (ht : 0 ≤ t) :
    letI := N.space
    IntegralFamily ((euclidLaw b (W base)).prod N.law) U
      (fun u (q : EuclidCoords ι d × N.Ω) => euclidJet W [k] [] u (X u q.2 q.1 t)) := by
  let _ := N.space
  have hprob := (inp.normalize d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have hnp := hN.1
  refine ⟨hW.1.1, moving_test_smooth hW hX k t ht,
    fun u hu => moving_test_measurable hW hX k u hu t, fun θ hθ => ?_⟩
  obtain ⟨r,hr,hR⟩ := region_exists hW.1 θ hθ
  refine ⟨r,hr,Metric.ball_subset_closedBall.trans hR.subset,fun J => ?_⟩
  obtain ⟨C,hC,hCb⟩ := uniformLp_integral_bound
    (testJet_uniform inp hR hb hN hW hX base hbase k J)
  exact ⟨C,hC,fun u hu => hCb (⟨u,Metric.ball_subset_closedBall hu⟩,⟨t,ht⟩)⟩

private theorem flowMean_smooth (inp : MomentInputs)
    (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidFamily U W γ) (hX : X.IsSolution N U W)
    (base : κ → ℝ) (hbase : base ∈ U) (k : κ) (t : ℝ) (ht : 0 ≤ t) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (euclidFlowMean b W N X base k t) U := by
  let _ := N.space
  have hprob := (inp.normalize d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have hnp := hN.1
  exact meanJet_smooth (test_integral_family inp hb hN hW hX base hbase k t ht) []

private theorem flowMean_partial_bound (inp : MomentInputs) (hR : Region U W K)
    (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidFamily U W γ) (hX : X.IsSolution N U W)
    (base : κ → ℝ) (hbase : base ∈ U) (k : κ) (J : List κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ u ∈ K,
      ‖euclidParamPartial (euclidFlowMean b W N X base k t) J u‖ ≤ C := by
  let _ := N.space
  have hprob := (inp.normalize d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have hnp := hN.1
  obtain ⟨C,hC,hCb⟩ := uniformLp_integral_bound
    (testJet_uniform inp hR hb hN hW hX base hbase k J)
  refine ⟨C,hC,fun t ht u hu => ?_⟩
  have hIF := test_integral_family inp hb hN hW hX base hbase k t ht
  have heq := integral_partial_eq hIF J u (hR.subset hu)
  change euclidParamPartial (euclidFlowMean b W N X base k t) J u = _ at heq
  rw [heq]
  exact (norm_integral_le_integral_norm _).trans (hCb (⟨u,hu⟩,⟨t,ht⟩)).2

end

end SigmaModel.ParamMoments

namespace SigmaModel

/-- P2:L2635, convergence of all finite-time mean derivatives. -/
theorem EuclidParamMeanLimit.proof_of (hi : EuclidFlowInvariant.Stmt) (hd : EuclidParamDuhamel.Stmt) : EuclidParamMeanLimit.Stmt := by
  intro ι κ _ _ _ _ d γ b U W N X hb hN hW hX θ hθ k
  let inp : ParamMoments.MomentInputs :=
    ⟨EuclidNormalize.proof, EuclidExpectationDerivative.proof, hi,
      EuclidFlowContraction.proof, EuclidPropagatorExists.proof, hd⟩
  have hfs := ParamMoments.flowMean_smooth inp hb hN hW hX θ hθ k
  refine ⟨hfs, fun J => ?_⟩
  let g := fun u => ∫ z, euclidJet W [k] [] u z ∂euclidLaw b (W u)
  have htest : EuclidParamTest U (euclidJet W [k] []) :=
    ParamMoments.mixed_paramTest hW.1 [Sum.inl k]
  have hgs : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U :=
    (inp.expectation d γ b U W (euclidJet W [k] []) hb hW htest).1
  obtain ⟨r,hr,hR⟩ := ParamMoments.region_exists hW.1 θ hθ
  let V := Metric.ball θ r
  let K := Metric.closedBall θ r
  have hVU : V ⊆ U := Metric.ball_subset_closedBall.trans hR.subset
  apply ParamMoments.paramPartial_tendsto (V := V) Metric.isOpen_ball
    (fun t ht => (hfs t ht).mono hVU) (hgs.mono hVU) _ _ J θ (Metric.mem_ball_self hr)
  · intro L
    obtain ⟨C,hC,hCb⟩ := ParamMoments.flowMean_partial_bound inp hR hb hN hW hX θ hθ k L
    obtain ⟨D,hD⟩ := hR.compact.exists_bound_of_continuousOn
      ((ParamMoments.paramPartial_contDiffOn hW.1.1 hgs L).continuousOn.mono hR.subset)
    exact ⟨max C D, hC.trans (le_max_left _ _),
      fun t ht u hu => (hCb t ht u (Metric.ball_subset_closedBall hu)).trans (le_max_left _ _),
      fun u hu => (hD u (Metric.ball_subset_closedBall hu)).trans (le_max_right _ _)⟩
  · intro u hu
    have huU := hVU hu
    exact ParamMoments.stationary_mean_limit inp hb hN (hW.2.1 u huU)
      (hW.2.1 θ hθ) (hX.2.1 u huU)
      (EuclidFamilyJets.proof d U W hW.1 u huU [k] [])

end SigmaModel
