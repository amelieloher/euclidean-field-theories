module

public import SigmaModel.Proofs.Euclid.Pair.StationaryLimit
public import SigmaModel.Proofs.Euclid.Pair.Restart
public import SigmaModel.Proofs.Euclid.Pair.Moments
public import SigmaModel.Proofs.Euclid.Flow.Contraction
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# EuclidPairExists
P2:L2510, L2570. A joint stationary law is a limit of the synchronous
flow from the independent Gibbs marginals.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private def normFactor : ℝ≥0 :=
  (Fintype.card (EuclidCoord ι d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal

private def contractFactor (γ t : ℝ) : ℝ≥0 :=
  (Real.toNNReal (Real.exp (-γ*t))) * normFactor (ι := ι) (d := d)

private theorem flow_dist_contract {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (ξ : N.Ω) (t : ℝ) (ht : 0 ≤ t)
    (z u : EuclidCoords ι d) :
    dist (X ξ z t) (X ξ u t) ≤ (contractFactor (ι := ι) (d := d) γ t : ℝ) * dist z u := by
  let e : EuclidCoords ι d → EuclideanSpace ℝ (EuclidCoord ι d) := WithLp.toLp 2
  have h₁ := (PiLp.lipschitzWith_ofLp 2 (fun _ : EuclidCoord ι d => ℝ)).dist_le_mul
    (e (X ξ z t)) (e (X ξ u t))
  have h₂ := (PiLp.lipschitzWith_toLp 2 (fun _ : EuclidCoord ι d => ℝ)).dist_le_mul z u
  change dist (X ξ z t) (X ξ u t) ≤ (1 : ℝ) * dist (e (X ξ z t)) (e (X ξ u t)) at h₁
  rw [one_mul] at h₁
  have hc := EuclidFlowContraction.proof d γ b W N X hb hN hW hX ξ z u t ht
  have h₃ : dist (e (X ξ z t)) (e (X ξ u t)) ≤
      Real.exp (-γ*t) * dist (e z) (e u) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hc
  refine h₁.trans (h₃.trans ?_)
  change _ ≤ ((Real.exp (-γ*t)).toNNReal : ℝ) *
    (normFactor (ι := ι) (d := d) : ℝ) * dist z u
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)

omit [DecidableEq ι] in
private theorem factor_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (contractFactor (ι := ι) (d := d) γ n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hγ)).mpr tendsto_natCast_atTop_atTop)
  simpa only [contractFactor, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Function.comp_def, zero_mul] using h.mul_const
      (normFactor (ι := ι) (d := d) : ℝ)

end

end SigmaModel.EuclidPair

namespace SigmaModel

noncomputable section

theorem EuclidPairExists.proof_of (hInv : EuclidFlowInvariant.Stmt) : EuclidPairExists.Stmt := by
  intro ι _ _ d γ b W V N X Y hb hN hW hV hX hY
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  have : IsProbabilityMeasure (euclidLaw b W) :=
    (EuclidNormalize.proof d γ b W hb hW).2.2.1
  have : IsProbabilityMeasure (euclidLaw b V) :=
    (EuclidNormalize.proof d γ b V hb hV).2.2.1
  let μ : ProbabilityMeasure (EuclidCoords ι d) := ⟨euclidLaw b W, inferInstance⟩
  let ν : ProbabilityMeasure (EuclidCoords ι d) := ⟨euclidLaw b V, inferInstance⟩
  let η : ProbabilityMeasure N.Ω := ⟨N.law, inferInstance⟩
  let S := EuclidCoords ι d × EuclidCoords ι d
  let ρ : ProbabilityMeasure S := ⟨(μ : Measure _).prod (ν : Measure _), inferInstance⟩
  let F (t : ℝ) (p : S × N.Ω) := (X p.2 p.1.1 t, Y p.2 p.1.2 t)
  have hm (t : ℝ) : Measurable (F t) :=
    (EuclidPair.pair_measurable hX hY).comp (measurable_id.prodMk measurable_const)
  let K : ℝ → ℝ≥0 := EuclidPair.contractFactor (ι := ι) (d := d) γ
  have hK (t : ℝ) (ht : 0 ≤ t) (ξ : N.Ω) :
      LipschitzWith (K t) (fun z => F t (z,ξ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z u
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (EuclidPair.flow_dist_contract hb hN hW hX ξ t ht z.1 u.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (K t).coe_nonneg)
    · exact (EuclidPair.flow_dist_contract hb hN hV hY ξ t ht z.2 u.2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (K t).coe_nonneg)
  have hsem (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (q : ProbabilityMeasure S) :
      EuclidPair.advance η (F (s+t)) (hm (s+t)) q =
        EuclidPair.advance η (F t) (hm t) (EuclidPair.advance η (F s) (hm s) q) :=
    EuclidPair.advance_comp η (F s) (F t) (F (s+t)) (hm s) (hm t) (hm (s+t))
      (fun z => EuclidPair.pair_restart_law hW hV hN hX hY z.1 z.2 s t hs ht) q
  let r (n : ℕ) := EuclidPair.advance η (F n) (hm n) ρ
  have hμ (n : ℕ) : (r n).map Prod.fst = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, EuclidPair.advance_measure,
      Measure.map_map measurable_fst (hm n)]
    have hfst : Measurable (fun p : S × N.Ω => (p.1.1,p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have heq : (Prod.fst ∘ F n) = (fun p : EuclidCoords ι d × N.Ω => X p.2 p.1 n) ∘
        (fun p : S × N.Ω => (p.1.1,p.2)) := rfl
    rw [heq, ← Measure.map_map _ hfst]
    · change (((ρ : Measure S).prod N.law).map (Prod.map Prod.fst id)).map _ = euclidLaw b W
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
      change ((((euclidLaw b W).prod (euclidLaw b V)).map Prod.fst).prod N.law).map _ =
        euclidLaw b W
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact hInv d γ b W N X hb hN hW hX n (Nat.cast_nonneg _)
    · exact (EuclidPair.flow_measurable hX n).comp measurable_swap
  have hν (n : ℕ) : (r n).map Prod.snd = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, EuclidPair.advance_measure,
      Measure.map_map measurable_snd (hm n)]
    have hsnd : Measurable (fun p : S × N.Ω => (p.1.2,p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have heq : (Prod.snd ∘ F n) = (fun p : EuclidCoords ι d × N.Ω => Y p.2 p.1 n) ∘
        (fun p : S × N.Ω => (p.1.2,p.2)) := rfl
    rw [heq, ← Measure.map_map _ hsnd]
    · change (((ρ : Measure S).prod N.law).map (Prod.map Prod.snd id)).map _ = euclidLaw b V
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
      change ((((euclidLaw b W).prod (euclidLaw b V)).map Prod.snd).prod N.law).map _ =
        euclidLaw b V
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact hInv d γ b V N Y hb hN hV hY n (Nat.cast_nonneg _)
    · exact (EuclidPair.flow_measurable hY n).comp measurable_swap
  obtain ⟨r₀,a,ha,hr,hμ₀,hν₀⟩ := EuclidPair.coupling_subsequence μ ν r hμ hν
  refine ⟨r₀, ⟨congrArg ProbabilityMeasure.toMeasure hμ₀,
    congrArg ProbabilityMeasure.toMeasure hν₀⟩, inferInstance, ?_⟩
  intro t ht
  have hh := EuclidPair.cluster_stationary η F hm K hK
    (EuclidPair.factor_tendsto (ι := ι) (d := d) hW.1) hsem ρ r₀ ha hr t ht
  exact (EuclidPair.advance_measure η (F t) (hm t) r₀).symm.trans
    (congrArg ProbabilityMeasure.toMeasure hh)

end

end SigmaModel
