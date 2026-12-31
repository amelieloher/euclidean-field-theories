module

public import SigmaModel.Proofs.Euclid.VectorHeat.PairRestart
public import SigmaModel.Proofs.Euclid.VectorHeat.RestartDerivative
public import SigmaModel.Proofs.Euclid.Heat.Semigroup
public import SigmaModel.Statements.Euclid.Covariance
public import SigmaModel.Proofs.Euclid.Flow.Regularity
public import SigmaModel.Proofs.Euclid.Flow.Jacobian

/-!
# EuclidVectorHeatSemigroup
P2:L2581–2584, L2616–2620.
Differentiate the two-trajectory restart identity in the second starting point,
keeping the test evaluated on the first trajectory.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace SigmaModel

namespace EuclidVectorHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {γ b : ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
variable {W : EuclidCoords ι d → ℝ}

private theorem flow_eval_measurable (hX : X.IsSolution N W) (t : ℝ) :
    letI := N.space
    Measurable (fun p : N.Ω × EuclidCoords ι d => X p.1 p.2 t) :=
  hX.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem propagator_eval_measurable :
    letI := N.space
    ∀ (G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d),
      G.IsSolution W (fun p => X p.1 p.2) → ∀ t e c,
      Measurable (fun p : N.Ω × EuclidCoords ι d => G p t 0 e c) := by
  let _ := N.space
  intro G hG t e c
  exact (measurable_pi_apply c).comp ((measurable_pi_apply e).comp
    (hG.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))))

private theorem restart_weight_derivative (hr : EuclidFlowRegularity.Stmt)
    (hj : EuclidFlowJacobian.Stmt) (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ z s t, 0 ≤ s → 0 ≤ t → ∀ e c,
        (Integrable (fun ξ => G (ξ,z) (s+t) 0 e c * f (X ξ z (s+t))) N.law) ∧
        (Integrable (fun p : N.Ω × N.Ω =>
          (∑ k, G (p.1,z) s 0 k c * G (p.2,X p.1 z s) t 0 e k) *
            f (X p.2 (X p.1 z s) t)) (N.law.prod N.law)) ∧
        (∫ ξ, G (ξ,z) (s+t) 0 e c * f (X ξ z (s+t)) ∂N.law) =
          ∫ p : N.Ω × N.Ω,
            (∑ k, G (p.1,z) s 0 k c * G (p.2,X p.1 z s) t 0 e k) *
              f (X p.2 (X p.1 z s) t) ∂N.law.prod N.law := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG z s t hs ht e c
  let A (ξ : N.Ω) (h : ℝ) := X ξ (z + h • Pi.single c 1) (s+t) e
  let B (p : N.Ω × N.Ω) (h : ℝ) := X p.2 (X p.1 (z + h • Pi.single c 1) s) t e
  let U ξ := X ξ z (s+t)
  let V (p : N.Ω × N.Ω) := X p.2 (X p.1 z s) t
  have hU : Measurable U := (flow_eval_measurable hX (s+t)).comp
    (measurable_id.prodMk measurable_const)
  have hV : Measurable V := (flow_eval_measurable hX t).comp (measurable_snd.prodMk
    ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const)))
  have hAm h : Measurable (fun ξ => A ξ h) := (measurable_pi_apply e).comp
    ((flow_eval_measurable hX (s+t)).comp (measurable_id.prodMk measurable_const))
  have hBm h : Measurable (fun p => B p h) := (measurable_pi_apply e).comp
    ((flow_eval_measurable hX t).comp (measurable_snd.prodMk
      ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const))))
  have hUf : Integrable (fun ξ => f (U ξ)) N.law :=
    EuclidHeatTools.flow_test_integrable hr hb hN hW hX hf z (s+t) (add_nonneg hs ht)
  have he := EuclidHeatTools.flow_restart_law hW hN hX z s t hs ht
  have hmap : Integrable f (N.law.map U) :=
    (integrable_map_measure hf.1.continuous.aestronglyMeasurable hU.aemeasurable).2 hUf
  have hVf : Integrable (fun p => f (V p)) (N.law.prod N.law) := by
    apply (integrable_map_measure hf.1.continuous.aestronglyMeasurable hV.aemeasurable).1
    change Integrable f ((N.law.prod N.law).map V)
    rw [← he]
    exact hmap
  have hGm u i j : Measurable (fun ξ => G (ξ,z) u 0 i j) :=
    (propagator_eval_measurable G hG u i j).comp (measurable_id.prodMk measurable_const)
  have hGm' i j : Measurable (fun p : N.Ω × N.Ω => G (p.2,X p.1 z s) t 0 i j) :=
    (propagator_eval_measurable G hG t i j).comp (measurable_snd.prodMk
      ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const)))
  have hAl (ξ : N.Ω) : LipschitzWith 1 (A ξ) := line_lipschitz _
    (flow_nonexpansive hb hN hW hX ξ (add_nonneg hs ht)) z c e
  have hBl (p : N.Ω × N.Ω) : LipschitzWith 1 (B p) := by
    apply line_lipschitz (fun w => X p.2 (X p.1 w s) t) _ z c e
    intro u v
    exact (flow_nonexpansive hb hN hW hX p.2 ht _ _).trans
      (flow_nonexpansive hb hN hW hX p.1 hs _ _)
  obtain ⟨hiA, hdA⟩ := weighted_derivative hAm (hGm (s+t) e c)
    (hf.1.continuous.measurable.comp hU) hUf hAl
    (fun ξ => flow_line_derivative hr hj hb hN hW hX G hG ξ z (s+t) (add_nonneg hs ht) c e)
  obtain ⟨hiB, hdB⟩ := weighted_derivative hBm
    (Finset.measurable_sum _ fun k _ => ((hGm s k c).comp measurable_fst).mul (hGm' e k))
    (hf.1.continuous.measurable.comp hV) hVf hBl
    (fun p => composed_flow_line_derivative hr hj hb hN hW hX G hG p.1 p.2 z s t hs ht c e)
  refine ⟨hiA, hiB, hdA.unique ?_⟩
  have hEq : (fun h => ∫ ξ, (A ξ h - A ξ 0) * f (U ξ) ∂N.law) =
      (fun h => ∫ p, (B p h - B p 0) * f (V p) ∂N.law.prod N.law) := by
    funext h
    let J (p : EuclidCoords ι d × EuclidCoords ι d) := (p.2 e - p.1 e) * f p.1
    have hJ : Continuous J := (((continuous_apply e).comp continuous_snd).sub
      ((continuous_apply e).comp continuous_fst)).mul (hf.1.continuous.comp continuous_fst)
    have hl : Measurable (fun ξ => (U ξ, X ξ (z + h • Pi.single c 1) (s+t))) :=
      hU.prodMk ((flow_eval_measurable hX (s+t)).comp (measurable_id.prodMk measurable_const))
    have hr' : Measurable (fun p : N.Ω × N.Ω =>
        (V p, X p.2 (X p.1 (z + h • Pi.single c 1) s) t)) :=
      hV.prodMk ((flow_eval_measurable hX t).comp (measurable_snd.prodMk
        ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const))))
    have h := congrArg (fun μ => ∫ y, J y ∂μ)
      (flow_pair_restart_law hW hN hX z (z+h • Pi.single c 1) s t hs ht)
    rw [integral_map hl.aemeasurable hJ.aestronglyMeasurable,
      integral_map hr'.aemeasurable hJ.aestronglyMeasurable] at h
    simpa [J, A, B, U, V, zero_smul] using h
  change HasDerivAt (fun h => ∫ ξ, (A ξ h - A ξ 0) * f (U ξ) ∂N.law) _ 0
  rw [hEq]
  exact hdB

/-- Every entry of the initial-value Jacobian has magnitude at most one,
by the synchronous contraction. -/
theorem propagator_entry_le_one (hr : EuclidFlowRegularity.Stmt)
    (hj : EuclidFlowJacobian.Stmt) (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ ξ z t, 0 ≤ t → ∀ e c, ‖G (ξ,z) t 0 e c‖ ≤ 1 := by
  let _ := N.space
  intro G hG ξ z t ht e c
  have h := norm_deriv_le_of_lipschitz
    (line_lipschitz _ (flow_nonexpansive hb hN hW hX ξ ht) z c e) (x₀ := 0)
  rwa [(flow_line_derivative hr hj hb hN hW hX G hG ξ z t ht c e).deriv] at h

end EuclidVectorHeatTools

open EuclidVectorHeatTools

private theorem vector_semigroup (hr : EuclidFlowRegularity.Stmt)
    (hj : EuclidFlowJacobian.Stmt) : EuclidVectorHeatSemigroup.Stmt := by
  intro ι _ _ d γ b W f N X hb hN hW hX hf
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG s t hs ht
  funext z c
  let V (p : N.Ω × N.Ω) := X p.2 (X p.1 z s) t
  have hV : Measurable V := (flow_eval_measurable hX t).comp (measurable_snd.prodMk
    ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const)))
  have hVm (e : EuclidCoord ι d) : Integrable (fun p => f (V p) e) (N.law.prod N.law) := by
    have h := EuclidHeatTools.flow_test_integrable hr hb hN hW hX (hf e) z (s+t)
      (add_nonneg hs ht)
    have he := EuclidHeatTools.flow_restart_law hW hN hX z s t hs ht
    apply (integrable_map_measure (hf e).1.continuous.aestronglyMeasurable hV.aemeasurable).1
    rw [← he]
    exact (integrable_map_measure (hf e).1.continuous.aestronglyMeasurable
      ((flow_eval_measurable hX (s+t)).comp
        (measurable_id.prodMk measurable_const)).aemeasurable).2 h
  have h (e : EuclidCoord ι d) :=
    restart_weight_derivative hr hj hb hN hW hX (hf e) G hG z s t hs ht e c
  let g (p : N.Ω × N.Ω) (k e : EuclidCoord ι d) :=
    G (p.1,z) s 0 k c * G (p.2,X p.1 z s) t 0 e k * f (V p) e
  have hg (k e : EuclidCoord ι d) : Integrable (fun p => g p k e) (N.law.prod N.law) := by
    have hm : Measurable (fun p => g p k e) :=
      (((propagator_eval_measurable G hG s k c).comp
        (measurable_fst.prodMk measurable_const)).mul
        ((propagator_eval_measurable G hG t e k).comp (measurable_snd.prodMk
          ((flow_eval_measurable hX s).comp (measurable_fst.prodMk measurable_const))))).mul
        ((hf e).1.continuous.measurable.comp hV)
    apply (hVm e).norm.mono' hm.aestronglyMeasurable
    filter_upwards with p
    dsimp [g]
    simp only [← Real.norm_eq_abs, norm_mul]
    have h1 := propagator_entry_le_one hr hj hb hN hW hX G hG p.1 z s hs k c
    have h2 := propagator_entry_le_one hr hj hb hN hW hX G hG p.2 (X p.1 z s) t ht e k
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_of_le_one_left (norm_nonneg _) h1 |>.trans h2)
  have hsum : Integrable (fun p => ∑ k, ∑ e, g p k e) (N.law.prod N.law) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun e _ => hg k e
  unfold euclidVectorHeat
  rw [integral_finsetSum _ (fun e _ => (h e).1)]
  simp_rw [fun e => (h e).2.2]
  simp_rw [sum_mul]
  rw [← integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun k _ => hg k e)]
  have hswap : (fun p : N.Ω × N.Ω => ∑ e, ∑ k, g p k e) =
      (fun p => ∑ k, ∑ e, g p k e) := by funext p; exact sum_comm
  change (∫ p, ∑ e, ∑ k, g p k e ∂N.law.prod N.law) = _
  rw [hswap, integral_prod _ hsum]
  apply integral_congr_ae
  filter_upwards with ξ
  have hinner (k e : EuclidCoord ι d) :
      Integrable (fun η => G (η,X ξ z s) t 0 e k * f (X η (X ξ z s) t) e) N.law := by
    apply (EuclidHeatTools.flow_test_integrable hr hb hN hW hX (hf e) (X ξ z s) t ht).norm.mono'
    · exact (((propagator_eval_measurable G hG t e k).comp
        (measurable_id.prodMk measurable_const)).mul
        ((hf e).1.continuous.measurable.comp ((flow_eval_measurable hX t).comp
          (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    · exact ae_of_all _ fun η => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (propagator_entry_le_one hr hj hb hN hW hX G hG η (X ξ z s) t ht e k)
  have hg' (k : EuclidCoord ι d) :
      Integrable (fun η => ∑ e, g (ξ,η) k e) N.law :=
    integrable_finsetSum _ fun e _ => by
      simpa [g, V, mul_assoc] using (hinner k e).const_mul (G (ξ,z) s 0 k c)
  rw [integral_finsetSum _ (fun k _ => hg' k)]
  apply sum_congr rfl
  intro k _
  simp only [g, V, mul_assoc, ← mul_sum, integral_const_mul]

theorem EuclidVectorHeatSemigroup.proof : EuclidVectorHeatSemigroup.Stmt :=
  vector_semigroup EuclidFlowRegularity.proof EuclidFlowJacobian.proof

end SigmaModel
