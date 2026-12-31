module

public import SigmaModel.Proofs.Euclid.Covariance.HeatPairing
public import SigmaModel.Proofs.Euclid.Covariance.HeatLimit
public import SigmaModel.Proofs.Euclid.Covariance.UniformRange
public import SigmaModel.Proofs.Euclid.Covariance.ResponsePairing
public import SigmaModel.Proofs.Euclid.Flow.Exists
public import SigmaModel.Proofs.Euclid.Flow.Contraction
public import SigmaModel.Proofs.Euclid.Propagator.Exists
public import SigmaModel.Proofs.Euclid.Propagator.Bound

/-!
# Helffer–Sjöstrand covariance identity
EuclidCovarianceIdentity, P2:L2616–2624, L3141–3145.
Integrate the scalar heat pairing and use the weak response representation.
For the range-independent identity use the zero pseudometric on the site set.
-/

public section

open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

namespace EuclidCovariance

private theorem response_fubini {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (μ : Measure (EuclidCoords ι d)) [IsProbabilityMeasure μ]
    (T : ℝ → EuclidCoords ι d → EuclidCoords ι d)
    (H : EuclidCoords ι d → EuclidCoords ι d)
    (u : EuclidCoords ι d → EuclidTensor ι d 1)
    (hint : Integrable (fun p : ℝ × EuclidCoords ι d => ∑ c, T p.1 p.2 c * H p.2 c)
      ((volume.restrict (Ioi 0)).prod μ))
    (ht : ∀ z c, IntegrableOn (fun t => T t z c) (Ioi 0))
    (hu : ∀ᵐ z ∂μ, ∀ A, u z A = ∫ t in Ioi 0, T t z (A 0)) :
    (∫ t in Ioi 0, ∫ z, ∑ c, T t z c * H z c ∂μ) =
      ∫ z, ∑ A, u z A * H z (A 0) ∂μ := by
  rw [integral_integral_swap (f := fun t z => ∑ c, T t z c * H z c) hint]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  rw [integral_finsetSum _ (fun c _ => (ht z c).mul_const _)]
  simp_rw [integral_mul_const, hz]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EuclidCoord ι d))
    (fun A : EuclidIndex ι d 1 => (∫ t in Ioi 0, T t z (A 0)) * H z (A 0))
    (fun c => (∫ t in Ioi 0, T t z c) * H z c) (fun _ => rfl)).symm

private theorem integrated_pairing (b Q0 m : ℝ) (hb : 0 < b)
    (Q r : ℝ → ℝ) (hQ0 : Q 0 = Q0) (hQ : ContinuousOn Q (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt Q (-b⁻¹ * r t) t)
    (hr : IntegrableOn r (Ioi 0)) (hl : Tendsto Q atTop (𝓝 m)) :
    b * (Q0 - m) = ∫ t in Ioi 0, r t := by
  have hfin (T : ℝ) (hT : 0 ≤ T) :
      -b⁻¹ * (∫ t in 0..T, r t) = Q T - Q 0 := by
    have hI : IntervalIntegrable r volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hr.mono_set fun _ ht => ht.1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (hQ.mono fun _ ht => ht.1) (fun t ht => hd t ht.1) (hI.const_mul _)
    rw [intervalIntegral.integral_const_mul] at h
    exact h
  have h₁ := (intervalIntegral_tendsto_integral_Ioi 0 hr
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).const_mul (-b⁻¹)
  have h₂ := hl.sub tendsto_const_nhds (b := Q 0)
  have he : (fun T => -b⁻¹ * ∫ t in 0..T, r t) =ᶠ[atTop] (fun T => Q T - Q 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using hfin T hT
  have h := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [hQ0] at h
  field_simp [hb.ne'] at h
  linarith

end EuclidCovariance

open EuclidCovariance

theorem EuclidCovarianceIdentity.proof_of
    (hn : EuclidNoiseExists.Stmt) (he : EuclidHeatEquation.Stmt)
    (hinv : EuclidFlowInvariant.Stmt) (hg : EuclidHeatGradient.Stmt)
    (hr : EuclidResponseRepresentation.Stmt) : EuclidCovarianceIdentity.Stmt := by
  intro ι _ _ d γ b W f h hb hW hf hh u du hu
  obtain ⟨N,hN⟩ := hn ι d b hb
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  obtain ⟨X,hX,_⟩ := EuclidFlowExists.proof d γ b W N hb hN hW
  have hXm : Measurable (Function.uncurry (fun p : N.Ω × EuclidCoords ι d =>
      X p.1 p.2)) := hX.1.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨G,hG⟩ := EuclidPropagatorExists.proof d γ W (fun p : N.Ω × EuclidCoords ι d =>
    X p.1 p.2) hW hXm (fun p => (hX.2 p.1 p.2).1)
  let _ : PseudoMetricSpace ι := PseudoMetricSpace.induced (fun _ : ι => (0 : ℝ)) inferInstance
  have hdist (x y : ι) : dist x y = 0 := by change dist (0 : ℝ) 0 = 0; simp
  obtain ⟨B,hB⟩ := range_zero hdist γ W hW
  have hresp := hr d γ 1 0 b W B N X hb hN hW hB hX G hG
    (euclidGrad f) (polynomial_grad f hf) u du hu
  let μ := euclidLaw b W
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  let P := euclidHeat N X f
  let T := euclidVectorHeat N X G (euclidGrad f)
  let q := fun t z => ∑ c, T t z c * euclidGrad h z c
  let r := fun t => ∫ z, q t z ∂μ
  have hentry := propagator_entry hdist γ W (fun p : N.Ω × EuclidCoords ι d =>
    X p.1 p.2) G hW hG EuclidPropagatorBound.proof
  have hi := hinv d γ b W N X hb hN hW hX
  have hq := response_pair_integrable b γ W f h hb hW hf hh N X hN hX hi G hG hentry hresp.1
  have hfi : (∫ t in Ioi 0, r t) =
      ∫ z, ∑ A, u z A * euclidGrad h z (A 0) ∂μ :=
    response_fubini μ T (euclidGrad h) u hq.1 hresp.2.1 hresp.2.2
  have hri : IntegrableOn r (Ioi 0) := hq.1.integral_prod_left
  have hHe := he d γ b W f N X hb hN hW hX hf
  have hp := heat_pairing b γ W h hb hW hh P hHe.1 hHe.2.1 hHe.2.2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => ∫ z, P t z * h z ∂μ) (-b⁻¹ * r t) t := by
    have heq (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
        euclidGrad (P t) z c = T t z c := hg d γ b W f N X hb hN hW hX hf G hG t z c ht.le
    simpa only [r,q,heq] using hp.2 t ht
  have hlimit := heat_pairing_limit b γ W f h hb hW hh P hHe.1
    (stationary_heat_bound b γ W f hb hW hf N X hN hX
      (EuclidFlowContraction.proof d γ b W N X hb hN hW hX) hi)
  have hz (z : EuclidCoords ι d) : P 0 z = f z := by
    have hx (ξ : N.Ω) : X ξ z 0 = z := by
      rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2, intervalIntegral.integral_same, add_zero, sub_zero]
    simp [P, euclidHeat, hx, integral_const, probReal_univ]
  have hzero : (∫ z, P 0 z * h z ∂μ) = ∫ z, f z * h z ∂μ := by simp_rw [hz]
  have h := integrated_pairing b _ _ hb (fun t => ∫ z, P t z * h z ∂μ) r
    hzero hp.1 hd hri hlimit
  rw [hfi] at h
  exact h

end

end SigmaModel
