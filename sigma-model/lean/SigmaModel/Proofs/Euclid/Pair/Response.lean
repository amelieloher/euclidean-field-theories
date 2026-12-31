module

public import SigmaModel.Proofs.Euclid.Pair.ResponseIntegral
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Statements.Euclid.Covariance

/-!
# EuclidPairResponse
P2:L2574–2586. Represent the two inverses under future noise and compare them
on the same stationary law, with the sharp block kernels.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] {d : ℕ}
  {γ a M b : ℝ} {W V : EuclidCoords ι d → ℝ}

omit [DecidableEq ι] [PseudoMetricSpace ι] in
private theorem vecMul_apply' (f : EuclidCoords ι d)
    (G : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) (c : EuclidCoord ι d) :
    (f ᵥ* G) c = ∑ e, G e c * f e := by
  simp [Matrix.vecMul, dotProduct, mul_comm]

omit [PseudoMetricSpace ι] in
private theorem lift_prop {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {X : B → ℝ → EuclidCoords ι d} {G : EuclidPropagator B ι d}
    (hG : G.IsSolution W X) {f : A → B} (hf : Measurable f) :
    EuclidPropagator.IsSolution W (fun ξ => X (f ξ)) (fun ξ => G (f ξ)) :=
  ⟨hG.1.comp (hf.comp measurable_fst |>.prodMk measurable_snd),
    fun ξ => hG.2.1 (f ξ), fun ξ => hG.2.2 (f ξ)⟩

omit [DecidableEq ι] [PseudoMetricSpace ι] in
private theorem integral_average_coordinate {N : EuclidNoise ι d} {X Y : EuclidFlow N}
    (G H : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d)
    (f h : EuclidCoords ι d → EuclidCoords ι d)
    (z u : EuclidCoords ι d) (t : ℝ) (x : ι) (k : Fin d) :
    letI := N.space
    (∀ j, Integrable (fun ξ => ∑ e, G (ξ,z) t 0 e (x,j) * f (X ξ z t) e) N.law) →
    (∀ j, Integrable (fun ξ => ∑ e, H (ξ,u) t 0 e (x,j) * h (Y ξ u t) e) N.law) →
    (∫ ξ, euclidSite (h (Y ξ u t) ᵥ* H (ξ,u) t 0 -
        f (X ξ z t) ᵥ* G (ξ,z) t 0) x ∂N.law) k =
      euclidVectorHeat N Y H h t u (x,k) - euclidVectorHeat N X G f t z (x,k) := by
  let := N.space
  intro hf' hh'
  rw [eval_integral_piLp (fun j => by
    change Integrable (fun ξ => (h (Y ξ u t) ᵥ* H (ξ,u) t 0) (x,j) -
        (f (X ξ z t) ᵥ* G (ξ,z) t 0) (x,j)) N.law
    simp_rw [vecMul_apply']
    exact (hh' j).sub (hf' j))]
  change (∫ ξ, (h (Y ξ u t) ᵥ* H (ξ,u) t 0) (x,k) -
      (f (X ξ z t) ᵥ* G (ξ,z) t 0) (x,k) ∂N.law) = _
  simp_rw [vecMul_apply']
  exact integral_sub (hh' k) (hf' k)

private theorem integral_time_coordinate (F : ℝ → EuclideanSpace ℝ (Fin d))
    (A B : Fin d → ℝ → ℝ)
    (hA : ∀ k, IntegrableOn (A k) (Ioi 0)) (hB : ∀ k, IntegrableOn (B k) (Ioi 0))
    (h : ∀ t > 0, ∀ k, F t k = B k t - A k t) (k : Fin d) :
    (∫ t in Ioi (0 : ℝ), F t) k =
      (∫ t in Ioi (0 : ℝ), B k t) - ∫ t in Ioi (0 : ℝ), A k t := by
  have he (j : Fin d) : (fun t => F t j) =ᵐ[volume.restrict (Ioi 0)] fun t => B j t - A j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht j
  rw [eval_integral_piLp (fun j => ((hB j).sub (hA j)).congr (he j).symm),
    integral_congr_ae (he k)]
  exact integral_sub (hB k) (hA k)

end

end SigmaModel.EuclidPair

namespace SigmaModel

open EuclidPair

noncomputable section

theorem EuclidPairResponse.proof_of (hRep : EuclidResponseRepresentation.Stmt) :
    EuclidPairResponse.Stmt := by
  intro ι _ _ _ d γ a M b W V B C N X Y hb hN hW hV hB hC hX hY ν hν hs f h hf hh
    u du v dv hu hv
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  have : IsProbabilityMeasure ν := hs.1
  have hXj : Measurable (fun q : (N.Ω × EuclidCoords ι d) × ℝ => X q.1.1 q.1.2 q.2) :=
    hX.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hYj : Measurable (fun q : (N.Ω × EuclidCoords ι d) × ℝ => Y q.1.1 q.1.2 q.2) :=
    hY.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨G,hG⟩ := EuclidPropagatorExists.proof d γ W (fun q : N.Ω × EuclidCoords ι d => X q.1 q.2)
    hW hXj (fun q => (hX.2 q.1 q.2).1)
  obtain ⟨H,hH⟩ := EuclidPropagatorExists.proof d γ V (fun q : N.Ω × EuclidCoords ι d => Y q.1 q.2)
    hV hYj (fun q => (hY.2 q.1 q.2).1)
  obtain ⟨hGi,hGt,hGu⟩ := hRep d γ a M b W B N X hb hN hW hB hX G hG f hf u du hu
  obtain ⟨hHi,hHt,hHv⟩ := hRep d γ a M b V C N Y hb hN hV hC hY H hH h hh v dv hv
  dsimp only
  intro p hp x
  let S := EuclidCoords ι d × EuclidCoords ι d
  let Ω := S × N.Ω
  let μ := ν.prod N.law
  let T : Ω → ℝ → S := fun q t => (X q.2 q.1.1 t, Y q.2 q.1.2 t)
  have hTm : Measurable (Function.uncurry T) := pair_measurable hX hY
  have hTmeas (t : ℝ) : Measurable (fun q => T q t) :=
    hTm.comp (measurable_id.prodMk measurable_const)
  have hTlaw (t : ℝ) (ht : 0 ≤ t) : μ.map (fun q => T q t) = ν := hs.2 t ht
  have hTfst (t : ℝ) (ht : 0 ≤ t) :
      μ.map (fun q => (T q t).1) = euclidLaw b W := by
    change μ.map (Prod.fst ∘ fun q => T q t) = _
    rw [← Measure.map_map measurable_fst (hTmeas t), hTlaw t ht, hν.1]
  let source (k : ι) := euclidLp (euclidLaw b W) (2*p) (fun z => euclidSite (f z) k)
  let difference (y : ι) := euclidLp ν p (fun z => euclidSite (h z.2-f z.1) y)
  let hessian (y z : ι) := euclidLp ν (2*p) (fun q =>
    euclidHessianBlock V q.2 y z - euclidHessianBlock W q.1 y z)
  have hsource (t : ℝ) (ht : 0 ≤ t) (k : ι) :
      MemLp (fun q => euclidSite (f (T q t).1) k) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
        lpNorm (fun q => euclidSite (f (T q t).1) k) ((2*p : ℝ≥0) : ℝ≥0∞) μ = source k :=
    pullback_moment (hTmeas t).fst (hTfst t ht)
      (jets_site_memLp EuclidNormalize.proof hb hW hf (2*p) k)
  have hdiff (y : ι) : MemLp (fun z => euclidSite (h z.2-f z.1) y) (p : ℝ≥0∞) ν := by
    have h1 := (pullback_moment measurable_fst hν.1
      (jets_site_memLp EuclidNormalize.proof hb hW hf p y)).1
    have h2 := (pullback_moment measurable_snd hν.2
      (jets_site_memLp EuclidNormalize.proof hb hV hh p y)).1
    simp only [site_sub]
    exact h2.sub h1
  have hδ (y z : ι) : MemLp (fun q =>
      euclidHessianBlock V q.2 y z - euclidHessianBlock W q.1 y z)
      ((2*p : ℝ≥0) : ℝ≥0∞) ν := by
    have h1 := (pullback_moment measurable_fst hν.1
      (hessianBlock_memLp EuclidNormalize.proof hb hW (2*p) y z)).1
    have h2 := (pullback_moment measurable_snd hν.2
      (hessianBlock_memLp EuclidNormalize.proof hb hV (2*p) y z)).1
    exact h2.sub h1
  let Q : ResponseData (ι := ι) (d := d) μ p γ a M :=
    { W := W, V := V, B := B, C := C, hW := hW, hV := hV, hB := hB, hC := hC
      X := fun q t => (T q t).1
      Y := fun q t => (T q t).2
      hmX := hTm.fst, hmY := hTm.snd
      hc := fun q => ⟨(hX.2 q.2 q.1.1).1, (hY.2 q.2 q.1.2).1⟩
      G := fun q => G (q.2,q.1.1)
      H := fun q => H (q.2,q.1.2)
      hG := lift_prop hG (measurable_snd.prodMk measurable_fst.fst)
      hH := lift_prop hH (measurable_snd.prodMk measurable_fst.snd)
      f := fun q t => f (T q t).1
      h := fun q t => h (T q t).2
      hmf := (site_jets_measurable hf).comp hTm.fst
      hmh := (site_jets_measurable hh).comp hTm.snd
      source := source, difference := difference, hessian := hessian
      hsource := hsource
      hdifference := fun t ht y => pullback_moment (hTmeas t) (hTlaw t ht) (hdiff y)
      hhessian := fun t ht y z => pullback_moment (hTmeas t) (hTlaw t ht) (hδ y z) }
  have haverage (z : S) (t : ℝ) (ht : 0 ≤ t) (k : Fin d) :
      Q.average z t x k = euclidVectorHeat N Y H h t z.2 (x,k) -
        euclidVectorHeat N X G f t z.1 (x,k) := by
    unfold ResponseData.average ResponseData.response
    change (∫ ξ, euclidSite (h (Y ξ z.2 t) ᵥ* H (ξ,z.2) t 0 -
        f (X ξ z.1 t) ᵥ* G (ξ,z.1) t 0) x ∂N.law) k = _
    exact integral_average_coordinate G H f h z.1 z.2 t x k
      (fun j => hGi z.1 (x,j) t ht) (fun j => hHi z.2 (x,j) t ht)
  have htime (z : S) (k : Fin d) :
      (∫ t in Ioi (0 : ℝ), Q.average z t x) k =
        euclidResponseIntegral N Y H h z.2 (x,k) -
          euclidResponseIntegral N X G f z.1 (x,k) :=
    integral_time_coordinate (fun t => Q.average z t x)
      (fun j t => euclidVectorHeat N X G f t z.1 (x,j))
      (fun j t => euclidVectorHeat N Y H h t z.2 (x,j))
      (fun j => hGt z.1 (x,j)) (fun j => hHt z.2 (x,j))
      (fun t ht j => haverage z t ht.le j) k
  have hU : ∀ᵐ z ∂ν, ∀ A, u z.1 A = euclidResponseIntegral N X G f z.1 (A 0) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hν.1]; exact hGu)
  have hV' : ∀ᵐ z ∂ν, ∀ A, v z.2 A = euclidResponseIntegral N Y H h z.2 (A 0) :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hν.2]; exact hHv)
  have he : (fun z => euclidSite ((fun c => v z.2 (fun _ => c)) -
      (fun c => u z.1 (fun _ => c))) x) =ᵐ[ν]
      (fun z : S => ∫ t in Ioi (0 : ℝ), Q.average z t x) := by
    filter_upwards [hU,hV'] with z hz hu'
    ext k
    change v z.2 (fun _ => (x,k)) - u z.1 (fun _ => (x,k)) = _
    rw [hz,hu',htime]
  have hbound := Q.integrated_bound hp x
  refine ⟨(memLp_congr_ae he).2 hbound.1, ?_⟩
  unfold euclidLp
  rw [eLpNorm_congr_ae he]
  exact hbound.2.trans_eq (Q.budget_kernel_eq x)

end

end SigmaModel

