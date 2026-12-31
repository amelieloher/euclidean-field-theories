module

public import SigmaModel.Proofs.Euclid.Pair.DistancePath
public import SigmaModel.Proofs.Euclid.Pair.DistanceMoment
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# EuclidPairDistance
P2:L2570–2573. Stationarity on the same law gives the force estimate under
the perturbed potential with kernel (2/γ) exp(-r dist).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

theorem EuclidPairDistance.proof : EuclidPairDistance.Stmt := by
  intro ι _ _ _ d γ a M b W V B N X Y hb hN hW hV hB hX hY ν hν hs p hp x
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  have : IsProbabilityMeasure ν := hs.1
  let P := (EuclidCoords ι d × EuclidCoords ι d) × N.Ω
  let μ := ν.prod N.law
  let T : P → ℝ → EuclidCoords ι d × EuclidCoords ι d :=
    fun z t => (X z.2 z.1.1 t, Y z.2 z.1.2 t)
  have hTm : Measurable (Function.uncurry T) := EuclidPair.pair_measurable hX hY
  have hTmeas (t : ℝ) : Measurable (fun z => T z t) :=
    hTm.comp (measurable_id.prodMk measurable_const)
  have hTmap (t : ℝ) (ht : 0 ≤ t) : μ.map (fun z => T z t) = ν := hs.2 t ht
  let U : P → ℝ → EuclidCoords ι d := fun z t => (T z t).2 - (T z t).1
  let F : P → ℝ → EuclidCoords ι d :=
    fun z t => euclidGrad (V-W) (T z t).2
  let A : ι → ℝ := fun y => euclidLp ν p (fun z => euclidSite (z.2-z.1) y)
  let D : ι → ℝ := fun y =>
    euclidLp (euclidLaw b V) p (fun z => euclidSite (euclidGrad (V-W) z) y)
  have hdiff (y : ι) : MemLp (fun z => euclidSite (z.2-z.1) y) (p : ℝ≥0∞) ν := by
    have h1 := EuclidPair.jets_site_memLp EuclidNormalize.proof hb hW
      (f := id) (fun c => Bg.Homotopy.jets_proj c) p y
    have h2 := EuclidPair.jets_site_memLp EuclidNormalize.proof hb hV
      (f := id) (fun c => Bg.Homotopy.jets_proj c) p y
    have h1' := (EuclidPair.pullback_moment measurable_fst hν.1 h1).1
    have h2' := (EuclidPair.pullback_moment measurable_snd hν.2 h2).1
    simp only [EuclidPair.site_sub]
    exact h2'.sub h1'
  have hforce (y : ι) : MemLp (fun z => euclidSite (euclidGrad (V-W) z) y)
      (p : ℝ≥0∞) (euclidLaw b V) :=
    EuclidPair.jets_site_memLp EuclidNormalize.proof hb hV
      (fun c => Bg.Homotopy.jets_coordDeriv (Bg.Homotopy.jets_sub hV.2.1 hW.2.1) c) p y
  have hFm : Measurable (Function.uncurry F) :=
    (EuclidFlowTools.contDiff_grad (Bg.Homotopy.jets_sub hV.2.1 hW.2.1)).continuous.measurable.comp
      hTm.snd
  have hUm (t : ℝ) (ht : 0 ≤ t) (y : ι) :
      MemLp (fun z => euclidSite (U z t) y) (p : ℝ≥0∞) μ ∧
        lpNorm (fun z => euclidSite (U z t) y) (p : ℝ≥0∞) μ = A y :=
    EuclidPair.pullback_moment (hTmeas t) (hTmap t ht) (hdiff y)
  have hFmom (t : ℝ) (ht : 0 ≤ t) (y : ι) :
      MemLp (fun z => euclidSite (F z t) y) (p : ℝ≥0∞) μ ∧
        lpNorm (fun z => euclidSite (F z t) y) (p : ℝ≥0∞) μ = D y := by
    apply EuclidPair.pullback_moment (hTmeas t).snd _ (hforce y)
    change μ.map (Prod.snd ∘ fun z => T z t) = euclidLaw b V
    rw [← Measure.map_map measurable_snd (hTmeas t), hTmap t ht, hν.2]
  refine ⟨hdiff x, ?_⟩
  exact EuclidPair.stationary_distance_bound hW.1 p hp U F hFm A D
    (fun _ => ENNReal.toReal_nonneg) hUm hFmom
    (fun z t ht y => EuclidPair.distance_path hW hV hB hX hY z.2 z.1.1 z.1.2 t ht y) x

end

end SigmaModel
