module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Marginal: an abstract disintegration identity

`ρ : S × T → T` replaces a coordinate block, `κ × λ ↦ λ` under `ρ`. If the weight `a(ρ(u,U)) = w(u,U) r(U)`
and `w(u, ρ(u',U)) = w(u,U)`, then the law of `m U` under `a λ` has the density
`u ↦ ∫ (w(u,U) / ∫ w(u',U) dκ(u')) a(U) dλ(U)` with respect to `κ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [CompactSpace T]
  [MeasurableSpace S] [MeasurableSpace T] [BorelSpace S] [BorelSpace T]
  [SecondCountableTopology S] [SecondCountableTopology T]
  {κ : Measure S} {lam : Measure T} [IsProbabilityMeasure κ] [IsProbabilityMeasure lam]

theorem integrable_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ} (hf : Continuous f) :
    Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_split (ρ : S → T → T) (hρc : Continuous fun x : S × T => ρ x.1 x.2)
    (hmp : MeasurePreserving (fun x : S × T => ρ x.1 x.2) (κ.prod lam) lam) {G : T → ℝ}
    (hG : Continuous G) : ∫ U, G U ∂lam = ∫ u, ∫ U, G (ρ u U) ∂lam ∂κ := by
  have h1 : ∫ U, G U ∂lam = ∫ x, G (ρ x.1 x.2) ∂(κ.prod lam) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable
  rw [h1]
  exact integral_prod _ (integrable_cont (hG.comp hρc))

theorem disint_abs (ρ : S → T → T) (hρc : Continuous fun x : S × T => ρ x.1 x.2)
    (hmp : MeasurePreserving (fun x : S × T => ρ x.1 x.2) (κ.prod lam) lam)
    (w : S → T → ℝ) (hw : Continuous fun x : S × T => w x.1 x.2) (r : T → ℝ) (hr : Continuous r)
    (a : T → ℝ) (ha : Continuous a) (har : ∀ u U, a (ρ u U) = w u U * r U)
    (hinv : ∀ u u' U, w u (ρ u' U) = w u U)
    (hDpos : ∀ U, 0 < ∫ u, w u U ∂κ) (hDc : Continuous fun U => ∫ u, w u U ∂κ)
    (m : T → S) (hmc : Continuous m) (hm : ∀ u U, m (ρ u U) = u) {g : S → ℝ} (hg : Continuous g) :
    ∫ U, g (m U) * a U ∂lam =
      ∫ u, g u * ∫ U, (w u U / ∫ u', w u' U ∂κ) * a U ∂lam ∂κ := by
  -- the inner integral: ∫ q a = ∫ w r
  have hq : ∀ u, Continuous fun U => w u U / ∫ u', w u' U ∂κ := fun u =>
    (hw.comp (continuous_const.prodMk continuous_id)).div hDc fun U => (hDpos U).ne'
  have hinner : ∀ u, ∫ U, (w u U / ∫ u', w u' U ∂κ) * a U ∂lam = ∫ U, w u U * r U ∂lam := by
    intro u
    have hD : ∀ u' U, ∫ u'', w u'' (ρ u' U) ∂κ = ∫ u'', w u'' U ∂κ := fun u' U => by
      simp only [hinv]
    rw [integral_split ρ hρc hmp (G := fun U => (w u U / ∫ u', w u' U ∂κ) * a U) ((hq u).mul ha)]
    have h2 : ∀ u' U, (w u (ρ u' U) / ∫ u'', w u'' (ρ u' U) ∂κ) * a (ρ u' U) =
        (w u U / ∫ u'', w u'' U ∂κ) * r U * w u' U := fun u' U => by
      rw [hD, hinv, har]; ring
    simp only [h2]
    have hint : Integrable (Function.uncurry fun (u' : S) (U : T) =>
        (w u U / ∫ u'', w u'' U ∂κ) * r U * w u' U) (κ.prod lam) :=
      integrable_cont (((hq u).comp continuous_snd).mul (hr.comp continuous_snd) |>.mul hw)
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only
    rw [integral_const_mul]
    have := (hDpos U).ne'
    field_simp
  -- the left side
  have hL : ∫ U, g (m U) * a U ∂lam = ∫ u, ∫ U, g u * (w u U * r U) ∂lam ∂κ := by
    rw [integral_split ρ hρc hmp (G := fun U => g (m U) * a U) ((hg.comp hmc).mul ha)]
    simp only [hm, har]
  rw [hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [hinner u, integral_const_mul]

end YMFlow.M1.Marginal
