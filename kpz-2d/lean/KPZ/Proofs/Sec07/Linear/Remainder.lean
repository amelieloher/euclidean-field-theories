module

import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.NoiseCancellation
import KPZ.Proofs.Foundations.HeatDuhamel.Measurable
public import KPZ.Proofs.Foundations.HeatDuhamel.Source
import KPZ.Proofs.Foundations.Flow.Pullback.Heights
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup

/-! The symmetric bilinear identity for the remainder in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.LinearExpansion

open Foundations

private theorem gradient_periodic {f : Plane → ℝ} {l : ℝ≥0∞}
    (hf : IsPeriodic l f) (a : Plane) (ha : a ∈ lattice l) (x : Plane) :
    gradient f (x+a) = gradient f x := by
  unfold gradient
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) a
  rw [funext (hf a ha)] at h
  rw [← h]

private theorem gradient_linear {f g : Plane → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : Plane) :
    gradient (f - c • g) x = gradient f x - c • gradient g x ∧
      gradient (f + c • g) x = gradient f x + c • gradient g x := by
  have hs : DifferentiableAt ℝ (c • g) x := (hg x).const_smul c
  have he : fderiv ℝ (c • g) x = c • fderiv ℝ g x := ((hg x).hasFDerivAt.const_smul c).fderiv
  unfold gradient
  rw [fderiv_sub (hf x) hs, fderiv_add (hf x) hs, he, map_sub, map_add, map_smul]
  exact ⟨rfl, rfl⟩

private theorem source_difference {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f g : Height} (hf : IsPeriodic l f) (hg : IsPeriodic l g)
    (hs : ContDiff ℝ (1 : ℕ∞) (f : Plane → ℝ))
    (ht : ContDiff ℝ (1 : ℕ∞) (g : Plane → ℝ))
    (c : ℝ) {r : ℝ} (hr : 0 < r) (x : Plane) :
    HeatDuhamel.source l r (f-c • g) (f+c • g) x =
      HeatDuhamel.source l r f f x - c^2 * HeatDuhamel.source l r g g x := by
  have hfc : Continuous (gradient (f : Plane → ℝ)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hs.continuous_fderiv (by decide))
  have hgc : Continuous (gradient (g : Plane → ℝ)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (ht.continuous_fderiv (by decide))
  let a : Height := ⟨fun y => ⟪gradient f y, gradient f y⟫_ℝ,
    hfc.inner hfc⟩
  let b : Height := ⟨fun y => ⟪gradient g y, gradient g y⟫_ℝ,
    hgc.inner hgc⟩
  have he : (fun y => ⟪gradient (f-c • g) y, gradient (f+c • g) y⟫_ℝ) =
      fun y => a y - c^2 * b y := by
    funext y
    have h := gradient_linear (hs.differentiable (by decide)) (ht.differentiable (by decide)) c y
    change ⟪gradient ((f : Plane → ℝ) - c • (g : Plane → ℝ)) y,
      gradient ((f : Plane → ℝ) + c • (g : Plane → ℝ)) y⟫_ℝ = _
    rw [h.1, h.2]
    simp only [a, b, ContinuousMap.coe_mk, inner_sub_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (gradient g y) (gradient f y)]
    ring
  have hpa : IsPeriodic l a := fun z hz y => by
    change ⟪gradient f (y+z), gradient f (y+z)⟫_ℝ = _
    exact congrArg (fun u : Plane => ⟪u, u⟫_ℝ) (gradient_periodic hf z hz y)
  have hpb : IsPeriodic l b := fun z hz y => by
    change ⟪gradient g (y+z), gradient g (y+z)⟫_ℝ = _
    exact congrArg (fun u : Plane => ⟪u, u⟫_ℝ) (gradient_periodic hg z hz y)
  obtain ⟨A, hA⟩ := Tools.bounded_of_periodic hl hlt hpa
  obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hpb
  have hx : heatFlow r (fun y => a y - c^2 * b y) x =
      heatFlow r a x - c^2 * heatFlow r b x := by
    simp only [heatFlow_change_variables hr, mul_sub, mul_left_comm _ (c^2)]
    rw [integral_sub (HeightHeat.heatAverage_integrable a.continuous.measurable hA hr x)
      ((HeightHeat.heatAverage_integrable b.continuous.measurable hB hr x).const_mul _),
      integral_const_mul]
  have hm : cellMean l (fun y => a y - c^2*b y) =
      cellMean l a - c^2 * cellMean l b := by
    let Bc : Height := c^2 • b
    change cellMean l ((a : Plane → ℝ) - (Bc : Plane → ℝ)) = _
    rw [Pullback.mean_sub hl hlt]
    have hb : cellMean l Bc = c^2 * cellMean l b := by
      unfold cellMean
      change _ * (∫ y in cell l, c^2 * b y) = _
      rw [integral_const_mul]
      ring
    rw [hb]
  change heatFlow r _ x - cellMean l _ =
    (heatFlow r a x - cellMean l a) - c^2 * (heatFlow r b x - cellMean l b)
  rw [he, hx, hm]
  ring

theorem duhamel_difference {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {V L : ℝ → Ω → Height} (hV : Measurable (Function.uncurry V))
    (hL : Measurable (Function.uncurry L))
    (hreg : ∀ s, ∀ᵐ ω ∂P, IsPeriodic l (V s ω) ∧ IsPeriodic l (L s ω) ∧
      ContDiff ℝ (1 : ℕ∞) (V s ω) ∧ ContDiff ℝ (1 : ℕ∞) (L s ω))
    (c t : ℝ)
    (hIV : ∀ x, ∀ᵐ ω ∂P, IntegrableOn (fun s =>
      HeatDuhamel.source l (t-s) (V s ω) (V s ω) x) (Iio t))
    (hIL : ∀ x, ∀ᵐ ω ∂P, IntegrableOn (fun s =>
      HeatDuhamel.source l (t-s) (L s ω) (L s ω) x) (Iio t)) :
    let QV := fun ω => centeredHeatDuhamel l (fun s => V s ω) (fun s => V s ω) t
    let QL := fun ω => centeredHeatDuhamel l (fun s => L s ω) (fun s => L s ω) t
    let R := fun ω => centeredHeatDuhamel l
      (fun s => (V s ω - c • L s ω : Height)) (fun s => (V s ω + c • L s ω : Height)) t
    (∀ x, ∀ᵐ ω ∂P, QV ω x - c^2 * QL ω x = R ω x) := by
  intro QV QL R x
  have hS : MeasurableSet {z : ℝ × Ω |
      IsPeriodic l (V z.1 z.2) ∧ IsPeriodic l (L z.1 z.2) ∧
      ContDiff ℝ (1 : ℕ∞) (V z.1 z.2) ∧ ContDiff ℝ (1 : ℕ∞) (L z.1 z.2)} :=
    (hV (KPZ.Foundations.Tools.measurableSet_isPeriodic l)).inter
      ((hL (KPZ.Foundations.Tools.measurableSet_isPeriodic l)).inter
        ((hV (HeatDuhamel.measurableSet_contDiff_nat 1 ℝ)).inter
          (hL (HeatDuhamel.measurableSet_contDiff_nat 1 ℝ))))
  have hrs := (Measure.ae_ae_comm (μ := volume.restrict (Iio t)) (ν := P) hS).mp
    (Filter.Eventually.of_forall hreg)
  filter_upwards [hrs, hIV x, hIL x] with ω hr hIv hIl
  have he : (fun s => HeatDuhamel.source l (t-s) (V s ω-c • L s ω) (V s ω+c • L s ω) x)
      =ᵐ[volume.restrict (Iio t)] fun s =>
      HeatDuhamel.source l (t-s) (V s ω) (V s ω) x -
        c^2 * HeatDuhamel.source l (t-s) (L s ω) (L s ω) x := by
    filter_upwards [hr, ae_restrict_mem (μ := volume) measurableSet_Iio] with s hs hst
    exact source_difference hl hlt hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 c (sub_pos.mpr hst) x
  change (1/2 : ℝ) * (∫ s in Iio t, HeatDuhamel.source l (t-s) (V s ω) (V s ω) x) -
    c^2 * ((1/2 : ℝ) * ∫ s in Iio t, HeatDuhamel.source l (t-s) (L s ω) (L s ω) x) =
    (1/2 : ℝ) * ∫ s in Iio t, HeatDuhamel.source l (t-s)
      (V s ω-c • L s ω) (V s ω+c • L s ω) x
  rw [integral_congr_ae he, integral_sub hIv (hIl.const_mul _), integral_const_mul]
  ring

end KPZ.LinearExpansion
