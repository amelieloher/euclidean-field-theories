module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Weak.MildHeat
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import KPZ.Proofs.Common.Cell
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec05.Trial.Recursion
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The free transfer of one position

The free transfer (5.1) is a planar heat average divided by the periodised heat kernel
at the position at the later time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Source

open Foundations.HeightHeat

private theorem cell_integral_one (l : ℝ≥0∞) (f : Plane → ℝ) :
    (∫ X : Fin 1 → Plane in cellPi l 1, f (X 0)) = ∫ y in cell l, f y := by
  rw [volume_pi, cellPi, Measure.restrict_pi_pi]
  exact (measurePreserving_piUnique
    (fun _ : Fin 1 => (volume : Measure Plane).restrict (cell l))).integral_comp' f

private theorem periodized_heat_even {l : ℝ≥0∞} (s : ℝ) (x : Plane) :
    periodize l (heatKernel s) (-x) = periodize l (heatKernel s) x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize
  rw [← e.tsum_eq (fun β : lattice l => heatKernel s (-x - β))]
  apply tsum_congr
  intro β
  change heatKernel s (-x - -β.1) = heatKernel s (x - β.1)
  rw [show -x - -β.1 = -(x - β.1) by abel]
  simp only [heatKernel, norm_neg]

/-- The free transfer (5.1) of one position from time `s + u` to time `s` is
`𝒫_{s,s+u} a(x) = P_u(p_s^l a)(x) / p_{s+u}^l(x)`. -/
private theorem one_position_transfer_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) {a : Plane → ℝ}
    (ha : Continuous a) (hap : IsPeriodic l a) (x : Plane) :
    freeTransfer l s (s + u) (fun X : Fin 1 → Plane => a (X 0)) (fun _ => x) =
      heatAverage u (fun y => periodize l (heatKernel s) y * a y) x /
        periodize l (heatKernel (s + u)) x := by
  let p (r : ℝ) := periodize l (heatKernel r)
  let f (y : Plane) := p s y * a y
  have hp : IsPeriodic l (p s) := fun β hβ y => WeightAux.periodize_add_lattice l _ y hβ
  have hf : Continuous f :=
    (freeHeat_periodized_spatial (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs).1.continuous.mul ha
  have hfp : IsPeriodic l f := fun β hβ y => by simp only [f, hp β hβ y, hap β hβ y]
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic
    (h := ⟨f, hf⟩) hl hlt hfp
  have hunfold := (Foundations.flowMild_heat_unfold hl hlt hu x hf.measurable hfp hC).2
  rw [freeTransfer, ite_eq_left (show s < s + u by linarith only [hu])]
  simp only [Fin.prod_univ_one, transferDensity, add_sub_cancel_left]
  change (∫ X : Fin 1 → Plane in cellPi l 1,
    p u (X 0 - x) * p s (X 0) / p (s + u) x * a (X 0)) =
    heatAverage u f x / p (s + u) x
  rw [cell_integral_one l (fun y => p u (y - x) * p s y / p (s + u) x * a y)]
  rw [← hunfold, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hswap : p u (y - x) = p u (x - y) := by
    rw [← neg_sub x y]
    exact periodized_heat_even u (x - y)
  dsimp only
  rw [hswap]
  dsimp only [f]
  ring

private theorem cell_heat_symmetry {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {u : ℝ} (hu : 0 < u) {f E : Plane → ℝ} (hf : Continuous f) (hE : Continuous E)
    (hfp : IsPeriodic l f) (hEp : IsPeriodic l E) :
    (∫ y in cell l, heatAverage u f y * E y) =
      ∫ y in cell l, f y * heatAverage u E y := by
  let p := periodize l (heatKernel u)
  have hp := (freeHeat_periodized_spatial (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hu).1.continuous
  have hpp : IsPeriodic l p := fun β hβ y => WeightAux.periodize_add_lattice l _ y hβ
  obtain ⟨A, hA⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨f, hf⟩) hl hlt hfp
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨E, hE⟩) hl hlt hEp
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨p, hp⟩) hl hlt hpp
  let μ := (volume : Measure Plane).restrict (cell l)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (cell_subset_ball hl hlt)).trans_lt measure_closedBall_lt_top⟩
  let K (q : Plane × Plane) := p (q.1 - q.2) * f q.2 * E q.1
  have hK : Integrable K (μ.prod μ) := by
    refine Integrable.of_bound
      (((hp.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)).mul
        (hE.comp continuous_fst)).aestronglyMeasurable (C * A * B) (ae_of_all _ fun q => ?_)
    change ‖K q‖ ≤ _
    rw [Real.norm_eq_abs, show K q = p (q.1 - q.2) * f q.2 * E q.1 from rfl, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hC _) (hA _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0)))
      (hB _) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hC 0))
        ((abs_nonneg _).trans (hA 0)))
  have hrow (y : Plane) : ∫ z, K (y,z) ∂μ = heatAverage u f y * E y := by
    dsimp only [K]
    rw [integral_mul_const, (Foundations.flowMild_heat_unfold hl hlt hu y hf.measurable hfp hA).2]
  have hcol (z : Plane) : ∫ y, K (y,z) ∂μ = f z * heatAverage u E z := by
    have H (y : Plane) : K (y,z) = f z * (p (z - y) * E y) := by
      have hh : p (y - z) = p (z - y) := by
        rw [← neg_sub z y]
        exact periodized_heat_even u (z - y)
      dsimp only [K]
      rw [hh]
      ring
    simp_rw [H]
    rw [integral_const_mul,
      (Foundations.flowMild_heat_unfold hl hlt hu z hE.measurable hEp hB).2]
  simp_rw [← hrow, ← hcol]
  exact integral_integral_swap hK

/-- Integrating the free transfer (5.1) against `m_{s+u}(h)` gives the integral of the test
against the kernel of time `s` times `P_u(e^h)`, divided by `P_{s+u}(e^h)(0)`. -/
public theorem transfer_integral_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) {a : Plane → ℝ} (ha : Continuous a)
    (hap : IsPeriodic l a) {h : Height} (hh : IsPeriodic l h) :
    (∫ y, freeTransfer l s (s + u) (fun X : Fin 1 → Plane => a (X 0))
      (fun _ => y) ∂maximiser (s + u) h 0) =
      heatAverage s (fun y => a y * heatAverage u (fun z => Real.exp (h z)) y) 0 /
        heatAverage (s + u) (fun z => Real.exp (h z)) 0 := by
  let E (y : Plane) := Real.exp (h y)
  let p (r : ℝ) := periodize l (heatKernel r)
  let f (y : Plane) := p s y * a y
  let g (y : Plane) := heatAverage u f y / p (s + u) y
  have hsu : 0 < s + u := add_pos hs hu
  have hl' := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hE : Continuous E := Real.continuous_exp.comp h.continuous
  have hEp : IsPeriodic l E := fun β hβ y => congrArg Real.exp (hh β hβ y)
  have hf : Continuous f := (freeHeat_periodized_spatial hl' hs).1.continuous.mul ha
  have hfp : IsPeriodic l f := fun β hβ y => by
    simp only [f, p, WeightAux.periodize_add_lattice l _ y hβ, hap β hβ y]
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic hl hlt hh
  obtain ⟨D, hD⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨f, hf⟩) hl hlt hfp
  have hEB (y : Plane) : |E y| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB y))
  have hg : Continuous g := (heatAverage_contDiff hu hf.measurable hD).continuous.div
    (freeHeat_periodized_spatial hl' hsu).1.continuous
    (fun y => (freeHeat_periodized_pos hl' hsu y).ne')
  have hgp : IsPeriodic l g := fun β hβ y => by
    simp only [g, p, WeightAux.periodize_add_lattice l _ y hβ,
      heatAverage_periodic u hfp β hβ y]
  let F (y : Plane) := a y * heatAverage u E y
  have hF : Continuous F := ha.mul (heatAverage_contDiff hu hE.measurable hEB).continuous
  have hFp : IsPeriodic l F := fun β hβ y => by
    simp only [F, hap β hβ y, heatAverage_periodic u hEp β hβ y]
  have hgEp : IsPeriodic l (fun y => g y * E y) :=
    fun β hβ y => congrArg₂ (· * ·) (hgp β hβ y) (hEp β hβ y)
  obtain ⟨A, hA⟩ := Foundations.Tools.bounded_of_periodic
    (h := ⟨fun y => g y * E y, hg.mul hE⟩) hl hlt hgEp
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨F, hF⟩) hl hlt hFp
  simp_rw [one_position_transfer_heat hl hlt hs hu ha hap]
  change (∫ y, g y ∂maximiser (s + u) h 0) =
    heatAverage s F 0 / heatAverage (s + u) E 0
  rw [maximiser_integral_eq hsu h.continuous.measurable 0
    (average_pos hsu h.continuous.measurable (fun y => (le_abs_self _).trans (hB y)) 0)]
  congr 1
  change heatAverage (s + u) (fun y => g y * E y) 0 = heatAverage s F 0
  rw [← (Foundations.flowMild_heat_unfold hl hlt hsu 0 (f := fun y => g y * E y)
    (hg.mul hE).measurable hgEp hA).2,
    ← (Foundations.flowMild_heat_unfold hl hlt hs 0 hF.measurable hFp hC).2]
  calc
    _ = ∫ y in cell l, heatAverage u f y * E y := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [zero_sub, periodized_heat_even]
      change p (s + u) y * (g y * E y) = _
      unfold g
      have hpne : p (s + u) y ≠ 0 := (freeHeat_periodized_pos hl' hsu y).ne'
      field_simp [hpne]
    _ = ∫ y in cell l, f y * heatAverage u E y := cell_heat_symmetry hl hlt hu hf hE hfp hEp
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      simp only [f, F, p, zero_sub, periodized_heat_even, mul_assoc]

/-- The free transfer converges pointwise to the original test
as the transfer time tends to zero. -/
public theorem one_position_transfer_tendsto {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {a : Plane → ℝ} (ha : Continuous a) (hap : IsPeriodic l a)
    (x : Plane) :
    Tendsto (fun u : ℝ => freeTransfer l s (s + u)
      (fun X : Fin 1 → Plane => a (X 0)) (fun _ => x)) (𝓝[Set.Ici 0] 0) (𝓝 (a x)) := by
  let p := periodize l (heatKernel s)
  let f (y : Plane) := p y * a y
  have hp := (freeHeat_periodized_spatial (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs).1.continuous
  have hpp : IsPeriodic l p := fun β hβ y => WeightAux.periodize_add_lattice l _ y hβ
  have hf : Continuous f := hp.mul ha
  have hfp : IsPeriodic l f := fun β hβ y => congrArg₂ (· * ·) (hpp β hβ y) (hap β hβ y)
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨p, hp⟩) hl hlt hpp
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨f, hf⟩) hl hlt hfp
  obtain ⟨U, hU, hU₀, hUt⟩ := Foundations.flowMild_heat_extension hp hB
  obtain ⟨V, hV, hV₀, hVt⟩ := Foundations.flowMild_heat_extension hf hC
  have hpne : p x ≠ 0 := (freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs x).ne'
  have hu : ContinuousAt (fun u : ℝ => U (u, x)) 0 :=
    (hU.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hv : ContinuousAt (fun u : ℝ => V (u, x)) 0 :=
    (hV.comp (continuous_id.prodMk continuous_const)).continuousAt
  have H := (hv.div hu (by simpa only [hU₀] using hpne)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
  change Tendsto (fun u => V (u, x) / U (u, x)) (𝓝[Set.Ici 0] 0)
    (𝓝 (V (0, x) / U (0, x))) at H
  rw [hV₀, hU₀, show f x / p x = a x from mul_div_cancel_left₀ (a x) hpne] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ici 0)] with u hu
  change 0 ≤ u at hu
  rcases hu.eq_or_lt with he | hu
  · subst u
    rw [hV₀, hU₀, show f x / p x = a x from mul_div_cancel_left₀ (a x) hpne]
    simp only [add_zero, freeTransfer, lt_irrefl, ite_false]
  · have hden : heatAverage u p x = periodize l (heatKernel (s + u)) x := by
      let : IsMarkovKernel (Trial.transferKernel l 1) := Trial.transferKernel_markov hl hlt 1
      have hmass : freeTransfer l s (s + u) (fun _ : Fin 1 → Plane => 1) (fun _ => x) = 1 := by
        rw [← Trial.transferKernel_integral hs _ measurable_const]
        simp only [integral_const, probReal_univ, one_smul]
      rw [one_position_transfer_heat hl hlt hs hu continuous_const (fun _ _ _ => rfl),
        div_eq_one_iff_eq (freeHeat_periodized_pos
          (ENNReal.toReal_pos hl.ne' hlt.ne).ne' (add_pos hs hu) x).ne'] at hmass
      simpa only [mul_one] using hmass
    rw [hVt u hu, hUt u hu, hden, one_position_transfer_heat hl hlt hs hu ha hap]

/-- The transferred test is measurable in the position at the later time. -/
public theorem one_position_transfer_measurable {l : ℝ≥0∞} {r t : ℝ}
    {a : Plane → ℝ} (ha : Measurable a) :
    Measurable (fun y => freeTransfer l r t (fun X : Fin 1 → Plane => a (X 0)) (fun _ => y)) := by
  let f (X : Fin 1 → Plane) := a (X 0)
  have hf : Measurable f := ha.comp (measurable_pi_apply 0)
  have H := Trial.measurable_freeTransfer_param (n := 1) l
    (r := fun _ : Plane => r) (t := fun _ => t) measurable_const measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)
  have hmap : Measurable (fun y : Plane => (y, fun _ : Fin 1 => y)) :=
    measurable_id.prodMk (Measurable.of_eval fun _ => measurable_id)
  simpa only [Function.comp_def, f] using H.comp hmap

end KPZ.HelfferSjostrand.Source
