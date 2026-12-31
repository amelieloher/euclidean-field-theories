module

public import KPZ.Statements.Foundations.Kernel
public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Foundations.Flow.KernelBound.Periodicity
import KPZ.Proofs.Common.CellDecomposition

/-!
# Periodisation and composition of the flow kernel

The planar composition law in Section 8.2 descends to the cell by
translation of both bridge endpoints and Tonelli's theorem.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval

namespace KPZ.Foundations.FlowProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

theorem measurable_planar (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) :
    Measurable (fun q : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t q.1.1 q.1.2 q.2) := by
  simp only [transitionKernel, inter_self]
  refine (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul ?_
  have hw := (Measurability.measurable_weight η hd hv hl hξ measurableSet_Icc
    (Metric.isBounded_Icc s t)).ennreal_ofReal
  exact Measurability.measurable_lintegral_bridge s t
    (hw.comp (measurable_snd.prodMk measurable_fst.snd))

private theorem measurable_sum_translate {F : (Plane × Plane) × Ω → ℝ≥0∞}
    (hm : Measurable F) :
    Measurable (fun q : (Plane × Plane) × Ω =>
      ∑' a : lattice l, F ((q.1.1 + (a : Plane), q.1.2), q.2)) := by
  let : Countable (lattice l) := (countable_range _).to_subtype
  exact Measurable.tsum fun a =>
    hm.comp (((measurable_fst.fst.add_const (a : Plane)).prodMk measurable_fst.snd).prodMk
      measurable_snd)

theorem measurable_torus {s t : ℝ}
    (hm : Measurable (fun q : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t q.1.1 q.1.2 q.2)) :
    Measurable (fun q : (Plane × Plane) × Ω => torusKernel η d v ξ s t q.1 q.2) :=
  measurable_sum_translate (l := l) hm

theorem lintegral_periodic (hl : 0 < l) {f g : Plane → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hper : ∀ x (a : lattice l), g (x + a) = g x) :
    (∫⁻ x, f x * g x) = ∫⁻ x in cell l, (∑' a : lattice l, f (x + a)) * g x := by
  rw [← KPZ.lintegral_cell_tsum_translate hl (show Measurable (fun x => f x * g x) from hf.mul hg)]
  refine lintegral_congr fun x => ?_
  simp only [← ENNReal.tsum_mul_right, hper]

private theorem planar_comp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s u t : ℝ} (hsu : s < u) (hut : u < t) (x y : Plane) :
    ∀ᵐ ω ∂P, transitionKernel η d v ξ (Icc s t) s t x y ω =
      ∫⁻ z, transitionKernel η d v ξ (Icc s u) s u x z ω *
        transitionKernel η d v ξ (Icc u t) u t z y ω := by
  have hsub₁ : Icc s t ∩ Icc s u = Icc s u :=
    inter_eq_right.mpr (Icc_subset_Icc le_rfl hut.le)
  have hsub₂ : Icc s t ∩ Icc u t = Icc u t :=
    inter_eq_right.mpr (Icc_subset_Icc hsu.le le_rfl)
  simpa only [transitionKernel, hsub₁, hsub₂, inter_self] using
    chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ (Icc s t) measurableSet_Icc s u t hsu hut x y

private theorem lintegral_tsum_mul {ι : Type*} [Countable ι]
    {F : ι → Plane → ℝ≥0∞} {G : Plane → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) (hG : Measurable G) :
    (∑' i, ∫⁻ z, F i z * G z) = ∫⁻ z, (∑' i, F i z) * G z := by
  rw [← lintegral_tsum (μ := volume) (f := fun i z => F i z * G z)
    (fun i => ((hF i).mul hG).aemeasurable)]
  exact lintegral_congr fun z => ENNReal.tsum_mul_right

private theorem compose_periodisation (hl : 0 < l)
    (F : lattice l → Plane → ℝ≥0∞) (G : Plane → ℝ≥0∞)
    (hF : ∀ a, Measurable (F a)) (hG : Measurable G)
    (hper : ∀ z (b : lattice l), (∑' a, F a (z + b)) = ∑' a, F a z) :
    (∑' a, ∫⁻ z, F a z * G z) =
      ∫⁻ z in cell l, (∑' a, F a z) * (∑' b : lattice l, G (z + b)) := by
  let : Countable (lattice l) := (countable_range _).to_subtype
  rw [lintegral_tsum_mul hF hG]
  simp_rw [mul_comm (∑' a, F a _)]
  exact lintegral_periodic hl hG (Measurable.tsum hF) hper

private theorem planar_sections {F : (Plane × Plane) × Ω → ℝ≥0∞}
    (hm : Measurable F) (x y : Plane) (ω : Ω) :
    Measurable (fun z => F ((x, z), ω)) ∧ Measurable (fun z => F ((z, y), ω)) :=
  ⟨hm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const),
    hm.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)⟩

theorem torus_comp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) (hm : Measurable (Function.uncurry ξ))
    {s u t : ℝ} (hsu : s < u) (hut : u < t) (x y : Plane) :
    ∀ᵐ ω ∂P, torusKernel η d v ξ s t (x, y) ω =
      ∫⁻ z in cell l, torusKernel η d v ξ s u (x, z) ω *
        torusKernel η d v ξ u t (z, y) ω := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let : Countable (lattice l) := (countable_range _).to_subtype
  have hck (a : lattice l) := planar_comp (η := η) hd hv hdl hξ hsu hut (x + a) y
  filter_upwards [ae_all_iff.2 hck] with ω hω
  let F (a : lattice l) (z : Plane) := transitionKernel η d v ξ (Icc s u) s u (x + a) z ω
  let G (z : Plane) := transitionKernel η d v ξ (Icc u t) u t z y ω
  have hF (a : lattice l) : Measurable (F a) :=
    (planar_sections (measurable_planar (η := η) hd hv hl hm s u) (x + a) y ω).1
  have hG : Measurable G :=
    (planar_sections (measurable_planar (η := η) hd hv hl hm u t) x y ω).2
  have hp := compose_periodisation hl F G hF hG
    (fun z a => KPZ.Foundations.KernelProof.torusKernel_add_right (η := η) hd hv hl hm s u x z a ω)
  exact (tsum_congr hω).trans hp

end KPZ.Foundations.FlowProof
