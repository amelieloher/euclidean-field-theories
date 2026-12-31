module

public import Phi44Eps.Proofs.S1112.Bounds.Displacement
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurability of measure families for the Duhamel integral

Paper lines 4411–4415 and 4475. The positive kernels are constructed from
scaling, products and push-forwards of finite measures.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]

public theorem measurable_smul_family {a : T → ℝ≥0∞} {P : T → Measure X} (ha : Measurable a) (hP : Measurable P) :
    Measurable (fun t => a t • P t) := by
  rw [Measure.measurable_measure]
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ha.mul ((Measure.measurable_coe hs).comp hP)

public theorem measurable_prod_family {P : T → Measure X} {Q : T → Measure Y} [∀ t, IsFiniteMeasure (P t)] [∀ t, IsFiniteMeasure (Q t)]
    (hP : Measurable P) (hQ : Measurable Q) : Measurable (fun t => (P t).prod (Q t)) := by
  let P' : T → FiniteMeasure X := fun t => ⟨P t, inferInstance⟩
  let Q' : T → FiniteMeasure Y := fun t => ⟨Q t, inferInstance⟩
  have hP' : Measurable P' := hP.subtype_mk
  have hQ' : Measurable Q' := hQ.subtype_mk
  exact FiniteMeasure.measurable_fun_prod.comp (hP'.prodMk hQ')

public theorem measurable_pi_family {m : ℕ} {P : T → Fin m → Measure X} [∀ t i, IsFiniteMeasure (P t i)]
    (hP : ∀ i, Measurable (fun t => P t i)) : Measurable (fun t => Measure.pi (P t)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · intro s hs
    obtain ⟨s', hsm, rfl⟩ := hs
    simp only [mem_pi, mem_univ, mem_ofPred_eq, forall_true_left] at hsm
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hsm i)).comp (hP i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe MeasurableSet.univ).comp (hP i)

public theorem measurable_map_family (μ : Measure X) [SFinite μ] {g : T × X → Y} (hg : Measurable g) :
    Measurable (fun t => μ.map (fun x => g (t, x))) := by
  rw [Measure.measurable_measure]
  intro s hs
  have hme : Measurable (fun p : T × X => s.indicator (fun _ => (1 : ℝ≥0∞)) (g p)) := (measurable_const.indicator hs).comp hg
  have he (t : T) : (μ.map (fun x => g (t, x))) s = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (g (t, x)) ∂μ := by
    have hgt : Measurable (fun x => g (t, x)) := hg.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map (measurable_const.indicator hs) hgt, lintegral_indicator hs, setLIntegral_const, one_mul]
  simp_rw [he]
  exact hme.lintegral_prod_right'

public theorem measurable_displaceMeasure {m : ℕ} [NeZero m] {N : T → Measure Space} {P : T → Measure (Fin m → Space)}
    [∀ t, IsFiniteMeasure (N t)] [∀ t, IsFiniteMeasure (P t)] (hN : Measurable N) (hP : Measurable P) :
    Measurable (fun t => displaceMeasure (N t) (P t)) := by
  have hA := measurable_pi_family (P := fun t (_ : Fin m) => N t) (fun _ => hN)
  have hm := measurable_prod_family hA hP
  unfold displaceMeasure
  exact (Measure.measurable_map _ (by unfold pinConfig; fun_prop)).comp hm

end Phi44Eps.Proofs.Bounds
