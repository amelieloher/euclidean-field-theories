module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# One-position trial transfer

The trial transfer is the product of the one-position transfer densities.
The Gaussian normalization makes this product a probability kernel.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Trial

public theorem measurableSet_cellPi (l : ℝ≥0∞) (n : ℕ) : MeasurableSet (cellPi l n) :=
  MeasurableSet.univ_pi fun _ => Maps.measurableSet_cell l

public abbrev TransferState (n : ℕ) := (ℝ × ℝ) × (Fin n → Plane)

public noncomputable def transferKernel (l : ℝ≥0∞) (n : ℕ) :
    Kernel (TransferState n) (Fin n → Plane) := by
  let ok : Set (TransferState n) := {p | 0 < p.1.1 ∧ p.1.1 < p.1.2}
  let ρ (p : TransferState n) (X : Fin n → Plane) :=
    ∏ i, ENNReal.ofReal (transferDensity l p.1.1 p.1.2 (p.2 i) (X i))
  have hm : Measurable (Function.uncurry ρ) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let g (p : TransferState n × (Fin n → Plane)) :=
      (p.1.1, (p.1.2 i, p.2 i))
    have hg : Measurable g := measurable_fst.fst.prodMk
      (((measurable_pi_apply i).comp measurable_fst.snd).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    exact ((KPZ.Foundations.Killing.measurable_transferDensity l).comp hg).ennreal_ofReal
  have hok : MeasurableSet ok :=
    (measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.fst measurable_fst.snd)
  exact ⟨ok.piecewise (fun p => (volume.restrict (cellPi l n)).withDensity (ρ p))
    (fun p => Measure.dirac p.2), (measurable_withDensity hm).piecewise hok
      (Measure.measurable_dirac.comp measurable_snd)⟩

private theorem transferKernel_apply {l : ℝ≥0∞} {n : ℕ} (r t : ℝ) (Z : Fin n → Plane) :
    transferKernel l n ((r,t),Z) =
      if 0 < r ∧ r < t then (volume.restrict (cellPi l n)).withDensity
        (fun X => ∏ i, ENNReal.ofReal (transferDensity l r t (Z i) (X i)))
      else Measure.dirac Z := rfl

public theorem transferKernel_apply_of_pos {l : ℝ≥0∞} {n : ℕ} {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) (Z : Fin n → Plane) :
    transferKernel l n ((r,t),Z) = (volume.restrict (cellPi l n)).withDensity
      (fun X => ∏ i, ENNReal.ofReal (transferDensity l r t (Z i) (X i))) := by
  rw [transferKernel_apply, ite_eq_left ⟨hr, hrt⟩]

public theorem transferKernel_markov {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (n : ℕ) : IsMarkovKernel (transferKernel l n) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rcases p with ⟨⟨r,t⟩, Z⟩
  by_cases h : 0 < r ∧ r < t
  · rw [transferKernel_apply_of_pos h.1 h.2, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, volume_pi, cellPi, Measure.restrict_pi_pi]
    have hm (i : Fin n) : Measurable (fun y =>
        ENNReal.ofReal (transferDensity l r t (Z i) y)) := by
      have hg : Measurable (fun y : Plane => ((r,t),(Z i,y))) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact ((KPZ.Foundations.Killing.measurable_transferDensity l).comp hg).ennreal_ofReal
    rw [Foundations.FeynmanKac.lintegral_fin_prod _ hm]
    simp only [KPZ.Foundations.Killing.lintegral_transferDensity hl hlt h.1 h.2,
      Finset.prod_const_one]
  · rw [transferKernel_apply, ite_eq_right h]
    exact measure_univ

public theorem transferKernel_integral {l : ℝ≥0∞} {n : ℕ} {r t : ℝ} (hr : 0 < r)
    (f : (Fin n → Plane) → ℝ) (hf : Measurable f) (Z : Fin n → Plane) :
    (∫ X, f X ∂transferKernel l n ((r,t),Z)) = freeTransfer l r t f Z := by
  by_cases hrt : r < t
  · rw [transferKernel_apply_of_pos hr hrt Z, freeTransfer, ite_eq_left hrt]
    have hm (i : Fin n) : Measurable (fun X : Fin n → Plane =>
        ENNReal.ofReal (transferDensity l r t (Z i) (X i))) :=
      ((KPZ.Foundations.Killing.measurable_transferDensity l).comp
        (show Measurable (fun X : Fin n → Plane => ((r,t),(Z i,X i))) from
          measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply i)))).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul (Finset.measurable_prod _ fun i _ => hm i)
      (ae_of_all _ fun _ => (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top).lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun X => by
      simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal
        (KPZ.Foundations.Killing.transferDensity_nonneg hr hrt _ _),
        smul_eq_mul]
  · simp only [freeTransfer, ite_eq_right hrt]
    rw [transferKernel_apply, ite_eq_right (not_and_of_not_right _ hrt),
      integral_dirac' f Z hf.stronglyMeasurable]

end KPZ.Trial
