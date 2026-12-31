module

public import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Common.TransferDensity
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# Pair factors under the free transfer

The product transfer has independent coordinates. The estimate of a single
pair factor in Step 1 of the proof of Proposition 5.15 uses that independence and the row mass.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Trial

public theorem transfer_density_measurable {l : ℝ≥0∞} (r t : ℝ) (z : Plane) :
    Measurable (transferDensity l r t z) :=
  (KPZ.Foundations.Killing.measurable_transferDensity l).comp
    (show Measurable (fun y : Plane => ((r,t),(z,y))) from
      measurable_const.prodMk (measurable_const.prodMk measurable_id))

private noncomputable def transferRow (l : ℝ≥0∞) (r t : ℝ) (z : Plane) : Measure Plane :=
  (volume.restrict (cell l)).withDensity (fun y => ENNReal.ofReal (transferDensity l r t z y))

private theorem transferRow_probability {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Plane) :
    IsProbabilityMeasure (transferRow l r t z) := by
  constructor
  rw [transferRow, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact KPZ.Foundations.Killing.lintegral_transferDensity hl hlt hr hrt z

private theorem transferKernel_eq_pi {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) {n : ℕ} (Z : Fin n → Plane) :
    transferKernel l n ((r,t),Z) = Measure.pi (fun i => transferRow l r t (Z i)) := by
  have h₀ (i : Fin n) : IsProbabilityMeasure (transferRow l r t (Z i)) :=
    transferRow_probability hl hlt hr hrt _
  have : ∀ i : Fin n, SigmaFinite ((volume.restrict (cell l)).withDensity
      (fun y => ENNReal.ofReal (transferDensity l r t (Z i) y))) :=
    fun i => inferInstanceAs (SigmaFinite (transferRow l r t (Z i)))
  rw [transferKernel_apply_of_pos hr hrt Z, volume_pi, cellPi, Measure.restrict_pi_pi]
  exact (LocalTest.pi_withDensity _ _ (fun i =>
    (transfer_density_measurable r t (Z i)).ennreal_ofReal)).symm

public theorem lintegral_transfer_pair {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1) {n : ℕ} (Z : Fin n → Plane)
    {i j : Fin n} (hij : i ≠ j) {W : Plane → ℝ} (hW : Measurable W) {u : ℝ}
    (hmass : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal u) :
    (∫⁻ Y, ENNReal.ofReal (W (Y i - Y j)) ∂transferKernel l n ((r,t),Z)) ≤
      ENNReal.ofReal (96*u/(t-r)) := by
  let μ (i : Fin n) := transferRow l r t (Z i)
  have hl₀ := zero_lt_one.trans_le hl
  have hr₀ := zero_lt_one.trans_le hr
  have hμ (i : Fin n) : IsProbabilityMeasure (μ i) := transferRow_probability hl₀ hlt hr₀ hrt _
  rw [transferKernel_eq_pi hl₀ hlt hr₀ hrt Z]
  change (∫⁻ Y, _ ∂Measure.pi μ) ≤ _
  have hi : Measurable (Function.eval i : (Fin n → Plane) → Plane) := measurable_pi_apply i
  have hj : Measurable (Function.eval j : (Fin n → Plane) → Plane) := measurable_pi_apply j
  have hmap :=
    ((iIndepFun_pi (μ := μ) fun _ => aemeasurable_id).indepFun hij).map_prod_eq_prod_map_map
      hi.aemeasurable hj.aemeasurable
  simp only [ (measurePreserving_eval (μ := μ) i).map_eq,
    (measurePreserving_eval (μ := μ) j).map_eq] at hmap
  let g (p : Plane × Plane) := ENNReal.ofReal (W (p.1-p.2))
  have hg : Measurable g := (hW.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [← lintegral_map hg (hi.prodMk hj), hmap, lintegral_prod _ hg.aemeasurable]
  have hrow (x : Plane) : (∫⁻ y, g (x,y) ∂μ j) ≤ ENNReal.ofReal (96*u/(t-r)) := by
    have hgm : Measurable (fun y => g (x,y)) := hg.comp measurable_prodMk_left
    change (∫⁻ y, g (x,y) ∂(volume.restrict (cell l)).withDensity
      (fun y => ENNReal.ofReal (transferDensity l r t (Z j) y))) ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul _
      (transfer_density_measurable r t (Z j)).ennreal_ofReal hgm]
    calc
      _ ≤ ∫⁻ y in cell l, ENNReal.ofReal (96/(t-r)) * g (x,y) :=
        lintegral_mono fun y =>
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (KPZ.transferDensity_le_inv_gap hl hlt hr hrt
            hgap _ _)) _
      _ ≤ ENNReal.ofReal (96/(t-r)) * ENNReal.ofReal u := by
        rw [lintegral_const_mul _ hgm]
        gcongr
        exact hmass x
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  exact (lintegral_mono hrow).trans_eq (by simp)

end KPZ.Trial
