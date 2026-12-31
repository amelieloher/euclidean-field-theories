module

public import KPZ.Proofs.Sec05.Trial.Transfer
public import KPZ.Proofs.Sec06.OneStep.RowMoment
import KPZ.Proofs.Sec05.Trial.Pair
import KPZ.Proofs.Common.TransferDensity
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
The product-row estimate with one weight coordinate in Lemma 6.6.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OneStep

open Trial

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

private theorem weighted_pair_product {n : ℕ} (μ : Fin (n+1) → Measure Plane)
    [∀ j, IsProbabilityMeasure (μ j)] {i j k : Fin (n+1)} (hij : i ≠ j) (hkj : k ≠ j)
    (w : Plane → Plane → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (g : Plane → ℝ≥0∞) (hg : Measurable g) (B : ℝ≥0∞)
    (hrow : ∀ x, ∫⁻ y, w x y ∂μ j ≤ B) :
    (∫⁻ Y, w (Y i) (Y j) * g (Y k) ∂Measure.pi μ) ≤ B * (∫⁻ y, g y ∂μ k) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Plane) j
  let m := Measure.pi (fun a : Fin n => μ (j.succAbove a))
  have he := measurePreserving_piFinSuccAbove μ j
  obtain ⟨i',hi⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨k',hk⟩ := Fin.exists_succAbove_eq hkj
  let F (p : Plane × (Fin n → Plane)) := w (p.2 i') p.1 * g (p.2 k')
  have hp : Measurable (fun p : Plane × (Fin n → Plane) => (p.2 i',p.1)) :=
    ((measurable_pi_apply i').comp measurable_snd).prodMk measurable_fst
  have hq : Measurable (fun p : Plane × (Fin n → Plane) => p.2 k') :=
    (measurable_pi_apply k').comp measurable_snd
  have hf : Measurable F := (hw.comp hp).mul (hg.comp hq)
  have hcomp (Y : Fin (n+1) → Plane) : F (e Y) = w (Y i) (Y j) * g (Y k) := by
    change w (Y (j.succAbove i')) (Y j) * g (Y (j.succAbove k')) = _
    rw [hi, hk]
  simp_rw [← hcomp]
  rw [he.lintegral_comp hf, lintegral_prod_symm _ hf.aemeasurable]
  change (∫⁻ X, ∫⁻ y, w (X i') y * g (X k') ∂μ j ∂m) ≤ _
  calc
    _ ≤ ∫⁻ X, B * g (X k') ∂m := by
      apply lintegral_mono
      intro X
      change (∫⁻ y, w (X i') y * g (X k') ∂μ j) ≤ B * g (X k')
      rw [lintegral_mul_const _ (show Measurable (fun y => w (X i') y) from
        hw.comp measurable_prodMk_left)]
      exact mul_le_mul_left (hrow _) _
    _ = _ := by
      have hgm : Measurable (fun X : Fin n → Plane => g (X k')) :=
        hg.comp (measurable_pi_apply k')
      rw [lintegral_const_mul _ hgm]
      congr 1
      have hμk := (measurePreserving_eval
        (μ := fun a : Fin n => μ (j.succAbove a)) k').lintegral_comp hg
      exact hμk.trans (by rw [hk])

public theorem weighted_transfer_pair {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1)
    {n : ℕ} (Z : Fin (n+1) → Plane) {i j k : Fin (n+1)} (hij : i ≠ j)
    {W : Plane → ℝ} (hW : Measurable W) {A B : ℝ} (hA : ∀ x, W x ≤ A)
    (hmass : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal B)
    (hmass' : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (y-x))) ≤ ENNReal.ofReal B) :
    (∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) * ENNReal.ofReal (torusNorm l (Y k))
      ∂transferKernel l (n+1) ((r,t),Z)) ≤ ENNReal.ofReal (min A (96*B/(t-r))) *
        ENNReal.ofReal ((5 + freeHeatBound) * (1 + torusNorm l (Z k))) := by
  let μ (i : Fin (n+1)) := transferRow l r t (Z i)
  have hl₀ := zero_lt_one.trans_le hl
  have hr₀ := zero_lt_one.trans_le hr
  let (a : Fin (n+1)) : IsProbabilityMeasure (μ a) := transferRow_probability hl₀ hlt hr₀ hrt _
  rw [transferKernel_eq_pi hl₀ hlt hr₀ hrt Z]
  let g (y : Plane) := ENNReal.ofReal (torusNorm l y)
  have hg : Measurable g := (Metric.continuous_infDist_pt (s := lattice l)).measurable.ennreal_ofReal
  let C := ENNReal.ofReal (min A (96*B/(t-r)))
  have hrow (a : Fin (n+1)) (f : Plane → ℝ) (hf : Measurable f)
      (hfA : ∀ x, f x ≤ A) (hfB : (∫⁻ y in cell l, ENNReal.ofReal (f y)) ≤ ENNReal.ofReal B) :
      ∫⁻ y, ENNReal.ofReal (f y) ∂μ a ≤ C := by
    rw [show C = min (ENNReal.ofReal A) (ENNReal.ofReal (96*B/(t-r))) from ENNReal.ofReal_min _ _]
    apply le_min
    · exact (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hfA y)).trans_eq (by simp)
    · change (∫⁻ y, ENNReal.ofReal (f y) ∂(volume.restrict (cell l)).withDensity
        (fun y => ENNReal.ofReal (transferDensity l r t (Z a) y))) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul _ (transfer_density_measurable r t (Z a)).ennreal_ofReal
        hf.ennreal_ofReal]
      calc
        _ ≤ ∫⁻ y in cell l, ENNReal.ofReal (96/(t-r)) * ENNReal.ofReal (f y) :=
          lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (KPZ.transferDensity_le_inv_gap hl hlt hr hrt hgap (Z a) y)) _
        _ ≤ ENNReal.ofReal (96/(t-r)) * ENNReal.ofReal B := by
          rw [lintegral_const_mul _ hf.ennreal_ofReal]
          exact mul_le_mul_right hfB _
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hmain : (∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) * g (Y k) ∂Measure.pi μ) ≤
      C * (∫⁻ y, g y ∂μ k) := by
    by_cases hkj : k = j
    · exact weighted_pair_product μ hij.symm (hkj ▸ hij.symm)
        (fun x y => ENNReal.ofReal (W (y-x)))
        (hW.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal g hg C
        (fun x => hrow i _ (hW.comp (measurable_id.sub_const x)) (fun _ => hA _) (hmass' x))
    · exact weighted_pair_product μ hij hkj
        (fun x y => ENNReal.ofReal (W (x-y)))
        (hW.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal g hg C
        (fun x => hrow j _ (hW.comp (measurable_const.sub measurable_id)) (fun _ => hA _) (hmass x))
  exact hmain.trans (mul_le_mul_right (transferRow_torusNorm hl hlt hr hrt hgap (Z k)) _)

public theorem transfer_coordinate_weight {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1)
    {n : ℕ} (Z : Fin n → Plane) (k : Fin n) :
    (∫⁻ Y, ENNReal.ofReal (torusNorm l (Y k)) ∂transferKernel l n ((r,t),Z)) ≤
      ENNReal.ofReal ((5 + freeHeatBound) * (1 + torusNorm l (Z k))) := by
  let μ (i : Fin n) := transferRow l r t (Z i)
  have hl₀ := zero_lt_one.trans_le hl
  have hr₀ := zero_lt_one.trans_le hr
  let (a : Fin n) : IsProbabilityMeasure (μ a) := transferRow_probability hl₀ hlt hr₀ hrt _
  rw [transferKernel_eq_pi hl₀ hlt hr₀ hrt Z]
  let g (y : Plane) := ENNReal.ofReal (torusNorm l y)
  have hg : Measurable g := (Metric.continuous_infDist_pt (s := lattice l)).measurable.ennreal_ofReal
  change (∫⁻ Y, g (Y k) ∂Measure.pi μ) ≤ _
  rw [(measurePreserving_eval (μ := μ) k).lintegral_comp hg]
  exact transferRow_torusNorm hl hlt hr hrt hgap (Z k)

end KPZ.OneStep
