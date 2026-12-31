module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Foundations.Weight.Lattice
public import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
public import KPZ.Proofs.Sec05.Trial.Transfer
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Basic
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.FiniteProducts
import KPZ.Proofs.Common.Lattice

/-!
# Periodizing the two-time free transfer

The lift in Section 5.1 applies to the joint measure at the two
times. Folding the conditioning position first periodizes the transition
heat kernel. Folding the future position then periodizes its final heat kernel.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {l : ℝ≥0∞} {n : ℕ}

private abbrev Positions (n : ℕ) := Fin n → Plane

private abbrev Shifts (l : ℝ≥0∞) (n : ℕ) := Fin n → lattice l

private def vector {l : ℝ≥0∞} (β : Shifts l n) : Positions n := fun i => β i

private theorem lintegral_fold (hl : 0 < l) {f : Positions n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y) = ∫⁻ y in cellPi l n, ∑' β : Shifts l n, f (y + vector β) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let μ : Measure (Positions n) := volume.restrict (cellPi l n)
  let shift (β : Shifts l n) (y : Positions n) := y + vector β
  have hs (β : Shifts l n) : Measurable (shift β) := measurable_id.add_const _
  have hμ : μ = Measure.pi (fun _ : Fin n => volume.restrict (cell l)) := by
    dsimp only [μ]
    rw [volume_pi, cellPi, Measure.restrict_pi_pi]
  have hvol : (volume : Measure (Positions n)) = Measure.sum (fun β => μ.map (shift β)) := by
    rw [volume_pi]
    apply Measure.pi_eq
    intro A hA
    rw [Measure.sum_apply _ (MeasurableSet.univ_pi hA)]
    have he (β : Shifts l n) :
        μ.map (shift β) (Set.univ.pi A) =
          ∏ i, ((volume.restrict (cell l)).map (fun x : Plane => x + (β i : Plane))) (A i) := by
      rw [Measure.map_apply (hs β) (MeasurableSet.univ_pi hA), hμ]
      have hp : shift β ⁻¹' (Set.univ.pi A) =
          Set.univ.pi (fun i => (fun x : Plane => x + (β i : Plane)) ⁻¹' A i) := rfl
      rw [hp, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ =>
        (Measure.map_apply (measurable_id.add_const _) (hA i)).symm
    simp_rw [he]
    rw [KPZ.tsum_prod_fin (fun i (β : lattice l) =>
      ((volume.restrict (cell l)).map (fun x : Plane => x + (β : Plane))) (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.sum_apply _ (hA i), KPZ.sum_map_volume_restrict_cell hl]
  change (∫⁻ y, f y ∂volume) = ∫⁻ y, ∑' β, f (shift β y) ∂μ
  have hm (β : Shifts l n) : Measurable (fun y => f (shift β y)) := hf.comp (hs β)
  rw [hvol, lintegral_sum_measure, lintegral_tsum (fun β => (hm β).aemeasurable)]
  exact tsum_congr fun β => lintegral_map hf (hs β)

private def planarHeatProduct (s : ℝ) (z : Fin n → Plane) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (heatKernel s (z i))

@[expose] def torusHeatProduct (l : ℝ≥0∞) (s : ℝ) (z : Fin n → Plane) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (periodize l (heatKernel s) (z i))

private theorem measurable_planarHeatProduct (s : ℝ) :
    Measurable (planarHeatProduct (n := n) s) := by
  apply Finset.measurable_prod
  intro i _
  have hc : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
  exact hc.measurable.ennreal_ofReal.comp (measurable_pi_apply i)

private def negLattice (l : ℝ≥0∞) : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun _ => Subtype.ext (neg_neg _)
      right_inv := fun _ => Subtype.ext (neg_neg _) }

private theorem neg_shift_sum {s : ℝ} (hl : 0 < l.toReal) (hs : 0 < s) (z : Positions n) :
    (∑' β : Shifts l n, planarHeatProduct s (z - vector β)) = torusHeatProduct l s z := by
  simp only [planarHeatProduct, torusHeatProduct, Pi.sub_apply, vector]
  rw [KPZ.tsum_prod_fin (fun i (β : lattice l) => ENNReal.ofReal (heatKernel s (z i - β)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ((negLattice l).tsum_eq (fun β => ENNReal.ofReal (heatKernel s (z i - β))))]
  simpa only [negLattice, Equiv.coe_fn_mk, sub_neg_eq_add, moments_periodizeENN] using
    (moments_periodizeENN_ofReal l (fun x => by unfold heatKernel; positivity)
      (freeHeat_summable hl.ne' hs (z i))).symm

private theorem pos_shift_sum {s : ℝ} (hl : 0 < l.toReal) (hs : 0 < s) (z : Positions n) :
    (∑' β : Shifts l n, planarHeatProduct s (z + vector β)) = torusHeatProduct l s z := by
  let E : Shifts l n ≃ Shifts l n := Equiv.piCongrRight (fun _ => negLattice l)
  rw [← (E.tsum_eq (fun β => planarHeatProduct s (z + vector β)))]
  convert neg_shift_sum hl hs z using 1
  apply tsum_congr
  intro β
  congr 1

private theorem torusHeatProduct_periodic (s : ℝ) :
    IsPeriodicTest l (torusHeatProduct l (n := n) s) := by
  intro β hb z
  exact Finset.prod_congr rfl fun i _ =>
    congrArg ENNReal.ofReal (WeightAux.periodize_add_lattice l (heatKernel s) (z i) (hb i))

private theorem measurable_torusHeatProduct (hl : 0 < l.toReal) {s : ℝ} (hs : 0 < s) :
    Measurable (torusHeatProduct l (n := n) s) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have he : torusHeatProduct l (n := n) s =
      (fun z => ∑' β : Shifts l n, planarHeatProduct s (z - vector β)) :=
    funext fun z => (neg_shift_sum hl hs z).symm
  rw [he]
  exact Measurable.tsum fun β =>
    (measurable_planarHeatProduct s).comp (measurable_id.sub_const _)

private theorem fold_free_joint (hl : 0 < l) (hlt : l < ⊤) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) {k f : (Fin n → Plane) → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) (hkp : IsPeriodicTest l k) (hfp : IsPeriodicTest l f) :
    (∫⁻ z, k z * ∫⁻ x, planarHeatProduct σ (x - z) * (planarHeatProduct ρ x * f x)) =
      ∫⁻ z in cellPi l n, k z *
        ∫⁻ x in cellPi l n, torusHeatProduct l σ (x - z) * (torusHeatProduct l ρ x * f x) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  let pσ := planarHeatProduct (n := n) σ
  let pρ := planarHeatProduct (n := n) ρ
  let Hσ := torusHeatProduct l (n := n) σ
  let Hρ := torusHeatProduct l (n := n) ρ
  have hσm := measurable_planarHeatProduct (n := n) σ
  have hρm := measurable_planarHeatProduct (n := n) ρ
  have hHm := measurable_torusHeatProduct (n := n) hL hσ
  have hj : Measurable (fun z => ∫⁻ x, pσ (x - z) * (pρ x * f x)) := by
    have hJ : Measurable (fun p : Positions n × Positions n =>
        pσ (p.2 - p.1) * (pρ p.2 * f p.2)) :=
      (hσm.comp (measurable_snd.sub measurable_fst)).mul ((hρm.mul hf).comp measurable_snd)
    exact hJ.lintegral_prod_right'
  rw [lintegral_fold hl (f := fun z => k z * ∫⁻ x, pσ (x - z) * (pρ x * f x))
    (hk.mul hj)]
  apply lintegral_congr
  intro z
  have hz (x : Positions n) (β : Shifts l n) : x - (z + vector β) = x - z - vector β := by abel
  have hkp' (β : Shifts l n) := hkp (vector β) (fun i => (β i).property) z
  simp_rw [hkp', hz]
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun β x => pσ (x - z - vector β) * (pρ x * f x))
    (fun β => ((hσm.comp ((measurable_id.sub_const _).sub_const _)).mul (hρm.mul hf)).aemeasurable)]
  simp_rw [ENNReal.tsum_mul_right]
  simp_rw [pσ, neg_shift_sum hL hσ]
  congr 1
  rw [lintegral_fold hl (f := fun x => Hσ (x - z) * (pρ x * f x))
    ((hHm.comp (measurable_id.sub_const _)).mul (hρm.mul hf))]
  apply lintegral_congr
  intro x
  have hx (β : Shifts l n) : x + vector β - z = (x - z) + vector β := by abel
  have hHp (β : Shifts l n) := torusHeatProduct_periodic (l := l) σ (vector β)
    (fun i => (β i).property) (x - z)
  have hfp' (β : Shifts l n) := hfp (vector β) (fun i => (β i).property) x
  simp_rw [Hσ, pρ, hx, hHp, hfp', ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, pos_shift_sum hL hρ]

@[expose] def torusFree (l : ℝ≥0∞) (σ ρ : ℝ) (f : (Fin n → Plane) → ℝ≥0∞)
    (z : Fin n → Plane) : ℝ≥0∞ :=
  (∫⁻ x in cellPi l n, torusHeatProduct l σ (x - z) * (torusHeatProduct l ρ x * f x)) /
    torusHeatProduct l (σ + ρ) z

private theorem measurable_torusFree (hl : 0 < l.toReal) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (torusFree l σ ρ f) := by
  have hj : Measurable (fun p : Positions n × Positions n =>
      torusHeatProduct l σ (p.2 - p.1) * (torusHeatProduct l ρ p.2 * f p.2)) :=
    ((measurable_torusHeatProduct hl hσ).comp (measurable_snd.sub measurable_fst)).mul
      (((measurable_torusHeatProduct hl hρ).mul hf).comp measurable_snd)
  exact (hj.lintegral_prod_right' (ν := volume.restrict (cellPi l n))).div
    (measurable_torusHeatProduct hl (add_pos hσ hρ))

private theorem torusFree_periodic (σ ρ : ℝ) (f : (Fin n → Plane) → ℝ≥0∞) :
    IsPeriodicTest l (torusFree l σ ρ f) := by
  intro β hb z
  have he (x : Positions n) : x - (z + β) = (x - z) + (-β) := by abel
  simp_rw [torusFree, he, torusHeatProduct_periodic σ (-β) (fun i => WeightAux.neg_mem_lattice (hb i)),
    torusHeatProduct_periodic (σ + ρ) β hb]

private theorem torusHeatProduct_finite (s : ℝ) (z : Fin n → Plane) :
    torusHeatProduct l s z ≠ ⊤ := by
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem torusHeatProduct_pos (hl : 0 < l.toReal) {s : ℝ} (hs : 0 < s) (z : Fin n → Plane) :
    0 < torusHeatProduct l s z :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (freeHeat_periodized_pos hl.ne' hs (z i))).ne')

private theorem readout_free_joint (hl : 0 < l) (hlt : l < ⊤) {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) {k f : (Fin n → Plane) → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) (hkp : IsPeriodicTest l k) (hfp : IsPeriodicTest l f) :
    (∫⁻ z, k z * ∫⁻ x, planarHeatProduct σ (x - z) * (planarHeatProduct ρ x * f x)) =
      ∫⁻ z, (planarHeatProduct (σ + ρ) z * k z) * torusFree l σ ρ f z := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  let k' (z : Positions n) := k z * torusFree l σ ρ f z
  have hk'm : Measurable k' := hk.mul (measurable_torusFree hL hσ hρ hf)
  have hk'p : IsPeriodicTest l k' := fun β hb z => by
    simp only [k', hkp β hb, torusFree_periodic σ ρ f β hb]
  rw [fold_free_joint hl hlt hσ hρ hk hf hkp hfp]
  have hR : (fun z => (planarHeatProduct (σ + ρ) z * k z) * torusFree l σ ρ f z) =
      fun z => k' z * planarHeatProduct (σ + ρ) z := by
    funext z
    dsimp only [k']
    ac_rfl
  rw [hR, lintegral_fold hl (f := fun z => k' z * planarHeatProduct (σ + ρ) z)
    (hk'm.mul (measurable_planarHeatProduct _))]
  apply lintegral_congr
  intro z
  have hk'' (β : Shifts l n) := hk'p (vector β) (fun i => (β i).property) z
  simp_rw [hk'', ENNReal.tsum_mul_left, pos_shift_sum hL (add_pos hσ hρ)]
  unfold k' torusFree
  rw [mul_assoc, ENNReal.div_mul_cancel (torusHeatProduct_pos hL (add_pos hσ hρ) z).ne'
    (torusHeatProduct_finite _ _)]

private theorem planarHeatProduct_pos {s : ℝ} (hs : 0 < s) (z : Fin n → Plane) :
    0 < planarHeatProduct s z :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (by unfold heatKernel; positivity)).ne')

private theorem planarHeatProduct_finite (s : ℝ) (z : Fin n → Plane) :
    planarHeatProduct s z ≠ ⊤ := by
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem bridge_joinDensity_origin {t r S : ℝ} (htr : t < r) (hrS : r < S)
    (Z X : Fin n → Plane) :
    FeynmanKac.joinDensityPi t r S Z 0 X =
      planarHeatProduct (r - t) (X - Z) * planarHeatProduct (S - r) X /
        planarHeatProduct (S - t) Z := by
  have hσ := sub_pos.mpr htr
  have hρ := sub_pos.mpr hrS
  have hΔ := sub_pos.mpr (htr.trans hrS)
  simp only [FeynmanKac.joinDensityPi, FeynmanKac.joinDensity, planarHeatProduct, Pi.sub_apply,
    Pi.zero_apply, ← Finset.prod_mul_distrib]
  rw [← ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.prod_congr rfl
  intro i _
  rw [KPZ.heatKernel_sub_swap _ 0 (X i), KPZ.heatKernel_sub_swap _ 0 (Z i), sub_zero, sub_zero,
    ENNReal.ofReal_div_of_pos (by unfold heatKernel; positivity),
    ENNReal.ofReal_mul (by unfold heatKernel; positivity)]

theorem lintegral_maximiser_transfer (hl : 0 < l) (hlt : l < ⊤)
    {t r S : ℝ} (htr : t < r) (hrS : r < S) {h : Height} (hh : IsPeriodic l h)
    {k f : (Fin n → Plane) → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) (hkp : IsPeriodicTest l k) (hfp : IsPeriodicTest l f) :
    (∫⁻ Z, k Z * (∫⁻ X, FeynmanKac.joinDensityPi t r S Z 0 X * f X)
      ∂Measure.pi (fun _ : Fin n => maximiser (S - t) h 0)) =
      ∫⁻ Z, k Z * torusFree l (r - t) (S - r) f Z
        ∂Measure.pi (fun _ : Fin n => maximiser (S - t) h 0) := by
  let Δ := S - t
  have hΔ : 0 < Δ := sub_pos.mpr (htr.trans hrS)
  let c (Z : Positions n) := ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight Δ h 0))
  have hc : Measurable c := Finset.measurable_prod _ fun i _ =>
    ((h.continuous.measurable.sub_const _).exp.ennreal_ofReal.comp (measurable_pi_apply i))
  have hcp : IsPeriodicTest l c := by
    intro β hβ X
    exact Finset.prod_congr rfl fun i _ =>
      congrArg (fun u => ENNReal.ofReal (Real.exp (u - smoothedHeight Δ h 0))) (hh _ (hβ i) _)
  let d (z : Plane) := ENNReal.ofReal (heatKernel Δ (0 - z) * Real.exp (h z - smoothedHeight Δ h 0))
  have hd : Measurable d := by
    have hcH : Continuous (heatKernel Δ) := by unfold heatKernel; fun_prop
    exact ((hcH.measurable.comp (measurable_const.sub measurable_id)).mul
      ((h.continuous.measurable.sub_const _).exp)).ennreal_ofReal
  have hm : Measure.pi (fun _ : Fin n => maximiser Δ h 0) =
      (volume : Measure (Positions n)).withDensity (fun Z => planarHeatProduct Δ Z * c Z) := by
    unfold maximiser
    rw [LocalTest.pi_withDensity _ _ (fun _ => hd), volume_pi]
    congr 1
    funext Z
    simp only [planarHeatProduct, c, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [d]
    rw [KPZ.heatKernel_sub_swap Δ 0 (Z i), sub_zero,
      ENNReal.ofReal_mul (by unfold heatKernel; positivity : 0 ≤ heatKernel Δ (Z i))]
  have hfσ : Measurable (fun Z => ∫⁻ X, FeynmanKac.joinDensityPi t r S Z 0 X * f X) := by
    have hσ := measurable_planarHeatProduct (n := n) (r - t)
    have hρ := measurable_planarHeatProduct (n := n) (S - r)
    have hΔ := measurable_planarHeatProduct (n := n) Δ
    simp_rw [bridge_joinDensity_origin htr hrS]
    have hJ : Measurable (fun p : Positions n × Positions n =>
        (planarHeatProduct (r - t) (p.2 - p.1) * planarHeatProduct (S - r) p.2 /
          planarHeatProduct Δ p.1) * f p.2) :=
      ((((hσ.comp (measurable_snd.sub measurable_fst)).mul (hρ.comp measurable_snd)).div
        (hΔ.comp measurable_fst)).mul (hf.comp measurable_snd))
    exact hJ.lintegral_prod_right'
  have hg (z : Positions n) : Measurable
      (fun X => planarHeatProduct (r - t) (X - z) * (planarHeatProduct (S - r) X * f X)) :=
    ((measurable_planarHeatProduct _).comp (measurable_id.sub_const _)).mul
      ((measurable_planarHeatProduct _).mul hf)
  have hTor := measurable_torusFree (ENNReal.toReal_pos hl.ne' hlt.ne) (sub_pos.mpr htr)
    (sub_pos.mpr hrS) hf
  have hD : Measurable (fun Z : Positions n => planarHeatProduct Δ Z * c Z) :=
    (measurable_planarHeatProduct _).mul hc
  change (∫⁻ Z, _ ∂Measure.pi (fun _ : Fin n => maximiser Δ h 0)) = _
  rw [hm, lintegral_withDensity_eq_lintegral_mul _ hD
    (g := fun Z => k Z * (∫⁻ X, FeynmanKac.joinDensityPi t r S Z 0 X * f X)) (hk.mul hfσ),
    lintegral_withDensity_eq_lintegral_mul _ hD (g := fun Z => k Z * torusFree l (r-t) (S-r) f Z)
      (hk.mul hTor)]
  have he (z : Positions n) :
      (planarHeatProduct Δ z * c z) * (k z * ∫⁻ X, FeynmanKac.joinDensityPi t r S z 0 X * f X) =
        (c z * k z) * ∫⁻ X, planarHeatProduct (r - t) (X - z) *
          (planarHeatProduct (S - r) X * f X) := by
    simp_rw [bridge_joinDensity_origin htr hrS, div_eq_mul_inv]
    have hcomm (X : Positions n) :
        planarHeatProduct (r - t) (X - z) * planarHeatProduct (S - r) X *
          (planarHeatProduct Δ z)⁻¹ * f X =
        (planarHeatProduct Δ z)⁻¹ * (planarHeatProduct (r - t) (X - z) *
          (planarHeatProduct (S - r) X * f X)) := by ac_rfl
    dsimp only [Δ] at hcomm
    simp_rw [hcomm, lintegral_const_mul _ (hg z)]
    rw [show (planarHeatProduct Δ z * c z) *
      (k z * ((planarHeatProduct Δ z)⁻¹ *
        ∫⁻ X, planarHeatProduct (r - t) (X - z) * (planarHeatProduct (S - r) X * f X))) =
      (planarHeatProduct Δ z * (planarHeatProduct Δ z)⁻¹) *
        ((c z * k z) * ∫⁻ X, planarHeatProduct (r - t) (X - z) *
          (planarHeatProduct (S - r) X * f X)) by ac_rfl]
    rw [ENNReal.mul_inv_cancel (planarHeatProduct_pos (sub_pos.mpr (htr.trans hrS)) z).ne'
      (planarHeatProduct_finite _ _), one_mul]
  simp_rw [Pi.mul_apply, he]
  have htimes : r - t + (S - r) = Δ := by dsimp [Δ]; ring
  rw [readout_free_joint hl hlt (sub_pos.mpr htr) (sub_pos.mpr hrS)
    (k := fun z => c z * k z) (hc.mul hk) hf
    (fun β hb X => by simp only [hcp β hb, hkp β hb]) hfp, htimes]
  apply lintegral_congr
  intro z
  ac_rfl

theorem torusFree_lintegral_kernel (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (f : (Fin n → Plane) → ℝ≥0∞)
    (hf : Measurable f) (z : Fin n → Plane) :
    torusFree l (t - r) r f z = ∫⁻ x, f x ∂Trial.transferKernel l n ((r,t),z) := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  rw [Trial.transferKernel_apply_of_pos hr hrt, torusFree, sub_add_cancel]
  have hD (x : Positions n) :
      ∏ i, ENNReal.ofReal (transferDensity l r t (z i) (x i)) =
        torusHeatProduct l (t - r) (x - z) * torusHeatProduct l r x / torusHeatProduct l t z := by
    simp only [torusHeatProduct, Pi.sub_apply, ← Finset.prod_mul_distrib]
    rw [← ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)]
    apply Finset.prod_congr rfl
    intro i _
    rw [transferDensity, ENNReal.ofReal_div_of_pos (freeHeat_periodized_pos hL.ne' (hr.trans hrt) _),
      ENNReal.ofReal_mul (freeHeat_periodized_pos hL.ne' (sub_pos.mpr hrt) _).le]
  simp_rw [hD]
  have hme : Measurable (fun x : Positions n =>
      torusHeatProduct l (t-r) (x-z) * (torusHeatProduct l r x * f x)) :=
    ((measurable_torusHeatProduct hL (sub_pos.mpr hrt)).comp (measurable_id.sub_const _)).mul
      ((measurable_torusHeatProduct hL hr).mul hf)
  rw [lintegral_withDensity_eq_lintegral_mul _
    (f := fun x => torusHeatProduct l (t-r) (x-z) * torusHeatProduct l r x / torusHeatProduct l t z)
    (((measurable_torusHeatProduct hL (sub_pos.mpr hrt)).comp (measurable_id.sub_const _)).mul
      (measurable_torusHeatProduct hL hr) |>.div_const _) hf]
  rw [div_eq_mul_inv, mul_comm, ← lintegral_const_mul _ hme]
  exact lintegral_congr fun x => by
    simp only [Pi.mul_apply, div_eq_mul_inv]
    ac_rfl

end KPZ.Foundations.Value
