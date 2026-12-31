module

public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.Flow.Value.CellTransfer
import KPZ.Proofs.Foundations.FormBound.BridgeEval
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import KPZ.Proofs.Common.Bridge
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.FiniteProducts
import KPZ.Proofs.Common.Lattice

/-! Free position transfers at Section 6.3: periodization, generalizing the private
`heat_product_cell` used in `lintegral_transferDensity` to shifted endpoints, and the
endpoint bridge calculation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set KPZ.Foundations.Value
open scoped ENNReal

namespace KPZ.Foundations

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

private theorem measurable_torusHeatProduct (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    Measurable (torusHeatProduct l (n := n) s) := by
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · have he (z : Positions n) : torusHeatProduct ⊤ s z = planarHeatProduct s z := by
      simp only [torusHeatProduct, planarHeatProduct, periodize_top]
    rw [funext he]
    exact measurable_planarHeatProduct s
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have he : torusHeatProduct l (n := n) s =
      (fun z => ∑' β : Shifts l n, planarHeatProduct s (z - vector β)) :=
    funext fun z => (neg_shift_sum hL hs z).symm
  rw [he]
  exact Measurable.tsum fun β =>
    (measurable_planarHeatProduct s).comp (measurable_id.sub_const _)

private theorem cellPi_top : cellPi ⊤ n = univ := by simp [cellPi, cell_top]

private theorem heatProduct_pos (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Positions n) :
    torusHeatProduct l s x ≠ 0 := by
  unfold torusHeatProduct
  refine Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr ?_).ne'
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · rw [periodize_top]
    unfold heatKernel
    positivity
  · exact freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs _

private theorem heatProduct_finite (s : ℝ) (x : Positions n) :
    torusHeatProduct l s x ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem heatProduct_even (l : ℝ≥0∞) (s : ℝ) (x : Positions n) :
    torusHeatProduct l s (-x) = torusHeatProduct l s x := by
  unfold torusHeatProduct
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  unfold periodize
  rw [← (negLattice l).tsum_eq (fun β => heatKernel s (-x i - β))]
  congr 1
  apply tsum_congr
  intro β
  change heatKernel s (-x i - -(β : Plane)) = heatKernel s (x i - β)
  rw [show -x i - -(β : Plane) = -(x i - β) by abel]
  simp only [heatKernel, norm_neg]

private theorem heatProduct_cell_mass (hl : 0 < l) {s : ℝ} (hs : 0 < s) (z : Positions n) :
    (∫⁻ x in cellPi l n, torusHeatProduct l s (x - z)) = 1 := by
  have hp : (∫⁻ x : Positions n, planarHeatProduct s x) = 1 := by
    rw [volume_pi]
    unfold planarHeatProduct
    have hm : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel s x)) := by
      unfold heatKernel
      fun_prop
    rw [FeynmanKac.lintegral_fin_prod (fun _ => fun x => ENNReal.ofReal (heatKernel s x))
      (fun _ => hm)]
    simp only [resolvent_lintegral_heatKernel hs, Finset.prod_const_one]
  have hp' : (∫⁻ x : Positions n, planarHeatProduct s (x - z)) = 1 := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      ((measurePreserving_add_right volume (-z)).lintegral_comp
        (measurable_planarHeatProduct s)).trans hp
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · simpa only [torusHeatProduct, planarHeatProduct, periodize_top, cellPi_top,
      Measure.restrict_univ] using hp'
  · rw [← hp', lintegral_fold hl (f := fun x => planarHeatProduct s (x-z))
      ((measurable_planarHeatProduct s).comp (measurable_id.sub_const z))]
    have he (x : Positions n) (β : Shifts l n) : x + vector β - z = x - z + vector β := by abel
    simp_rw [he, pos_shift_sum (ENNReal.toReal_pos hl.ne' hlt.ne) hs]

private theorem heatProduct_planar_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x z : Positions n) :
    (∫⁻ y : Positions n, planarHeatProduct a (y - x) * planarHeatProduct b (z - y)) =
      planarHeatProduct (a + b) (z - x) := by
  have he {t : ℝ} (ht : 0 < t) (u v : Positions n) :
      feynmanKacKernel (fun _ : Positions n => 0) 0 t u v = planarHeatProduct t (v - u) := by
    simp [feynmanKacKernel, planarHeatProduct]
  simpa only [he ha, he hb, he (add_pos ha hb)] using
    ((feynmanKacKernelLaws n (fun _ => 0) measurable_const 0 (by simp)
      0 a b ha hb x z).2).symm

private theorem heatProduct_cell_comp (hl : 0 < l) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x z : Positions n) :
    (∫⁻ y in cellPi l n, torusHeatProduct l a (y - x) * torusHeatProduct l b (z - y)) =
      torusHeatProduct l (a + b) (z - x) := by
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · simpa only [torusHeatProduct, planarHeatProduct, periodize_top, cellPi_top, Measure.restrict_univ] using
      heatProduct_planar_comp ha hb x z
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  let H := torusHeatProduct l b (n := n)
  have hHm := measurable_torusHeatProduct (n := n) hl hb
  have hp := measurable_planarHeatProduct (n := n) a
  calc
    _ = ∫⁻ y, planarHeatProduct a (y - x) * H (z - y) := by
      rw [lintegral_fold hl (f := fun y => planarHeatProduct a (y - x) * H (z - y))
        ((hp.comp (measurable_id.sub_const x)).mul (hHm.comp (measurable_const.sub measurable_id)))]
      apply lintegral_congr
      intro y
      have hy (β : Shifts l n) : H (z - (y + vector β)) = H (z - y) := by
        rw [show z - (y + vector β) = z - y + (-vector β) by abel]
        exact torusHeatProduct_periodic b _ (fun i => WeightAux.neg_mem_lattice (β i).2) _
      simp_rw [hy, show ∀ β : Shifts l n, y + vector β - x = y - x + vector β by intro β; abel,
        ENNReal.tsum_mul_right, pos_shift_sum hL ha]
      rfl
    _ = ∑' β : Shifts l n, ∫⁻ y, planarHeatProduct a (y - x) *
        planarHeatProduct b ((z - vector β) - y) := by
      have he (y : Positions n) (β : Shifts l n) : z - y - vector β = z - vector β - y := by abel
      simp_rw [H, ← neg_shift_sum hL hb, ← ENNReal.tsum_mul_left, he]
      exact lintegral_tsum (fun β => ((hp.comp (measurable_id.sub_const x)).mul
        ((measurable_planarHeatProduct b).comp (measurable_const.sub measurable_id))).aemeasurable)
    _ = _ := by
      have he (β : Shifts l n) : z - vector β - x = z - x - vector β := by abel
      simp_rw [heatProduct_planar_comp ha hb, he, neg_shift_sum hL (add_pos ha hb)]

private def positionRow (l : ℝ≥0∞) (n : ℕ) (r t : ℝ) : Kernel (Positions n) (Positions n) :=
  (Trial.transferKernel l n).comap (fun Z => ((r,t),Z)) (measurable_const.prodMk measurable_id)

private theorem positionRow_density (hl : 0 < l) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (z : Positions n) :
    positionRow l n r t z = (volume.restrict (cellPi l n)).withDensity
      (fun x => torusHeatProduct l (t-r) (x-z) * torusHeatProduct l r x /
        torusHeatProduct l t z) := by
  change Trial.transferKernel l n ((r,t),z) = _
  rw [Trial.transferKernel_apply_of_pos hr hrt]
  congr 1
  funext x
  simp only [torusHeatProduct, Pi.sub_apply, ← Finset.prod_mul_distrib]
  rw [← ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp {s : ℝ} (hs : 0 < s) (y : Plane) : 0 < periodize l (heatKernel s) y := by
    rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
    · rw [periodize_top]
      unfold heatKernel
      positivity
    · exact freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hs _
  rw [transferDensity, ENNReal.ofReal_div_of_pos (hp (hr.trans hrt) _),
    ENNReal.ofReal_mul (hp (sub_pos.mpr hrt) _).le]

private theorem positionRow_lintegral (hl : 0 < l) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (z : Positions n) {g : Positions n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂positionRow l n r t z) =
      (∫⁻ x in cellPi l n, torusHeatProduct l (t-r) (x-z) * torusHeatProduct l r x * g x) /
        torusHeatProduct l t z := by
  rw [positionRow_density hl hr hrt]
  have hm : Measurable (fun x => torusHeatProduct l (t-r) (x-z) * torusHeatProduct l r x) :=
    ((measurable_torusHeatProduct (n := n) hl (sub_pos.mpr hrt)).comp
      (measurable_id.sub_const z)).mul (measurable_torusHeatProduct (n := n) hl hr)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm.div_const _) hg, div_eq_mul_inv]
  have he := lintegral_const_mul (μ := volume.restrict (cellPi l n))
    (torusHeatProduct l t z)⁻¹ (hm.mul hg)
  simp only [Pi.mul_apply] at he
  rw [mul_comm _ ((torusHeatProduct l t z)⁻¹), ← he]
  exact lintegral_congr fun x => by
    simp only [Pi.mul_apply, div_eq_mul_inv]
    ring

private theorem positionRow_markov (hl : 0 < l) {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    IsMarkovKernel (positionRow l n r t) := by
  refine ⟨fun z => ⟨?_⟩⟩
  rw [← lintegral_one, positionRow_lintegral hl hr hrt z measurable_const]
  simp only [mul_one]
  have he (x : Positions n) : torusHeatProduct l (t-r) (x - z) =
      torusHeatProduct l (t-r) (z - x) := by
    rw [show x - z = -(z - x) by abel, heatProduct_even]
  simp_rw [he, mul_comm (torusHeatProduct l (t-r) _)]
  rw [show (fun x => torusHeatProduct l r x * torusHeatProduct l (t-r) (z-x)) =
    (fun x : Positions n => torusHeatProduct l r (x-0) * torusHeatProduct l (t-r) (z-x)) by
    simp only [sub_zero], heatProduct_cell_comp hl hr (sub_pos.mpr hrt), sub_zero,
    add_sub_cancel, ENNReal.div_self (heatProduct_pos hl (hr.trans hrt) z)
      (heatProduct_finite _ _)]

private theorem positionRow_integral {r t : ℝ} (hr : 0 < r) (f : Positions n → ℝ)
    (hf : Measurable f) (z : Positions n) :
    (∫ x, f x ∂positionRow l n r t z) = freeTransfer l r t f z :=
  Trial.transferKernel_integral hr f hf z

private theorem freeTransfer_bound_meas_periodic (hl : 0 < l) {r t : ℝ} (hr : 0 < r)
    (f : Positions n → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∀ z, |freeTransfer l r t f z| ≤ 1) ∧ Measurable (freeTransfer l r t f) ∧
      IsPeriodicTest l (freeTransfer l r t f) := by
  by_cases hrt : r < t
  · let _ : IsMarkovKernel (positionRow l n r t) := positionRow_markov hl hr hrt
    have he : freeTransfer l r t f = fun z => ∫ x, f x ∂positionRow l n r t z :=
      funext fun z => (positionRow_integral hr f hf z).symm
    rw [he]
    refine ⟨fun z => ?_, hf.stronglyMeasurable.integral_kernel.measurable, ?_⟩
    · simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := positionRow l n r t z)
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)))
    · intro β hβ X
      change (∫ x, f x ∂positionRow l n r t (X + β)) = ∫ x, f x ∂positionRow l n r t X
      rw [positionRow_density hl hr hrt, positionRow_density hl hr hrt]
      congr 2
      funext Y
      rw [show Y - (X + β) = Y - X + (-β) by abel,
        torusHeatProduct_periodic (l := l) (t-r) (-β) (fun i => WeightAux.neg_mem_lattice (hβ i)),
        torusHeatProduct_periodic _ _ hβ]
  · have he : freeTransfer l r t f = f := funext fun _ => by rw [freeTransfer, ite_eq_right hrt]
    rw [he]
    exact ⟨hb, hf, hp⟩

private theorem positionRow_comp_lintegral (hl : 0 < l) {r s t : ℝ}
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (z : Positions n)
    {g : Positions n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, ∫⁻ x, g x ∂positionRow l n r s y ∂positionRow l n s t z) =
      ∫⁻ x, g x ∂positionRow l n r t z := by
  let H := torusHeatProduct l (n := n)
  have hs := hr.trans hrs
  have hm (u : ℝ) (hu : 0 < u) : Measurable (H u) := measurable_torusHeatProduct hl hu
  have hrg : Measurable (fun x => H r x * g x) := (hm r hr).mul hg
  have hinner : Measurable (fun y => ∫⁻ x, g x ∂positionRow l n r s y) :=
    hg.lintegral_kernel
  rw [positionRow_lintegral hl hs hst z hinner, positionRow_lintegral hl hr (hrs.trans hst) z hg]
  congr 1
  simp_rw [positionRow_lintegral hl hr hrs _ hg]
  have hc (y : Positions n) :
      H (t-s) (y-z) * H s y *
        ((∫⁻ x in cellPi l n, H (s-r) (x-y) * H r x * g x) / H s y) =
      ∫⁻ x in cellPi l n, H (t-s) (y-z) * H (s-r) (x-y) * (H r x * g x) := by
    let J := ∫⁻ x in cellPi l n, H (s-r) (x-y) * H r x * g x
    change H (t-s) (y-z) * H s y * (J / H s y) = _
    rw [show H (t-s) (y-z) * H s y * (J / H s y) =
        H (t-s) (y-z) * J * (H s y / H s y) by simp only [div_eq_mul_inv]; ac_rfl,
      ENNReal.div_self (heatProduct_pos hl hs y) (heatProduct_finite _ _), mul_one]
    have he := lintegral_const_mul (μ := volume.restrict (cellPi l n)) (H (t-s) (y-z))
      (((hm _ (sub_pos.mpr hrs)).comp (measurable_id.sub_const y)).mul (hm r hr) |>.mul hg)
    unfold J
    simp only [Pi.mul_apply, Function.comp_apply, id_eq] at he
    rw [← he]
    exact lintegral_congr fun x => by ring
  refine (lintegral_congr hc).trans ?_
  rw [lintegral_lintegral_swap (f := fun y x => H (t-s) (y-z) * H (s-r) (x-y) * (H r x * g x))]
  · apply lintegral_congr
    intro x
    have hm' : Measurable (fun y => H (t-s) (y-z) * H (s-r) (x-y)) :=
      ((hm _ (sub_pos.mpr hst)).comp (measurable_id.sub_const z)).mul
        ((hm _ (sub_pos.mpr hrs)).comp (measurable_const.sub measurable_id))
    rw [lintegral_mul_const _ hm']
    change (∫⁻ y in cellPi l n, torusHeatProduct l (t-s) (y-z) *
      torusHeatProduct l (s-r) (x-y)) * _ = _
    rw [heatProduct_cell_comp hl (sub_pos.mpr hst) (sub_pos.mpr hrs),
      show t-s+(s-r)=t-r by ring, mul_assoc]
  · exact ((((hm _ (sub_pos.mpr hst)).comp (measurable_fst.sub_const z)).mul
      ((hm _ (sub_pos.mpr hrs)).comp (measurable_snd.sub measurable_fst))).mul
      (hrg.comp measurable_snd)).aemeasurable

private theorem freeTransfer_comp (hl : 0 < l) {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hst : s ≤ t) (f : Positions n → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ x, |f x| ≤ 1) (z : Positions n) :
    freeTransfer l s t (freeTransfer l r s f) z = freeTransfer l r t f z := by
  rcases hrs.eq_or_lt with rfl | hrs
  · simp only [freeTransfer, lt_irrefl, ite_false]
  rcases hst.eq_or_lt with rfl | hst
  · simp only [freeTransfer, lt_irrefl, ite_false]
  have hs := hr.trans hrs
  let _ : IsMarkovKernel (positionRow l n r s) := positionRow_markov hl hr hrs
  let _ : IsMarkovKernel (positionRow l n s t) := positionRow_markov hl hs hst
  have hm : (positionRow l n r s ∘ₖ positionRow l n s t) z = positionRow l n r t z := by
    ext U hU
    simp only [← lintegral_indicator_one hU]
    rw [Kernel.lintegral_comp _ _ _ (show Measurable (U.indicator (1 : Positions n → ℝ≥0∞)) from
      measurable_const.indicator hU)]
    exact positionRow_comp_lintegral hl hr hrs hst z (measurable_const.indicator hU)
  rw [← positionRow_integral hs _ (freeTransfer_bound_meas_periodic hl hr f hf hp hb).2.1,
    ← positionRow_integral hr f hf, ← hm]
  simp_rw [← positionRow_integral hr f hf]
  exact (Kernel.integral_comp (Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)))).symm

private def freeCellLaw (l : ℝ≥0∞) (n : ℕ) (s : ℝ) : Measure (Positions n) :=
  (volume.restrict (cellPi l n)).withDensity (torusHeatProduct l s)

private def freePlaneLaw (n : ℕ) (s : ℝ) : Measure (Positions n) :=
  Measure.pi (fun _ : Fin n => volume.withDensity fun x : Plane => ENNReal.ofReal (heatKernel s x))

private theorem freePlaneLaw_density (n : ℕ) (s : ℝ) :
    freePlaneLaw n s = volume.withDensity (planarHeatProduct s) := by
  unfold freePlaneLaw planarHeatProduct
  rw [LocalTest.pi_withDensity _ _ (fun _ => by unfold heatKernel; fun_prop), volume_pi]

private theorem freeCellLaw_markov (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (freeCellLaw l n s) := by
  refine ⟨?_⟩
  rw [freeCellLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa only [sub_zero] using heatProduct_cell_mass (n := n) hl hs 0

private theorem lintegral_freeLaw_periodic (hl : 0 < l) {s : ℝ} (hs : 0 < s)
    {g : Positions n → ℝ≥0∞} (hg : Measurable g) (hp : IsPeriodicTest l g) :
    (∫⁻ x, g x ∂freePlaneLaw n s) = ∫⁻ x, g x ∂freeCellLaw l n s := by
  rw [freePlaneLaw_density, freeCellLaw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_planarHeatProduct s) hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_torusHeatProduct hl hs) hg]
  simp only [Pi.mul_apply]
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · simp only [planarHeatProduct, torusHeatProduct, periodize_top, cellPi_top, Measure.restrict_univ]
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  rw [lintegral_fold hl (f := fun x => planarHeatProduct s x * g x) ((measurable_planarHeatProduct s).mul hg)]
  refine lintegral_congr fun x => ?_
  simp_rw [fun β : Shifts l n => hp (vector β) (fun i => (β i).2) x,
    ENNReal.tsum_mul_right, pos_shift_sum hL hs]

private theorem freeCellLaw_project (hl : 1 ≤ l) {s : ℝ} (hs : 0 < s) :
    (freePlaneLaw n s).map (projectPositions l) = (freeCellLaw l n s).map (projectPositions l) := by
  have hπ := torusPositionProjection_measurable l n
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · rw [freePlaneLaw_density, freeCellLaw, cellPi_top, Measure.restrict_univ]
    congr 2
    funext x
    simp only [planarHeatProduct, torusHeatProduct, periodize_top]
  ext U hU
  let g : Positions n → ℝ≥0∞ := (projectPositions l ⁻¹' U).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator (hπ hU)
  have hp : IsPeriodicTest l g := by
    intro β hβ X
    have h := (projectedPositionVariation.1 l hl hlt n).2.2.1 β hβ X
    have he : X + β ∈ projectPositions l ⁻¹' U ↔ X ∈ projectPositions l ⁻¹' U := by
      simp only [mem_preimage, h]
    by_cases hx : X ∈ projectPositions l ⁻¹' U
    · dsimp only [g]
      rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
    · dsimp only [g]
      rw [indicator_of_notMem (fun h => hx (he.mp h)), indicator_of_notMem hx]
  rw [Measure.map_apply hπ hU, Measure.map_apply hπ hU,
    ← lintegral_indicator_one (hπ hU), ← lintegral_indicator_one (hπ hU)]
  exact lintegral_freeLaw_periodic (zero_lt_one.trans_le hl) hs hg hp

private theorem freeCellLaw_comp (hl : 0 < l) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    {g : Positions n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, ∫⁻ x, g x ∂positionRow l n r t y ∂freeCellLaw l n t) =
      ∫⁻ x, g x ∂freeCellLaw l n r := by
  let H := torusHeatProduct l (n := n)
  have ht := hr.trans hrt
  have hσ := sub_pos.mpr hrt
  have hm (u : ℝ) (hu : 0 < u) : Measurable (H u) := measurable_torusHeatProduct hl hu
  have hrg : Measurable (fun x => H r x * g x) := (hm r hr).mul hg
  have hinner : Measurable (fun y => ∫⁻ x, g x ∂positionRow l n r t y) :=
    hg.lintegral_kernel
  unfold freeCellLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm t ht) hinner,
    lintegral_withDensity_eq_lintegral_mul _ (hm r hr) hg]
  simp only [Pi.mul_apply]
  simp_rw [positionRow_lintegral hl hr hrt _ hg]
  have hc (y : Positions n) :
      H t y * ((∫⁻ x in cellPi l n, H (t-r) (x-y) * H r x * g x) / H t y) =
      ∫⁻ x in cellPi l n, H (t-r) (x-y) * (H r x * g x) := by
    rw [mul_comm (H t y), div_eq_mul_inv, mul_assoc, mul_comm ((H t y)⁻¹),
      ← div_eq_mul_inv, ENNReal.div_self (heatProduct_pos hl ht y) (heatProduct_finite _ _), mul_one]
    exact lintegral_congr fun x => mul_assoc _ _ _
  refine (lintegral_congr hc).trans ?_
  rw [lintegral_lintegral_swap (f := fun y x => H (t-r) (x-y) * (H r x * g x))]
  · apply lintegral_congr
    intro x
    have hm' : Measurable (fun y => H (t-r) (x-y)) :=
      (hm _ hσ).comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_const _ hm']
    have he (y : Positions n) : H (t-r) (x-y) = H (t-r) (y-x) := by
      exact (congrArg (H (t-r)) (show x-y = -(y-x) by abel)).trans (heatProduct_even l _ _)
    simp_rw [he]
    have hmass : (∫⁻ y in cellPi l n, H (t-r) (y-x)) = 1 := heatProduct_cell_mass hl hσ x
    rw [hmass, one_mul]
  · exact (((hm _ hσ).comp (measurable_snd.sub measurable_fst)).mul
      (hrg.comp measurable_snd)).aemeasurable

private theorem freeTransfer_freeLaw (hl : 1 ≤ l) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (f : Positions n → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ z, freeTransfer l r t f z ∂(freePlaneLaw n t).map (projectPositions l)) =
      ∫ x, f x ∂(freePlaneLaw n r).map (projectPositions l) := by
  rcases hrt.eq_or_lt with rfl | hrt
  · simp only [freeTransfer, lt_irrefl, ite_false]
  have hl₀ := zero_lt_one.trans_le hl
  have hπ := torusPositionProjection_measurable l n
  let _ : IsMarkovKernel (positionRow l n r t) := positionRow_markov hl₀ hr hrt
  let _ : IsProbabilityMeasure (freeCellLaw l n t) := freeCellLaw_markov hl₀ (hr.trans hrt)
  have hrow := freeTransfer_bound_meas_periodic hl₀ (t := t) hr f hf hp hb
  rw [freeCellLaw_project hl (hr.trans hrt), freeCellLaw_project hl hr,
    integral_map hπ.aemeasurable hrow.2.1.aestronglyMeasurable,
    integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  change (∫ z, (freeTransfer l r t f ∘ projectPositions l) z ∂freeCellLaw l n t) =
    ∫ x, (f ∘ projectPositions l) x ∂freeCellLaw l n r
  rw [periodic_comp_torusPositionProjection hrow.2.2, periodic_comp_torusPositionProjection hp]
  simp_rw [← positionRow_integral hr f hf]
  have hi : Integrable (fun p : Positions n × Positions n => f p.2)
      (freeCellLaw l n t ⊗ₘ positionRow l n r t) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb p.2))
  rw [← Measure.integral_compProd hi]
  have hm : (freeCellLaw l n t ⊗ₘ positionRow l n r t).map Prod.snd = freeCellLaw l n r := by
    ext U hU
    simp only [← lintegral_indicator_one hU]
    rw [lintegral_map (f := U.indicator (1 : Positions n → ℝ≥0∞))
      (measurable_const.indicator hU) measurable_snd]
    have hg : Measurable (fun p : Positions n × Positions n => (U.indicator (1 : Positions n → ℝ≥0∞)) p.2) :=
      (measurable_const.indicator hU).comp measurable_snd
    rw [Measure.lintegral_compProd hg]
    exact freeCellLaw_comp hl₀ hr hrt (measurable_const.indicator hU)
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, hm]

private theorem freeTransfer_bridge {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (f : Positions n → ℝ) (hf : Measurable f) (z : Positions n) :
    freeTransfer ⊤ r t f z = ∫ B, f (fun i => B i r) ∂Measure.pi (fun i => bridge 0 t 0 (z i)) := by
  let B := Measure.pi (fun i : Fin n => bridge 0 t 0 (z i))
  have hi (i : Fin n) : IsProbabilityMeasure (bridge 0 t 0 (z i)) := inferInstance
  let _ (i : Fin n) : IsProbabilityMeasure (bridge 0 t 0 (z i)) := hi i
  have hEval : Measurable (fun X : Fin n → Path => fun i => X i r) :=
    measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i)
  rcases hrt.eq_or_lt with rfl | hrt
  · rw [freeTransfer, ite_eq_right (lt_irrefl r)]
    have he : ∀ᵐ X ∂B, ∀ i, X i r = z i :=
      ae_all_iff.mpr fun i =>
        (measurePreserving_eval (μ := fun i => bridge 0 r 0 (z i)) i).quasiMeasurePreserving.ae
          (KPZ.bridge_ae_right_at_zero hr 0 (z i))
    have he' : (fun X : Fin n → Path => f (fun i => X i r)) =ᵐ[B] fun _ => f z :=
      he.mono fun X hX => congrArg f (funext hX)
    rw [integral_congr_ae he', integral_const, probReal_univ, one_smul]
  · have hm : B.map (fun X : Fin n → Path => fun i => X i r) = positionRow ⊤ n r t z := by
      ext U hU
      let g := U.indicator (1 : Positions n → ℝ≥0∞)
      have hg : Measurable g := measurable_const.indicator hU
      change B.map _ U = _
      rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU, lintegral_map hg hEval]
      change (∫⁻ X, g (fun i => X i r) ∂Measure.pi
        (fun i => bridge 0 t ((0 : Positions n) i) (z i))) =
        ∫⁻ x, g x ∂positionRow ⊤ n r t z
      rw [FormBound.lintegral_bridge_eval hr hrt 0 z hg, positionRow_lintegral (by simp) hr hrt z hg,
        cellPi_top, Measure.restrict_univ, div_eq_mul_inv, mul_comm _ (torusHeatProduct ⊤ t z)⁻¹]
      have hD (x : Positions n) :
          FeynmanKac.joinDensityPi 0 r t 0 z x =
            torusHeatProduct ⊤ (t-r) (x-z) * torusHeatProduct ⊤ r x / torusHeatProduct ⊤ t z := by
        simp only [FeynmanKac.joinDensityPi, FeynmanKac.joinDensity, torusHeatProduct,
          periodize_top, sub_zero, Pi.zero_apply, Pi.sub_apply, ← Finset.prod_mul_distrib]
        rw [← ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have htz : 0 < heatKernel t (z i) := by
          have ht := hr.trans hrt
          unfold heatKernel
          positivity
        rw [ENNReal.ofReal_div_of_pos htz,
          ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hr.le _),
          show z i - x i = -(x i - z i) by abel]
        have hsym : heatKernel (t - r) (-(x i - z i)) = heatKernel (t - r) (x i - z i) := by
          unfold heatKernel
          rw [norm_neg]
        rw [hsym, mul_comm (ENNReal.ofReal (heatKernel r (x i)))]
      let G (x : Positions n) :=
        torusHeatProduct ⊤ (t - r) (x - z) * torusHeatProduct ⊤ r x * g x
      have htop : 0 < (⊤ : ℝ≥0∞) := by simp
      have hG : Measurable G :=
        (((measurable_torusHeatProduct (n := n) htop (sub_pos.mpr hrt)).comp
          (measurable_id.sub_const z)).mul (measurable_torusHeatProduct htop hr)).mul hg
      change _ = (torusHeatProduct ⊤ t z)⁻¹ * ∫⁻ x, G x
      rw [← lintegral_const_mul _ hG]
      apply lintegral_congr
      intro x
      rw [hD, div_eq_mul_inv]
      dsimp only [G]
      ac_rfl
    rw [← positionRow_integral hr f hf, ← hm,
      integral_map hEval.aemeasurable hf.aestronglyMeasurable]

private def liftWeight (l : ℝ≥0∞) (t : ℝ) (z : Positions n) (β : Shifts l n) : ℝ≥0∞ :=
  planarHeatProduct t (z + vector β) / torusHeatProduct l t z

private theorem liftWeight_sum {t : ℝ} (ht : 0 < t) (hL : 0 < l.toReal) (z : Positions n) :
    (∑' β : Shifts l n, liftWeight l t z β) = 1 := by
  simp only [liftWeight, div_eq_mul_inv, ENNReal.tsum_mul_right, pos_shift_sum hL ht]
  rw [← div_eq_mul_inv, ENNReal.div_self (heatProduct_pos (ENNReal.toReal_pos_iff.mp hL).1
    ht z) (heatProduct_finite _ _)]

private theorem liftWeight_toReal (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (z : Positions n) (β : Shifts l n) :
    (liftWeight l t z β).toReal =
      ∏ i, heatKernel t (z i + β i) / periodize l (heatKernel t) (z i) := by
  rw [liftWeight, ENNReal.toReal_div]
  simp only [planarHeatProduct, torusHeatProduct, ENNReal.toReal_prod, Pi.add_apply, vector,
    ENNReal.toReal_ofReal (resolvent_heatKernel_nonneg ht.le _),
    ENNReal.toReal_ofReal (freeHeat_periodized_pos (ENNReal.toReal_pos hl.ne' hlt.ne).ne' ht _).le]
  rw [Finset.prod_div_distrib]

private theorem positionRow_lift_lintegral (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Positions n)
    {g : Positions n → ℝ≥0∞} (hg : Measurable g) (hp : IsPeriodicTest l g) :
    (∑' β : Shifts l n, liftWeight l t z β *
      ∫⁻ x, g x ∂positionRow ⊤ n r t (z + vector β)) =
      ∫⁻ x, g x ∂positionRow l n r t z := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let H := torusHeatProduct l (n := n)
  let p := planarHeatProduct (n := n)
  have ht := hr.trans hrt
  have ha := sub_pos.mpr hrt
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have htop : 0 < (⊤ : ℝ≥0∞) := by simp
  have hm (s : ℝ) (hs : 0 < s) : Measurable (H s) := measurable_torusHeatProduct hl hs
  have hpr : Measurable (fun x => p r x * g x) := (measurable_planarHeatProduct r).mul hg
  rw [positionRow_lintegral hl hr hrt z hg]
  simp_rw [positionRow_lintegral htop hr hrt _ hg, cellPi_top, Measure.restrict_univ]
  have hP (s : ℝ) (x : Positions n) : torusHeatProduct ⊤ s x = p s x := by
    simp only [torusHeatProduct, p, planarHeatProduct, periodize_top]
  simp_rw [hP]
  have hterm (β : Shifts l n) :
      liftWeight l t z β * ((∫⁻ x, p (t-r) (x - (z + vector β)) * p r x * g x) /
        p t (z + vector β)) =
        (∫⁻ x, p (t-r) (x - z - vector β) * p r x * g x) / H t z := by
    have hc : p t (z + vector β) / p t (z + vector β) = 1 := by
      rw [← hP]
      exact ENNReal.div_self (heatProduct_pos htop ht _) (heatProduct_finite _ _)
    have he (x : Positions n) : x - (z + vector β) = x - z - vector β := by abel
    simp_rw [he]
    change (p t (z + vector β) / H t z) * (_ / p t (z + vector β)) = _
    let J := ∫⁻ x, p (t-r) (x-z-vector β) * p r x * g x
    change (p t (z + vector β) / H t z) * (J / p t (z + vector β)) = J / H t z
    rw [show (p t (z + vector β) / H t z) * (J / p t (z + vector β)) =
      J / H t z * (p t (z + vector β) / p t (z + vector β)) by
        simp only [div_eq_mul_inv]; ring, hc, mul_one]
  simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right]
  congr 1
  have he (β : Shifts l n) : Measurable (fun x => p (t-r) (x-z-vector β) * p r x * g x) :=
    (((measurable_planarHeatProduct _).comp
      ((measurable_id.sub_const z).sub_const (vector β))).mul (measurable_planarHeatProduct _)).mul hg
  rw [← lintegral_tsum (fun β => (he β).aemeasurable)]
  have hefold : (∫⁻ x, ∑' β : Shifts l n, p (t-r) (x-z-vector β) * p r x * g x) =
      ∫⁻ x, H (t-r) (x-z) * (p r x * g x) := by
    apply lintegral_congr
    intro x
    simp only [mul_assoc, ENNReal.tsum_mul_right]
    rw [neg_shift_sum hL ha]
  rw [hefold, lintegral_fold hl (f := fun x => H (t-r) (x-z) * (p r x * g x))
    (((hm _ ha).comp (measurable_id.sub_const z)).mul hpr)]
  apply lintegral_congr
  intro x
  have he' (β : Shifts l n) : H (t-r) (x + vector β - z) = H (t-r) (x-z) := by
    rw [show x + vector β - z = x-z+vector β by abel]
    exact torusHeatProduct_periodic _ _ (fun i => (β i).2) _
  have hps : (∑' β : Shifts l n, p r (x + vector β)) = H r x := pos_shift_sum hL hr x
  simp_rw [he', fun β : Shifts l n => hp (vector β) (fun i => (β i).2) x,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hps]
  ring

private theorem freeTransfer_lifts (hl : 1 ≤ l) (hlt : l < ⊤) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (f : Positions n → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f) (hb : ∀ x, |f x| ≤ 1)
    (z : Positions n) :
    Summable (fun β : Shifts l n => (liftWeight l t z β).toReal * freeTransfer ⊤ r t f (z + vector β)) ∧
    freeTransfer l r t f z =
      ∑' β : Shifts l n, (liftWeight l t z β).toReal * freeTransfer ⊤ r t f (z + vector β) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hl₀ := zero_lt_one.trans_le hl
  have hL := ENNReal.toReal_pos hl₀.ne' hlt.ne
  have htop : 0 < (⊤ : ℝ≥0∞) := by simp
  have ht := hr.trans_le hrt
  have hw := liftWeight_sum ht hL z
  have hwf (β : Shifts l n) : liftWeight l t z β ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      ((ENNReal.le_tsum β : liftWeight l t z β ≤ _).trans_eq hw)
  rcases hrt.eq_or_lt with rfl | hrt
  · have he (β : Shifts l n) : freeTransfer ⊤ r r f (z + vector β) = f z := by
      rw [freeTransfer, ite_eq_right (lt_irrefl r)]
      exact hp (vector β) (fun i => (β i).2) z
    simp_rw [he]
    refine ⟨(ENNReal.summable_toReal (hw.trans_ne (by simp))).mul_right _, ?_⟩
    rw [freeTransfer, ite_eq_right (lt_irrefl r), tsum_mul_right,
      ← ENNReal.tsum_toReal_eq hwf, hw, ENNReal.toReal_one, one_mul]
  · have hπ := torusPositionProjection_measurable l n
    let _ : IsMarkovKernel (positionRow ⊤ n r t) := positionRow_markov htop hr hrt
    let _ : IsMarkovKernel (positionRow l n r t) := positionRow_markov hl₀ hr hrt
    let ν (β : Shifts l n) := liftWeight l t z β • positionRow ⊤ n r t (z + vector β)
    let M := Measure.sum ν
    let _ : IsProbabilityMeasure M := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simpa only [ν, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using hw⟩
    have hm : M.map (projectPositions l) = (positionRow l n r t z).map (projectPositions l) := by
      ext U hU
      rw [Measure.map_apply hπ hU, Measure.map_apply hπ hU]
      let g := (projectPositions l ⁻¹' U).indicator (1 : Positions n → ℝ≥0∞)
      have hg : Measurable g := measurable_const.indicator (hπ hU)
      have hp' : IsPeriodicTest l g := by
        intro β hβ X
        have h := (projectedPositionVariation.1 l hl hlt n).2.2.1 β hβ X
        have he : X + β ∈ projectPositions l ⁻¹' U ↔ X ∈ projectPositions l ⁻¹' U := by
          simp only [mem_preimage, h]
        by_cases hx : X ∈ projectPositions l ⁻¹' U
        · dsimp only [g]
          rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
          rfl
        · dsimp only [g]
          rw [indicator_of_notMem (fun h => hx (he.mp h)), indicator_of_notMem hx]
      simp only [← lintegral_indicator_one (hπ hU)]
      change (∫⁻ x, g x ∂M) = _
      rw [lintegral_sum_measure]
      simp only [ν, lintegral_smul_measure, smul_eq_mul]
      exact positionRow_lift_lintegral hl₀ hlt hr hrt z hg hp'
    have hI : Integrable f M :=
      Integrable.of_bound hf.aestronglyMeasurable 1
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
    have hE : (∫ x, f x ∂M) = ∫ x, f x ∂positionRow l n r t z := by
      have hh := congrArg (fun μ : Measure (Positions n) => ∫ x, f x ∂μ) hm
      rw [integral_map hπ.aemeasurable hf.aestronglyMeasurable,
        integral_map hπ.aemeasurable hf.aestronglyMeasurable] at hh
      change (∫ x, (f ∘ projectPositions l) x ∂M) =
        ∫ x, (f ∘ projectPositions l) x ∂positionRow l n r t z at hh
      simpa only [periodic_comp_torusPositionProjection hp] using hh
    have hS := hasSum_integral_measure (μ := ν) hI
    simp_rw [ν, integral_smul_measure, smul_eq_mul, positionRow_integral hr f hf] at hS
    exact ⟨hS.summable, (positionRow_integral hr f hf z).symm.trans (hE.symm.trans hS.tsum_eq.symm)⟩

public theorem freePositionTransfer : FreePositionTransfer.Stmt := by
  intro l hl n r s t hr hrs hst f hf hp hb
  have hrt := hrs.trans hst
  obtain ⟨hbound, hmeas, hperiod⟩ :=
    freeTransfer_bound_meas_periodic (zero_lt_one.trans_le hl) hr f hf hp hb
  refine ⟨hbound, hmeas, hperiod, freeTransfer_comp (zero_lt_one.trans_le hl) hr hrs hst f hf hp hb,
    freeTransfer_freeLaw hl hr hrt f hf hp hb, ?_, ?_⟩
  · rintro rfl
    exact freeTransfer_bridge hr hrt f hf
  · intro hlt z
    have he (β : Shifts l n) : z + vector β = fun i => z i + (β i : Plane) := rfl
    simpa only [liftWeight_toReal (zero_lt_one.trans_le hl) hlt (hr.trans_le hrt), he]
      using freeTransfer_lifts hl hlt hr hrt f hf hp hb z

end KPZ.Foundations
