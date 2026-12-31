module

public import KPZ.Defs.TrialOperators
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import KPZ.Proofs.Sec05.Trial.Transfer

/-! Gaussian changes of units for the backward transfer and the sampled positions. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.OneStep

private theorem heat_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : Plane) :
    heatKernel t (a • x) = (a ^ 2)⁻¹ * heatKernel (t / a ^ 2) x := by
  have ha₂ : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  unfold heatKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have he : -(a * ‖x‖) ^ 2 / (2 * t) = -‖x‖ ^ 2 / (2 * (t / a ^ 2)) := by
    field_simp
  rw [he]
  field_simp [Real.pi_ne_zero, ht.ne']

private noncomputable def scaleLattice (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    lattice (l / ENNReal.ofReal a) ≃ lattice l where
  toFun β := ⟨a • (β : Plane), by
    obtain ⟨m, hm⟩ := β.property
    refine ⟨m, ?_⟩
    rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp⟩
  invFun β := ⟨a⁻¹ • (β : Plane), by
    obtain ⟨m, hm⟩ := β.property
    refine ⟨m, ?_⟩
    rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp⟩
  left_inv β := Subtype.ext (by
    change a⁻¹ • a • (β : Plane) = β
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul])
  right_inv β := Subtype.ext (by
    change a • a⁻¹ • (β : Plane) = β
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul])

public theorem torusNorm_rescale (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) (x : Plane) :
    torusNorm l (a • x) = a * torusNorm (l / ENNReal.ofReal a) x := by
  let L := l / ENNReal.ofReal a
  let e := scaleLattice l ha
  have he (β : lattice L) : (e β : Plane) = a • (β : Plane) := rfl
  have hnon (L : ℝ≥0∞) : (lattice L).Nonempty :=
    ⟨0, ⟨0, by ext i; simp⟩⟩
  have hdist (y : Plane) : dist (a • x) (a • y) = a * dist x y := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, dist_eq_norm]
  unfold torusNorm
  apply le_antisymm
  · rw [mul_comm a, ← div_le_iff₀ ha, Metric.le_infDist (hnon L)]
    intro y hy
    exact (div_le_iff₀ ha).2 (by
      rw [mul_comm, ← hdist]
      exact Metric.infDist_le_dist_of_mem (e ⟨y,hy⟩).property)
  · rw [Metric.le_infDist (hnon l)]
    intro y hy
    obtain ⟨β,hβ⟩ := e.surjective ⟨y,hy⟩
    rw [← show (e β : Plane) = y from congrArg Subtype.val hβ, he, hdist]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem β.property) ha.le

private theorem periodized_heat_rescale (l : ℝ≥0∞) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x : Plane) :
    periodize l (heatKernel t) (a • x) =
      (a^2)⁻¹ * periodize (l / ENNReal.ofReal a) (heatKernel (t / a^2)) x := by
  unfold periodize
  rw [← (scaleLattice l ha).tsum_eq, ← tsum_mul_left]
  congr 1
  funext β
  change heatKernel t (a • x - a • (β : Plane)) = _
  rw [← smul_sub, heat_rescale ha ht]

private theorem density_rescale (l : ℝ≥0∞) {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrt : r < t) (z x : Plane) :
    transferDensity l r t (a • z) (a • x) =
      (a^2)⁻¹ * transferDensity (l / ENNReal.ofReal a) (r/a^2) (t/a^2) z x := by
  unfold transferDensity
  rw [← smul_sub, periodized_heat_rescale l ha (sub_pos.mpr hrt),
    periodized_heat_rescale l ha hr, periodized_heat_rescale l ha (hr.trans hrt),
    ← sub_div]
  let c := (a^2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ha.ne')
  rw [show ∀ x y z : ℝ, (c*x)*(c*y)/(c*z) = c*(x*y/z) by
    intro x y z
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    calc
      _ = (c*c⁻¹)*(c*(x*y*z⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]]

private theorem cell_rescale {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ} (ha : 0 < a)
    (x : Plane) : a • x ∈ cell l ↔ x ∈ cell (l / ENNReal.ofReal a) := by
  have hlt' : l / ENNReal.ofReal a < ⊤ :=
    ENNReal.div_lt_top hlt.ne (by simp [ha])
  unfold cell
  apply forall_congr'
  intro i
  nth_rw 1 [← ENNReal.ofReal_toReal hlt.ne]
  rw [← ENNReal.ofReal_toReal hlt'.ne, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), lt_div_iff₀ ha]
  rw [show 2 * (a * |x i|) = 2 * |x i| * a by ring]

private theorem map_volume_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {a : ℝ} (ha : 0 < a) :
    μ.map (fun x => a⁻¹ • x) = ENNReal.ofReal (a ^ Module.finrank ℝ E) • μ := by
  rw [Measure.map_addHaar_smul μ (inv_ne_zero ha.ne'), inv_pow, inv_inv,
    abs_of_pos (pow_pos ha _)]

public theorem freeTransfer_rescale {l : ℝ≥0∞} (hlt : l < ⊤) {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (Z : Fin n → Plane) :
    freeTransfer l r t f Z =
      freeTransfer (l / ENNReal.ofReal a) (r/a^2) (t/a^2)
        (fun X => f (a • X)) (a⁻¹ • Z) := by
  let V := Fin n → Plane
  let l' := l / ENNReal.ofReal a
  let e : V ≃ᵐ V := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  have he (X : V) : e X = a⁻¹ • X := rfl
  have hea (X : V) : a • e X = X := by
    rw [he, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hpre : e ⁻¹' cellPi l' n = cellPi l n := by
    ext X
    change (∀ i ∈ Set.univ, e X i ∈ cell l') ↔ ∀ i ∈ Set.univ, X i ∈ cell l
    apply forall_congr'
    intro i
    rw [← cell_rescale hlt ha (e X i), show a • e X i = X i from congrFun (hea X) i]
  have hm : (volume.restrict (cellPi l n)).map e =
      ENNReal.ofReal (a ^ (2*n)) • (volume.restrict (cellPi l' n)) := by
    rw [← hpre, ← Measure.restrict_map e.measurable (Trial.measurableSet_cellPi l' n)]
    change ((volume : Measure V).map (fun X => a⁻¹ • X)).restrict _ = _
    rw [map_volume_inv_smul volume ha, Measure.restrict_smul]
    simp only [V, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm n]
  have ha₂ : 0 < a ^ 2 := pow_pos ha _
  unfold freeTransfer
  by_cases hrt : r < t
  · rw [ite_eq_left hrt, ite_eq_left ((div_lt_div_iff_of_pos_right ha₂).2 hrt)]
    let g : V → ℝ := fun X =>
      (∏ i, transferDensity l' (r/a^2) (t/a^2) (a⁻¹ • Z i) (X i)) * f (a • X)
    change _ = ∫ X, g X ∂volume.restrict (cellPi l' n)
    have hcomp (X : V) :
        g (e X) = a^(2*n) * ((∏ i, transferDensity l r t (Z i) (X i)) * f X) := by
      have hrow (i : Fin n) :
          transferDensity l' (r/a^2) (t/a^2) (a⁻¹ • Z i) (e X i) =
            a^2 * transferDensity l r t (Z i) (X i) := by
        have hh := density_rescale l ha hr hrt (a⁻¹ • Z i) (e X i)
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
          show a • e X i = X i from congrFun (hea X) i] at hh
        rw [hh, ← mul_assoc, mul_inv_cancel₀ ha₂.ne', one_mul]
      simp only [g, hea, hrow, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_assoc]
    have heq := integral_map_equiv (μ := volume.restrict (cellPi l n)) e g
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at heq
    simpa only [smul_eq_mul, hcomp, integral_const_mul,
      mul_right_inj' (pow_ne_zero _ ha.ne'), eq_comm] using heq
  · rw [ite_eq_right hrt, ite_eq_right (not_lt.mpr
      (div_le_div_of_nonneg_right (le_of_not_gt hrt) ha₂.le))]
    change f Z = f (a • (a⁻¹ • Z))
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

public theorem periodic_test_rescale {l : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest l f) :
    IsPeriodicTest (l / ENNReal.ofReal a) (fun X => f (a • X)) := by
  intro β hβ X
  change f (a • (X + β)) = f (a • X)
  rw [smul_add]
  exact hf (a • β) (fun i => (scaleLattice l ha ⟨β i, hβ i⟩).property) (a • X)

public theorem periodic_test_unscale {l : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsPeriodicTest (l / ENNReal.ofReal a) f) :
    IsPeriodicTest l (fun X => f (a⁻¹ • X)) := by
  intro β hβ X
  change f (a⁻¹ • (X + β)) = f (a⁻¹ • X)
  rw [smul_add]
  exact hf (a⁻¹ • β) (fun i => ((scaleLattice l ha).symm ⟨β i,hβ i⟩).property) (a⁻¹ • X)

private theorem smoothedHeight_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : Plane → ℝ) :
    smoothedHeight t h 0 = smoothedHeight (t/a^2) (fun x => h (a • x)) 0 := by
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  have hea (x : Plane) : a • e x = x := by
    change a • a⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let g (x : Plane) := heatKernel (t/a^2) (0-x) * Real.exp (h (a • x))
  have hg (x : Plane) : g (e x) = a^2 * (heatKernel t (0-x) * Real.exp (h x)) := by
    have hh := heat_rescale ha ht (0-e x)
    rw [smul_sub, smul_zero, hea] at hh
    dsimp only [g]
    rw [hea, hh, ← mul_assoc (a^2), ← mul_assoc (a^2) ((a^2)⁻¹), mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have hi := integral_map_equiv (μ := volume) e g
  change (∫ x, g x ∂(volume : Measure Plane).map (fun x : Plane => a⁻¹ • x)) =
    ∫ x, g (e x) at hi
  rw [map_volume_inv_smul volume ha, finrank_euclideanSpace_fin, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg a)] at hi
  simp only [hg, integral_const_mul, smul_eq_mul, mul_right_inj' (pow_ne_zero _ ha.ne')] at hi
  exact congrArg Real.log hi.symm

public theorem maximiser_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : Height) :
    (maximiser t h 0).map (fun x : Plane => a⁻¹ • x) =
      maximiser (t/a^2) (fun x => h (a • x)) 0 := by
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  have hea (x : Plane) : a • e x = x := by
    change a • a⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let p (x : Plane) := ENNReal.ofReal (heatKernel t (0-x) * Real.exp
    (h x - smoothedHeight t h 0))
  let q (x : Plane) := ENNReal.ofReal (heatKernel (t/a^2) (0-x) * Real.exp
    (h (a • x) - smoothedHeight (t/a^2) (fun z => h (a • z)) 0))
  have hq : Measurable q := by
    dsimp only [q, heatKernel]
    fun_prop
  have hpq (x : Plane) : p x = (ENNReal.ofReal (a^2))⁻¹ * q (e x) := by
    have hh := heat_rescale ha ht (0-e x)
    rw [smul_sub, smul_zero, hea] at hh
    dsimp only [p, q]
    rw [hea, ← smoothedHeight_rescale ha ht, hh, mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ha)]
  ext S hS
  change ((volume.withDensity p).map e) S = (volume.withDensity q) S
  rw [Measure.map_apply e.measurable hS, withDensity_apply p (e.measurable hS),
    withDensity_apply q hS]
  simp_rw [hpq]
  rw [lintegral_const_mul _ (show Measurable (fun x => q (e x)) from hq.comp e.measurable),
    ← lintegral_map hq e.measurable, ← Measure.restrict_map e.measurable hS]
  change (ENNReal.ofReal (a^2))⁻¹ *
    (∫⁻ x in S, q x ∂(volume : Measure Plane).map (fun x : Plane => a⁻¹ • x)) = _
  rw [map_volume_inv_smul volume ha, finrank_euclideanSpace_fin, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
  · exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
  · exact ENNReal.ofReal_ne_top

end KPZ.OneStep
