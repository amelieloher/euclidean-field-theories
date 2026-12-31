module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Drift.FiniteJoint.Chart
import SigmaModel.Proofs.Bg.Sphere.Polar.NoiseDerivative
import Mathlib.MeasureTheory.Integral.Pi
import SigmaModel.Proofs.Drift.TorusIntegrals.Energy

/-!
# Joint spin weight for DriftFiniteJointLaplace, L2195–2199 and L2472
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftFiniteJoint

noncomputable section

@[expose] def jointMean {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (q : X → Amb n) (y : Y) : Amb n :=
  ∑ x, Q y x • q x

@[expose] def jointDirection {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : X → Amb n) (y : Y) : Amb n :=
  if jointMean Q q y = 0 then q i else ‖jointMean Q q y‖⁻¹ • jointMean Q q y

theorem jointDirection_unit {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : Config X n) (y : Y) :
    ‖jointDirection Q i (fun x => (q x : Amb n)) y‖ = 1 := by
  unfold jointDirection
  split_ifs with hm
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

@[expose] def jointDiscrepancy {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : X → Amb n) (v : Y → Amb n) : ℝ :=
  (∑ y, ‖v y - jointDirection Q i q y‖ ^ 2) / 2

theorem jointDiscrepancy_nonneg {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : X → Amb n) (v : Y → Amb n) :
    0 ≤ jointDiscrepancy Q i q v := by
  unfold jointDiscrepancy
  positivity

theorem jointDirection_measurable {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (y : Y) :
    Measurable (fun q : X → Amb n => jointDirection Q i q y) := by
  unfold jointDirection
  have hm : Continuous (fun q : X → Amb n => jointMean Q q y) := by
    unfold jointMean
    fun_prop
  exact Measurable.ite (hm.measurable (measurableSet_singleton 0))
    (measurable_pi_apply i) (hm.measurable.norm.inv.smul hm.measurable)

theorem jointDiscrepancy_measurable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) :
    Measurable (fun z : (X → Amb n) × (Y → Amb n) => jointDiscrepancy Q i z.1 z.2) := by
  unfold jointDiscrepancy
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro y _
  exact (((measurable_pi_apply y).comp measurable_snd).sub
    ((jointDirection_measurable Q i y).comp measurable_fst)).norm.pow_const 2

theorem jointDirection_rotate {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : X → Amb n) (y : Y) :
    jointDirection Q i (fun x => g (q x)) y = g (jointDirection Q i q y) := by
  have hm : jointMean Q (fun x => g (q x)) y = g (jointMean Q q y) := by
    unfold jointMean
    rw [map_sum]
    simp only [map_smul]
  unfold jointDirection
  rw [hm]
  by_cases h : jointMean Q q y = 0
  · simp [h]
  · have hh : g (jointMean Q q y) ≠ 0 := fun e => h (g.injective (e.trans g.map_zero.symm))
    simp [hh, h, g.norm_map, map_smul]

theorem jointDiscrepancy_rotate {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : X → Amb n) (v : Y → Amb n) :
    jointDiscrepancy Q i (fun x => g (q x)) (fun y => g (v y)) =
      jointDiscrepancy Q i q v := by
  unfold jointDiscrepancy
  simp_rw [jointDirection_rotate, ← map_sub, g.norm_map]

theorem normalizer_eq {d : ℕ} (t : ℝ) (e : Sph (d + 1)) :
    (∫ q : Sph (d + 1), Real.exp (-t⁻¹ * ‖(q : Amb (d + 1)) - (e : Amb (d + 1))‖ ^ 2 / 2)
      ∂sphUnif (d + 1)) = driftFiniteNormalizer d t := by
  let pole : Sph (d + 1) := driftChartSpin 0
  have hpole : (pole : Amb (d + 1)) = driftChart (0 : Amb d) := chartSpin_val (by simp)
  obtain ⟨g, hg⟩ := Bg.SpherePolar.exists_spinRotation e pole
  have hp := Bg.SpherePolar.spinRotation_measurePreserving g
  have he := hp.integral_comp (Bg.SpherePolar.spinRotation g).measurableEmbedding
    (fun q : Sph (d + 1) => Real.exp (-t⁻¹ * ‖(q : Amb (d + 1)) - (pole : Amb (d + 1))‖ ^ 2 / 2))
  unfold driftFiniteNormalizer
  rw [← hpole]
  simp only [← Subtype.dist_eq, ← dist_eq_norm_sub] at he ⊢
  simpa only [← hg, Bg.SpherePolar.spinRotation_dist] using he

theorem jointDiscrepancy_mass {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : Config X (d+1)) (t : ℝ) :
    (∫ v : Config Y (d+1), Real.exp
      (-jointDiscrepancy Q i (fun x => (q x : Amb (d+1))) (fun y => (v y : Amb (d+1))) / t)
        ∂productUnif Y (d+1)) =
      driftFiniteNormalizer d t ^ Fintype.card Y := by
  let e (y : Y) : Sph (d+1) :=
    ⟨jointDirection Q i (fun x => (q x : Amb (d+1))) y,
      Metric.mem_sphere.mpr (by simpa only [dist_zero_right] using jointDirection_unit Q i q y)⟩
  have h (v : Config Y (d+1)) : -jointDiscrepancy Q i
      (fun x => (q x : Amb (d+1))) (fun y => (v y : Amb (d+1))) / t =
        ∑ y, -t⁻¹ * ‖(v y : Amb (d+1)) - (e y : Amb (d+1))‖ ^ 2 / 2 := by
    unfold jointDiscrepancy
    simp only [e, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  simp_rw [h, Real.exp_sum]
  let := isProbabilityMeasure_sphUnif (n := d+1) (by omega)
  let f (y : Y) (z : Sph (d+1)) :=
    Real.exp (-t⁻¹ * ‖(z : Amb (d+1)) - (e y : Amb (d+1))‖ ^ 2 / 2)
  change (∫ v : Y → Sph (d+1), ∏ y, f y (v y) ∂Measure.pi
    (fun _ : Y => sphUnif (d+1))) = _
  rw [integral_fintype_prod_eq_prod]
  unfold f
  simp only [normalizer_eq, Finset.prod_const, Finset.card_univ]

theorem jointWeight_integral {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (U : Config X (d+1) → ℝ → ℝ)
    (χ : Config X (d+1) → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : Measurable (driftPartitionWeight U χ t))
    (hi : Integrable (driftPartitionWeight U χ t) (productUnif X (d+1))) :
    let f := fun q : Config (X ⊕ Y) (d+1) =>
      driftPartitionWeight U χ t (fun x => q (.inl x)) *
        Real.exp (-jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1))) / t)
    Measurable f ∧ Integrable f (productUnif (X ⊕ Y) (d+1)) ∧
      (∫ q, f q ∂productUnif (X ⊕ Y) (d+1)) =
        driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y := by
  intro f
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ Y => Sph (d+1))
  let μ := productUnif X (d+1)
  let ν := productUnif Y (d+1)
  let M := productUnif (X ⊕ Y) (d+1)
  let := isProbabilityMeasure_sphUnif (n := d+1) (by omega)
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  have hE : MeasurePreserving E M (μ.prod ν) :=
    measurePreserving_sumPiEquivProdPi (fun _ : X ⊕ Y => sphUnif (d+1))
  let J (z : Config X (d+1) × Config Y (d+1)) :=
    driftPartitionWeight U χ t z.1 *
      Real.exp (-jointDiscrepancy Q i (fun x => (z.1 x : Amb (d+1)))
        (fun y => (z.2 y : Amb (d+1))) / t)
  have hJ : Measurable J := by
    have hp : Measurable (fun z : Config X (d+1) × Config Y (d+1) =>
        ((fun x => (z.1 x : Amb (d+1))), (fun y => (z.2 y : Amb (d+1))))) :=
      (Measurable.of_eval fun x => measurable_subtype_coe.comp
        ((measurable_pi_apply x).comp measurable_fst)).prodMk
      (Measurable.of_eval fun y => measurable_subtype_coe.comp
        ((measurable_pi_apply y).comp measurable_snd))
    exact (hf.comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp
        (((jointDiscrepancy_measurable Q i).comp hp).neg.div_const t))
  have hJint : Integrable J (μ.prod ν) := by
    apply (hi.abs.comp_fst ν).mono' hJ.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    unfold J
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (jointDiscrepancy_nonneg _ _ _ _)) ht.le))
  have hfe : f = J ∘ E := rfl
  rw [hfe]
  refine ⟨hJ.comp hE.measurable, (hE.integrable_comp_emb E.measurableEmbedding).mpr hJint, ?_⟩
  change (∫ q, J (E q) ∂M) = _
  rw [hE.integral_comp E.measurableEmbedding J, integral_prod J hJint]
  simp only [J, integral_const_mul]
  dsimp only [ν]
  simp_rw [jointDiscrepancy_mass Q i]
  rw [integral_mul_const]
  rfl

end

end SigmaModel.DriftFiniteJoint
