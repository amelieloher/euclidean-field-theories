module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! The blockwise isometries in TiltNoiseCoupling (P2:L5590, L5597–5598). -/

public section

open MeasureTheory
open SigmaModel.Bg

namespace SigmaModel.TiltNoiseCoupling

noncomputable section

private def poleMap {n : ℕ} (u v : Sph n) : Amb n →L[ℝ] Amb n :=
  if -1 < inner ℝ (u : Amb n) (v : Amb n) then shortestRotation u v
  else -ContinuousLinearMap.id ℝ (Amb n)

private theorem poleMap_norm {n : ℕ} (u v : Sph n) (w : Amb n) :
    ‖poleMap u v w‖ = ‖w‖ := by
  unfold poleMap
  split_ifs with h
  · exact (ShortestRotation.proof n u v h).1 w
  · simp

private theorem antipodal_of_not_lt {n : ℕ} (u v : Sph n)
    (h : ¬ -1 < inner ℝ (u : Amb n) (v : Amb n)) : (v : Amb n) = -(u : Amb n) := by
  have hn := norm_add_sq_real (u : Amb n) (v : Amb n)
  rw [Shortest.norm_spin, Shortest.norm_spin] at hn
  have hsq : ‖(u : Amb n) + (v : Amb n)‖ ^ 2 ≤ 0 := by
    linarith only [hn, le_of_not_gt h]
  have hz : ‖(u : Amb n) + (v : Amb n)‖ = 0 := by
    nlinarith only [hsq]
  exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hz)

private theorem poleMap_sends {n : ℕ} (u v : Sph n) : poleMap u v u = (v : Amb n) := by
  unfold poleMap
  split_ifs with h
  · exact (ShortestRotation.proof n u v h).2.1
  · simpa using (antipodal_of_not_lt u v h).symm

private theorem poleMap_opNorm {n : ℕ} (u v : Sph n) :
    ‖poleMap u v - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u v := by
  by_cases h : -1 < inner ℝ (u : Amb n) (v : Amb n)
  · rw [poleMap, ite_eq_left h]
    exact (ShortestRotation.proof n u v h).2.2.2.1
  · have hc : dist u v = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, antipodal_of_not_lt u v h, sub_neg_eq_add,
        ← two_smul ℝ, norm_smul, Shortest.norm_spin]
      norm_num
    apply le_antisymm
    · rw [hc]
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro w
      rw [sub_apply, ContinuousLinearMap.id_apply, two_mul]
      exact (norm_sub_le (poleMap u v w) w).trans (by rw [poleMap_norm])
    · have hw := (poleMap u v - ContinuousLinearMap.id ℝ (Amb n)).le_opNorm (u : Amb n)
      simpa only [sub_apply, ContinuousLinearMap.id_apply, poleMap_sends,
        Shortest.norm_spin, mul_one, dist_comm u v, Subtype.dist_eq, dist_eq_norm] using hw

private theorem measurable_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {a b : Ω → Amb n} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => inner ℝ (a x) (b x)) :=
  continuous_inner.measurable.comp (ha.prodMk hb)

private theorem measurable_poleMap_apply {n : ℕ} :
    Measurable (fun z : (Sph n × Sph n) × Sph n => poleMap z.1.1 z.1.2 z.2) := by
  have hu : Measurable (fun z : (Sph n × Sph n) × Sph n => (z.1.1 : Amb n)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hv : Measurable (fun z : (Sph n × Sph n) × Sph n => (z.1.2 : Amb n)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun z : (Sph n × Sph n) × Sph n => (z.2 : Amb n)) :=
    measurable_subtype_coe.comp measurable_snd
  have hs := hu.add hv
  have hdot := measurable_inner hu hv
  conv in poleMap _ _ _ =>
    rw [poleMap, apply_ite (fun R : Amb n →L[ℝ] Amb n => R _)]
  simp only [Shortest.rotation_apply, neg_apply, ContinuousLinearMap.id_apply]
  refine Measurable.ite (measurableSet_lt measurable_const hdot) ?_ hw.neg
  exact (hw.sub (((measurable_const.add hdot).inv.mul
    (measurable_inner hs hw)).smul hs)).add
      ((measurable_const.mul (measurable_inner hu hw)).smul hv)

private def poleEquiv {n : ℕ} (u v : Sph n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  let L : Amb n →ₗᵢ[ℝ] Amb n := ⟨(poleMap u v).toLinearMap, poleMap_norm u v⟩
  LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)

/-- A jointly measurable action taking one spin to another by the shortest plane rotation,
using minus the identity at antipodes. The distance to the identity is the spin chord. -/
theorem exists_pole_isometry (n : ℕ) :
    ∃ R : Sph n → Sph n → Amb n ≃ₗᵢ[ℝ] Amb n,
      Measurable (fun z : (Sph n × Sph n) × Sph n => rotSpin (R z.1.1 z.1.2) z.2) ∧
      ∀ u v : Sph n, let O := (R u v).toContinuousLinearMap
        O u = (v : Amb n) ∧
        ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u v ∧
        (-1 < inner ℝ (u : Amb n) (v : Amb n) → O = shortestRotation u v) ∧
        (¬ -1 < inner ℝ (u : Amb n) (v : Amb n) →
          O = -ContinuousLinearMap.id ℝ (Amb n)) := by
  refine ⟨poleEquiv, measurable_poleMap_apply.subtype_mk, fun u v => ?_⟩
  change poleMap u v u = (v : Amb n) ∧
    ‖poleMap u v - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u v ∧ _
  exact ⟨poleMap_sends u v, poleMap_opNorm u v,
    fun h => ite_eq_left h, fun h => ite_eq_right h⟩

end

end SigmaModel.TiltNoiseCoupling

