module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Common.TorusNorm
import KPZ.Proofs.Common.GaussianKernels

/-!
# Free height fields on the exterior slabs

The time margin in the active set allows a regional version in the strict
complement of the middle slab, as required in Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Room

/-- Translation of the terminal point changes the free term by at most
the shear cost in Step 2 of the proof of Lemma 9.15. -/
public theorem free_shear_cost {t : ℝ} (ht : 0 < t) (z e : Plane) :
    |Real.log (heatKernel t (z + e)) - Real.log (heatKernel t z)| ≤
      ‖e‖ * ‖z‖ / t + ‖e‖ ^ 2 / (2 * t) := by
  rw [KPZ.log_heatKernel_inv ht, KPZ.log_heatKernel_inv ht, norm_add_sq_real]
  have he : Real.log (2 * Real.pi * t)⁻¹ -
        (‖z‖ ^ 2 + 2 * ⟪z, e⟫_ℝ + ‖e‖ ^ 2) / (2 * t) -
        (Real.log (2 * Real.pi * t)⁻¹ - ‖z‖ ^ 2 / (2 * t)) =
      -(⟪z, e⟫_ℝ / t + ‖e‖ ^ 2 / (2 * t)) := by ring
  rw [he, abs_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos ht, abs_of_nonneg (by positivity : 0 ≤ ‖e‖ ^ 2 / (2 * t))]
  gcongr
  rw [mul_comm]
  exact abs_real_inner_le_norm z e

/-- The closed squares are compact. -/
public theorem isCompact_closedSquare_room (c : Plane) (r : ℝ) :
    IsCompact (closedSquare c r) := by
  have hc : IsClosed (closedSquare c r) := by
    have he : closedSquare c r = ⋂ i : Fin 2, {x : Plane | |x i - c i| ≤ r / 2} := by
      ext x
      change (∀ i : Fin 2, |x i - c i| ≤ r / 2) ↔ _
      rw [mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun i =>
      isClosed_le (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const
  by_cases hr : 0 ≤ r
  · have hs : closedSquare c r ⊆ Metric.closedBall c r := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h := KPZ.norm_le_two_mul (by positivity : 0 ≤ r / 2) (x := x - c) (fun i => hx i)
      linarith
    exact (isCompact_closedBall c r).of_isClosed_subset hc hs
  · have he : closedSquare c r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := (abs_nonneg (x 0 - c 0)).trans (hx 0)
      linarith
    rw [he]
    exact isCompact_empty

/-- The centre belongs to every nonnegative closed square of that centre. -/
public theorem center_mem_closedSquare_room (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ closedSquare c r := by
  intro i
  rw [sub_self, abs_zero]
  positivity

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The free height is continuous in the two endpoints at every sample point. -/
public theorem freeHeight_continuous (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b : ℝ} (hab : a + 2 ≤ b) (ω : Ω) :
    Continuous (fun z : Plane × Plane => freeHeight η d v ξ a b z.1 z.2 ω) := by
  have h := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.2.2 ω
  unfold freeHeight
  simp_rw [KPZ.log_heatKernel_inv (by linarith : 0 < b - a)]
  refine h.add ?_
  fun_prop

/-- A free-height version measurable for any region containing its active slab.
At each fixed pair it agrees almost surely with the given height. -/
public theorem regional_freeHeight (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b : ℝ} (hab : a + 2 ≤ b) {R : Set (ℝ × Plane)}
    (hR : timeSlab (a + 1) (b - 1) ⊆ R) :
    ∃ F : (Plane × Plane) × Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R)] F ∧
      ∀ x y, (fun ω => F ((x, y), ω)) =ᵐ[P] freeHeight η d v ξ a b x y := by
  let I := Icc (a + 1) (b - 1)
  let B : ℝ → Set Plane := fun _ => univ
  obtain ⟨g, hg, he⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ
    I measurableSet_Icc a b (by linarith) B (fun _ => isClosed_univ)
  let F : (Plane × Plane) × Ω → ℝ := fun q =>
    Real.log (g q).toReal + Real.log (heatKernel (b - a) (q.1.2 - q.1.1))
  refine ⟨F, ?_, ?_⟩
  · have hg' := hg.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (Foundations.Regional.noiseSigma_mono (fun p hp => hR ⟨hp.1.1, mem_univ _⟩)))) le_rfl
    let : MeasurableSpace Ω := noiseSigma ξ R
    have hh : Continuous (fun q : Plane × Plane => Real.log
        (heatKernel (b - a) (q.2 - q.1))) := by
      simp_rw [KPZ.log_heatKernel_inv (by linarith : 0 < b - a)]
      fun_prop
    exact (Real.measurable_log.comp hg'.ennreal_toReal).add (hh.measurable.comp measurable_fst)
  · intro x y
    let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
    have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise a b hab).1
    filter_upwards [he ν inferInstance, hc] with ω hω hω'
    have hm : tubeMass η d v ξ I a b ν B ω = twoEndedMass η d v ξ a b x y ω := by
      simp only [tubeMass, B, Set.mem_univ, implies_true, ofPred_true, indicator_univ, twoEndedMass, mass, I,
        ν]
    have hν : ∫⁻ z, g (z, ω) ∂ν ω = g ((x, y), ω) := by simp only [ν, Kernel.const_apply, lintegral_dirac]
    rw [hν, hm, hω' x y] at hω
    dsimp only [F, freeHeight]
    rw [← hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end KPZ.Room
