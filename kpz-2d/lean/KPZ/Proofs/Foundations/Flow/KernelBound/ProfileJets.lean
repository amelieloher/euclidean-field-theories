module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Partial
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Smoothness

/-!
# Endpoint coordinates and profile derivatives

Use one linear coordinate identification of the two endpoints. Translation by a
lattice lift has no effect on the uniform Hilbert-space bounds on the derivatives.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace KPZ.Foundations.KernelProof

/-- Linear coordinates for the two planar endpoints. -/
def endpoints : (Fin 4 → ℝ) ≃L[ℝ] Plane × Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Plane, Module.finrank_prod])

/-- The profile of an affine bridge whose first endpoint has been translated by a lift. -/
@[expose] def liftedProfile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s t : ℝ) (a : Plane)
    (b : C(unitInterval, Plane)) (z : Fin 4 → ℝ) : NoiseSpace l :=
  pathProfile η d v l (Icc s t) (bridgePath s t ((endpoints z).1 + a) (endpoints z).2 b)

private theorem interval_volume_lt_top (s t : ℝ) : volume (Icc s t) < ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The profiles vary smoothly with endpoints for each centred bridge. -/
theorem contDiff_liftedProfile (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ) (a : Plane)
    (b : C(unitInterval, Plane)) : ContDiff ℝ (⊤ : ℕ∞) (liftedProfile η d v l s t a b) := by
  have hp := Profile.smooth_profile η hd hv hl measurableSet_Icc (interval_volume_lt_top s t) s t b
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ => endpoints z + (a, 0)) :=
    endpoints.contDiff.add contDiff_const
  unfold liftedProfile
  simpa only [Function.comp_def, Prod.fst_add, Prod.snd_add, add_zero]
    using hp.comp hA

/-- The lifted profile is jointly measurable in the bridge and endpoints. -/
theorem measurable_liftedProfile (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ) (a : Plane) :
    Measurable (fun q : (Fin 4 → ℝ) × C(unitInterval, Plane) =>
      liftedProfile η d v l s t a q.2 q.1) := by
  have hp := Profile.continuous_profile η hd hv hl measurableSet_Icc (interval_volume_lt_top s t)
  have he : Measurable (fun q : (Fin 4 → ℝ) × C(unitInterval, Plane) => endpoints q.1) :=
    endpoints.continuous.measurable.comp measurable_fst
  have hinput : Measurable (fun q : (Fin 4 → ℝ) × C(unitInterval, Plane) =>
      (((endpoints q.1).1 + a, (endpoints q.1).2), q.2)) :=
    ((he.fst.add_const a).prodMk he.snd).prodMk measurable_snd
  have hbridge := (Measurability.measurable_bridgePath s t).comp hinput
  exact hp.measurable.comp hbridge

/-- One norm bound controls every coordinate derivative up to the prescribed order. -/
theorem exists_coordinateDeriv_liftedProfile_bound (h : ProfileDerivBound.Stmt)
    (η : Mollifier) {d : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hl : 0 < l) (j : ℕ) (V : ℝ) :
    ∃ B ≥ 0, ∀ {v : ℝ}, 0 ≤ v → v ≤ V → ∀ {s t : ℝ}, s < t → t - s ≤ 1 →
      ∀ (a : Plane) (b : C(unitInterval, Plane)) (α : List (Fin 4)), α.length ≤ j →
      ∀ z, ‖coordinateDeriv α (liftedProfile η d v l s t a b) z‖ ≤ B := by
  obtain ⟨C, hC⟩ := h η d l hd hl j
  let L : (Fin 4 → ℝ) →L[ℝ] Plane × Plane := endpoints.toContinuousLinearMap
  let U := max 1 ‖L‖
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨max C 0 * Real.sqrt (max V 0) * U ^ j, by positivity, ?_⟩
  intro v hv hvV s t hst hτ a b α hα z
  let f (z : Plane × Plane) := pathProfile η d v l (Icc s t) (bridgePath s t z.1 z.2 b)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Profile.smooth_profile η hd hv hl measurableSet_Icc (interval_volume_lt_top s t) s t b
  have heq : liftedProfile η d v l s t a b = (fun z => f (z + (a, 0))) ∘ L := by
    funext z
    simp only [liftedProfile, Function.comp_def, f, L, ContinuousLinearEquiv.coe_coe,
      Prod.fst_add, Prod.snd_add, add_zero]
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun z => f (z + (a, 0))) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [coordinateDeriv_eq_iteratedFDeriv α (contDiff_liftedProfile η hd hv hl s t a b), heq,
    L.iteratedFDeriv_comp_right hcomp z (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hvec (k : Fin α.length) : ‖L (Pi.single (α.get k) 1)‖ ≤ U := by
    calc
      _ ≤ ‖L‖ * ‖Pi.single (α.get k) (1 : ℝ)‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [Pi.norm_single, norm_one, mul_one]
      _ ≤ _ := le_max_right _ _
  rw [iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le _ ((pi_norm_le_iff_of_nonneg
    (zero_le_one.trans hU)).2 hvec)).trans ?_
  have hq : v * (t - s) ≤ max V 0 := by
    exact (mul_le_of_le_one_right hv hτ).trans (hvV.trans (le_max_left _ _))
  have hB := hC v hv s t hst b (L z + (a, 0)) α.length hα
  have hsqrt := Real.sqrt_le_sqrt hq
  have hpow := pow_le_pow_right₀ hU hα
  refine mul_le_mul ?_ hpow (by positivity) (by positivity)
  exact hB.trans (mul_le_mul (le_max_left _ _) hsqrt (Real.sqrt_nonneg _) (le_max_right _ _))

end KPZ.Foundations.KernelProof
