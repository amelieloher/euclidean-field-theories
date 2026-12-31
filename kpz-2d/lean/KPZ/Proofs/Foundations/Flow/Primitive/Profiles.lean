module

public import KPZ.Statements.Foundations.NoiseCalculus
import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Smoothness
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Constant-path profiles

The constant-path case of the profile in Section 8.2 is smooth in
the spatial coordinates. Its signed primitive in the time variable has
additive increments in the noise Hilbert space.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Primitive

public noncomputable section

abbrev Coord := Fin 2 → ℝ

def plane : Coord ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

@[expose] def profile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s t : ℝ) (x : Coord) : NoiseSpace l :=
  pathProfile η d v l (Icc s t) (ContinuousMap.const ℝ (plane x))

@[expose] def signedProfile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (t : ℝ) (x : Coord) : NoiseSpace l :=
  if 0 ≤ t then profile η d v l 0 t x else -profile η d v l t 0 x

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}

private theorem finiteInterval (s t : ℝ) : volume (Icc s t) < ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem profile_ae (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (s t : ℝ) (x : Coord) :
    ⇑(profile η d v l s t x) =ᵐ[spaceTimeMeasure l]
      pathProfileFun η d v l (Icc s t) (ContinuousMap.const ℝ (plane x)) :=
  Profile.ae_profile_eq η hd hv hl measurableSet_Icc (finiteInterval s t) _

public theorem ae_time_ne (l : ℝ≥0∞) (t : ℝ) :
    ∀ᵐ p ∂spaceTimeMeasure l, (p : ℝ × Plane).1 ≠ t := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  push Not
  rw [show {p : ℝ × Plane | p.1 = t} = {t} ×ˢ (univ : Set Plane) by ext p; simp]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem profile_add (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (x : Coord) :
    profile η d v l r s x + profile η d v l s t x = profile η d v l r t x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (profile η d v l r s x) (profile η d v l s t x),
    profile_ae hd hv hl r s x, profile_ae hd hv hl s t x, profile_ae hd hv hl r t x,
    ae_time_ne l s] with p ha h₁ h₂ h₃ hp
  rw [ha, Pi.add_apply, h₁, h₂, h₃]
  rcases lt_or_gt_of_ne hp with hp | hp
  · have hn : p.1 ∉ Icc s t := fun h => hp.not_ge h.1
    have he : p.1 ∈ Icc r s ↔ p.1 ∈ Icc r t :=
      ⟨fun h => ⟨h.1, h.2.trans hst⟩, fun h => ⟨h.1, hp.le⟩⟩
    by_cases h : p.1 ∈ Icc r t
    · simp [pathProfileFun, indicator, hn, h, he.mpr h]
    · have h' : p.1 ∉ Icc r s := fun ha => h (he.mp ha)
      simp [pathProfileFun, indicator, hn, h, h']
  · have hn : p.1 ∉ Icc r s := fun h => hp.not_ge h.2
    have he : p.1 ∈ Icc s t ↔ p.1 ∈ Icc r t :=
      ⟨fun h => ⟨hrs.trans h.1, h.2⟩, fun h => ⟨hp.le, h.2⟩⟩
    by_cases h : p.1 ∈ Icc r t
    · simp [pathProfileFun, indicator, hn, h, he.mpr h]
    · have h' : p.1 ∉ Icc s t := fun ha => h (he.mp ha)
      simp [pathProfileFun, indicator, hn, h, h']

theorem profile_self (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (t : ℝ) (x : Coord) :
    profile η d v l t t x = 0 := by
  have h := profile_add (η := η) hd hv hl (le_refl t) (le_refl t) x
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem signedProfile_sub (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s t : ℝ} (hst : s ≤ t) :
    (fun x => signedProfile η d v l t x - signedProfile η d v l s x) =
      profile η d v l s t := by
  funext x
  unfold signedProfile
  split_ifs with ht hs hs
  · have h := profile_add (η := η) hd hv hl hs hst x
    rw [← h]
    abel
  · rw [sub_neg_eq_add, add_comm]
    exact profile_add hd hv hl (le_of_not_ge hs) ht x
  · exact (ht (hs.trans hst)).elim
  · have h := profile_add (η := η) hd hv hl hst (le_of_not_ge ht) x
    rw [← h]
    abel

theorem profile_periodic (s t : ℝ) {a : Plane} (ha : a ∈ lattice l) (x : Coord) :
    profile η d v l s t (x + plane.symm a) = profile η d v l s t x := by
  have he : pathProfileFun η d v l (Icc s t) (ContinuousMap.const ℝ (plane (x + plane.symm a))) =
      pathProfileFun η d v l (Icc s t) (ContinuousMap.const ℝ (plane x)) := by
    funext p
    simp only [pathProfileFun, ContinuousMap.const_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
    rw [add_sub_right_comm, WeightAux.periodize_add_lattice l _ _ ha]
  classical
  exact congrArg (fun f : ℝ × Plane → ℝ =>
    if h : MemLp f 2 (spaceTimeMeasure l) then h.toLp f else 0) he

private def diagonal : Coord →L[ℝ] Plane × Plane :=
  plane.toContinuousLinearMap.prod plane.toContinuousLinearMap

private theorem profile_diagonal (s t : ℝ) :
    profile η d v l s t =
      (fun z : Plane × Plane => pathProfile η d v l (Icc s t) (bridgePath s t z.1 z.2 0)) ∘ diagonal := by
  funext x
  have he : bridgePath s t (plane x) (plane x) 0 = ContinuousMap.const ℝ (plane x) := by
    ext r i
    simp [bridgePath]
  change _ = pathProfile η d v l (Icc s t) (bridgePath s t (plane x) (plane x) 0)
  rw [he, profile]

theorem smooth_profile (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (profile η d v l s t) := by
  rw [profile_diagonal]
  exact (Profile.smooth_profile η hd hv hl measurableSet_Icc (finiteInterval s t) s t 0).comp
    diagonal.contDiff

theorem smooth_signedProfile (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (signedProfile η d v l t) := by
  unfold signedProfile
  split_ifs
  · exact smooth_profile hd hv hl _ _
  · exact (smooth_profile hd hv hl _ _).neg

theorem profile_deriv_bound (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s t : ℝ, s < t → ∀ i ≤ j, ∀ x : Coord,
      ‖iteratedFDeriv ℝ i (profile η d v l s t) x‖ ≤ B * Real.sqrt (t - s) := by
  obtain ⟨C, hC⟩ := profileDerivBound η d l hd hl j
  let U := max 1 ‖diagonal‖
  refine ⟨max C 0 * U ^ j * Real.sqrt v, by positivity, ?_⟩
  intro s t hst i hi x
  rw [profile_diagonal]
  have hs := Profile.smooth_profile η hd hv hl measurableSet_Icc (finiteInterval s t) s t
    (0 : C(unitInterval, Plane))
  rw [diagonal.iteratedFDeriv_comp_right hs x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbound := hC v hv s t hst 0 (diagonal x) i hi
  rw [Real.sqrt_mul hv] at hbound
  have hpow : ‖diagonal‖ ^ i ≤ U ^ j :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hi)
  calc
    _ ≤ (max C 0 * (Real.sqrt v * Real.sqrt (t - s))) * U ^ j := by
      exact mul_le_mul (hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        hpow (by positivity) (by positivity)
    _ = _ := by ring

end

end KPZ.Foundations.Primitive
