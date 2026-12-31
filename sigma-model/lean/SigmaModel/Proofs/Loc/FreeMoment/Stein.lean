module

public import SigmaModel.Proofs.Loc.FreeMoment.Rotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! One-site weighted Stein identity for `LocFreeMoment` (L3078–L3082). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

theorem spinGenerator_apply {n : ℕ} (e d q : Amb n) :
    spinGenerator e d q = inner ℝ e q • d - inner ℝ d q • e := by
  simp [spinGenerator]

theorem spinGenerator_skew {n : ℕ} (e d : Amb n) : SpinSkew (spinGenerator e d) := by
  intro u v
  simp only [spinGenerator_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm e u, real_inner_comm d u]
  ring

theorem spinGenerator_norm {n : ℕ} (e d : Amb n) :
    ‖spinGenerator e d‖ ≤ 2 * ‖e‖ * ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [spinGenerator_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have he := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e q) (norm_nonneg d)
  have hd := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm d q) (norm_nonneg e)
  linarith only [he, hd, show ‖e‖ * ‖q‖ * ‖d‖ + ‖d‖ * ‖q‖ * ‖e‖ =
    2 * ‖e‖ * ‖d‖ * ‖q‖ by ring]

theorem spin_norm {n : ℕ} (e : Sph n) : ‖(e : Amb n)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp e.property

theorem continuous_ambientConfig {G : Type*} {n : ℕ} :
    Continuous (ambientConfig (ι := G) (n := n)) :=
  continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)

open Classical in
theorem hasDerivAt_ambientRotate {G : Type*} [Fintype G] {n : ℕ}
    (j : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (q : Config G n) :
    HasDerivAt (fun t => ambientConfig (rotateSite j A hA t q))
      (Function.update (fun _ => 0) j (A (q j))) 0 := by
  classical
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [ambientConfig, rotateSite_apply, Function.update_self, rotationExp_zero,
      one_apply_eq_self] using hasDerivAt_rotationExp_apply A 0 (q j)
  · simpa only [ambientConfig, rotateSite_of_ne A hA _ _ hk, Function.update_of_ne hk] using
      (hasDerivAt_const (0 : ℝ) (q k : Amb n))

theorem rotateDotPole {n : ℕ} (e : Sph n) (d : Amb n) (ht : inner ℝ (e : Amb n) d = 0)
    (q : Sph n) :
    inner ℝ (e : Amb n) (spinGenerator e d q) = -inner ℝ d (q : Amb n) := by
  simp [spinGenerator_apply, inner_sub_right, real_inner_smul_right, ht]

theorem rotateDotTangent {n : ℕ} (e : Sph n) (d : Amb n) (ht : inner ℝ (e : Amb n) d = 0)
    (q : Sph n) :
    inner ℝ d (spinGenerator e d q) = inner ℝ (e : Amb n) (q : Amb n) * ‖d‖ ^ 2 := by
  have hz : inner ℝ d (e : Amb n) = 0 := (real_inner_comm _ _).trans ht
  simp [spinGenerator_apply, inner_sub_right, real_inner_smul_right, hz]

private theorem exists_chartReciprocal_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |chartReciprocal t| ≤ K ∧ |deriv chartReciprocal t| ≤ K := by
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    chartReciprocal_smooth.continuous.continuousOn
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (chartReciprocal_smooth.continuous_deriv (by simp)).continuousOn
  exact ⟨max 1 (max a b), le_max_left _ _, fun t ht => ⟨
    (ha t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem exists_chartBounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} (e q : Sph n) (d : Amb n), ‖d‖ ≤ 1 →
      let ξ := inner ℝ (e : Amb n) (q : Amb n)
      |chartReciprocal ξ| ≤ K ∧
      |deriv chartReciprocal ξ * inner ℝ d (q : Amb n)| ≤ K ∧
      |chartReciprocal ξ * ξ * ‖d‖ ^ 2| ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_chartReciprocal_bound
  refine ⟨K, hK, ?_⟩
  intro n e q d hd ξ
  have hξ : |ξ| ≤ 1 := by
    simpa [ξ, spin_norm] using abs_real_inner_le_norm (e : Amb n) (q : Amb n)
  have hη : |inner ℝ d (q : Amb n)| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by
    simpa only [spin_norm, mul_one] using hd)
  obtain ⟨hr, hr'⟩ := h ξ (abs_le.mp hξ)
  refine ⟨hr, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hη).trans hr'
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖d‖ ^ 2)]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hd)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) hξ).trans hr)

/-- The affine scalar readout in the input spins, with the prediction held fixed. -/
def residualReadout {G : Type*} [Fintype G] {n : ℕ}
    (s : ℝ) (a : G → ℝ) (d : Amb n) (m : ℝ) (q : Config G n) : ℝ :=
  s * (∑ j, a j * inner ℝ d (q j : Amb n)) + m

theorem residualReadout_derivative {G : Type*} [Fintype G] {n : ℕ}
    (s : ℝ) (a : G → ℝ) (e : Sph n) (d : Amb n) (hd : inner ℝ (e : Amb n) d = 0)
    (m : ℝ) (j : G) (q : Config G n) :
    let A := spinGenerator (e : Amb n) d
    HasDerivAt (fun t => residualReadout s a d m (rotateSite j A (spinGenerator_skew _ _) t q))
      (s * a j * (inner ℝ (e : Amb n) (q j : Amb n) * ‖d‖ ^ 2)) 0 := by
  classical
  let A := spinGenerator (e : Amb n) d
  let hA := spinGenerator_skew (e : Amb n) d
  let R (t : ℝ) := rotateSite j A hA t q
  have h (k : G) : HasDerivAt (fun t => a k * inner ℝ d (R t k : Amb n))
      (if k = j then a j * (inner ℝ (e : Amb n) (q j : Amb n) * ‖d‖ ^ 2) else 0) 0 := by
    by_cases hk : k = j
    · subst k
      have hh := ((innerSL ℝ d).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_rotationExp_apply A 0 (q j))).const_mul (a j)
      simpa only [R, rotateSite_apply, rotationExp_zero, one_apply_eq_self, ite_true,
        Function.comp_apply, A, innerSL_apply_apply, rotateDotTangent e d hd] using hh
    · rw [ite_eq_right (fun h' => (hk h').elim)]
      simpa only [R, rotateSite_of_ne A hA _ _ hk] using
        hasDerivAt_const 0 (a k * inner ℝ d (q k : Amb n))
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k).const_mul s
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, residualReadout] using
    hs.add_const m

/-- The score of the bounded extension of the chart field at one site. -/
def extendedScore {G : Type*} {n : ℕ} (s c : ℝ) (e : Sph n) (d : Amb n)
    (j : G) (D : Config G n → ℝ) (q : Config G n) : ℝ :=
  let ξ := inner ℝ (e : Amb n) (q j : Amb n)
  (c / s) * (chartReciprocal ξ * D q + deriv chartReciprocal ξ * inner ℝ d (q j : Amb n))

/-- Derivative of the scalar readout along the bounded extension of the chart field. -/
def extendedDriver {G : Type*} {n : ℕ} (c a : ℝ) (e : Sph n) (d : Amb n)
    (j : G) (q : Config G n) : ℝ :=
  let ξ := inner ℝ (e : Amb n) (q j : Amb n)
  c * a * (chartReciprocal ξ * ξ * ‖d‖ ^ 2)

theorem extendedScore_continuous {G : Type*} {n : ℕ} (s c : ℝ) (e : Sph n) (d : Amb n)
    (j : G) {D : Config G n → ℝ} (hD : Continuous D) :
    Continuous (extendedScore s c e d j D) := by
  have he : Continuous (fun q : Config G n => inner ℝ (e : Amb n) (q j : Amb n)) :=
    (innerSL ℝ (e : Amb n)).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
  have hd : Continuous (fun q : Config G n => inner ℝ d (q j : Amb n)) :=
    (innerSL ℝ d).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
  exact continuous_const.mul (((chartReciprocal_smooth.continuous.comp he).mul hD).add
    (((chartReciprocal_smooth.continuous_deriv (by simp)).comp he).mul hd))

theorem extendedDriver_continuous {G : Type*} {n : ℕ} (c a : ℝ) (e : Sph n) (d : Amb n)
    (j : G) : Continuous (extendedDriver c a e d j) := by
  have he : Continuous (fun q : Config G n => inner ℝ (e : Amb n) (q j : Amb n)) :=
    (innerSL ℝ (e : Amb n)).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
  exact continuous_const.mul
    (((chartReciprocal_smooth.continuous.comp he).mul he).mul continuous_const)

theorem conditionalSteinSite {G : Type*} [Fintype G] {n : ℕ}
    (s c m : ℝ) (a : G → ℝ) (e : Sph n) (d : Amb n)
    (he : inner ℝ (e : Amb n) d = 0) (hs : s ≠ 0)
    (j : G) (k : ℕ) {ρ D : Config G n → ℝ} (hρ : Continuous ρ) (hD : Continuous D)
    (hrot : ∀ q, HasDerivAt
      (fun t => ρ (rotateSite j (spinGenerator e d) (spinGenerator_skew _ _) t q))
      (-(ρ q * D q)) 0) :
    let Z := residualReadout s a d m
    let S := extendedScore s c e d j D
    let T := extendedDriver c (a j) e d j
    (∫ q, ρ q * (Z q ^ (k + 1) * S q) ∂productUnif G n) =
      ∫ q, ρ q * ((k + 1) * Z q ^ k * T q) ∂productUnif G n := by
  intro Z S T
  let A := spinGenerator (e : Amb n) d
  let hA := spinGenerator_skew (e : Amb n) d
  let ξ (q : Config G n) := inner ℝ (e : Amb n) (q j : Amb n)
  let η (q : Config G n) := inner ℝ d (q j : Amb n)
  let f (q : Config G n) := ρ q * ((c / s) * chartReciprocal (ξ q)) * Z q ^ (k + 1)
  let L (q : Config G n) := ρ q * ((k + 1) * Z q ^ k * T q)
  let R (q : Config G n) := ρ q * (Z q ^ (k + 1) * S q)
  have hξ : Continuous ξ :=
    (innerSL ℝ (e : Amb n)).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
  have hZ : Continuous Z := by
    unfold Z residualReadout
    exact (continuous_const.mul (continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((innerSL ℝ d).continuous.comp
        (continuous_subtype_val.comp (continuous_apply l))))).add continuous_const
  have hL : Continuous L :=
    hρ.mul ((continuous_const.mul (hZ.pow _)).mul (extendedDriver_continuous _ _ _ _ _))
  have hR : Continuous R :=
    hρ.mul ((hZ.pow _).mul (extendedScore_continuous _ _ _ _ _ hD))
  have hf : Continuous f :=
    (hρ.mul (continuous_const.mul (chartReciprocal_smooth.continuous.comp hξ))).mul (hZ.pow _)
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  have hdi (q : Config G n) : HasDerivAt (fun t => f (rotateSite j A hA t q))
      (L q - R q) 0 := by
    have hq := ((innerSL ℝ (e : Amb n)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_rotationExp_apply A 0 (q j)))
    change HasDerivAt (fun t => inner ℝ (e : Amb n)
      (NormedSpace.exp (t • A) (q j : Amb n))) _ 0 at hq
    have hq' : HasDerivAt (fun t => ξ (rotateSite j A hA t q)) (-η q) 0 := by
      simpa only [ξ, η, rotateSite_apply, innerSL_apply_apply, rotationExp_zero,
        one_apply_eq_self, A, rotateDotPole e d he] using hq
    have hr : HasDerivAt chartReciprocal (deriv chartReciprocal (ξ q))
        (ξ (rotateSite j A hA 0 q)) := by
      rw [rotateSite_zero]
      exact (chartReciprocal_smooth.differentiable (by simp) (ξ q)).hasDerivAt
    have hRec := (hr.comp 0 hq').const_mul (c / s)
    have hZ' := (residualReadout_derivative s a e d he m j q).pow (k + 1)
    have h := ((hrot q).mul hRec).mul hZ'
    simp only [Pi.mul_apply, Pi.pow_apply, rotateSite_zero, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, Function.comp_apply] at h
    refine h.congr_deriv ?_
    dsimp only [L, R, S, T, extendedScore, extendedDriver, Z, ξ, η]
    field_simp
    ring
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hL.sub hR).continuousOn
  have hzero := integral_rotateSiteDerivative j A hA f (fun q => L q - R q)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hL.sub hR).measurable hdi (fun q => hB q trivial)
  rw [integral_sub (hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hzero
  exact (sub_eq_zero.mp hzero).symm

end

end SigmaModel.LocFreeMoment
