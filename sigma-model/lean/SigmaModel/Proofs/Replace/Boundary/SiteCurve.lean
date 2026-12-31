module

public import SigmaModel.Proofs.Compact.Quartic.Normalized
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-! Unit-speed one-site rotation for CompactReplaceSingleSite (P2:L1400–1404). -/

public section

namespace SigmaModel.Replace
open Compact CompactQuartic Filter Set
open scoped Topology

noncomputable section

structure SiteTurn {X : Type*} (q : Config X 3) where
  site : X
  direction : Amb 3
  unit : ‖direction‖ = 1
  orthogonal : inner ℝ (q site : Amb 3) direction = 0

namespace SiteTurn

variable {X : Type*} {q : Config X 3} (T : SiteTurn q)

def point (t : ℝ) : Amb 3 :=
  Real.cos t • (q T.site : Amb 3) + Real.sin t • T.direction

def velocity (t : ℝ) : Amb 3 :=
  (-Real.sin t) • (q T.site : Amb 3) + Real.cos t • T.direction

theorem point_norm (t : ℝ) : ‖T.point t‖ = 1 := by
  have h : ‖T.point t‖^2 = 1 := by
    unfold point
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      T.orthogonal, norm_smul, norm_smul, spin_norm, T.unit]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (T.point t)]

theorem velocity_zero : T.velocity 0 = T.direction := by simp [velocity]

theorem velocity_norm (t : ℝ) : ‖T.velocity t‖ = 1 := by
  have h : ‖T.velocity t‖^2 = 1 := by
    unfold velocity
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      T.orthogonal, norm_smul, norm_smul, spin_norm, T.unit]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero, neg_sq]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (T.velocity t)]

variable [DecidableEq X]

def config (t : ℝ) : Config X 3 :=
  Function.update q T.site ⟨T.point t, by
    rw [Metric.mem_sphere, dist_zero_right]; exact T.point_norm t⟩

theorem config_same (t : ℝ) (x : X) (hx : x ≠ T.site) : T.config t x = q x := by
  simp [config, hx]

theorem config_site (t : ℝ) : (T.config t T.site : Amb 3) = T.point t := by
  simp [config]

theorem config_zero : T.config 0 = q := by
  funext x
  by_cases hx : x = T.site
  · subst x
    apply Subtype.ext
    rw [config_site]
    simp [point]
  · exact T.config_same 0 x hx

omit [DecidableEq X] in
theorem point_deriv (t : ℝ) : HasDerivAt T.point (T.velocity t) t := by
  exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

omit [DecidableEq X] in
theorem velocity_deriv (t : ℝ) : HasDerivAt T.velocity (-T.point t) t := by
  have h := ((Real.hasDerivAt_sin t).neg.smul_const (q T.site : Amb 3)).add
    ((Real.hasDerivAt_cos t).smul_const T.direction)
  convert h using 1
  · funext s
    simp [velocity, neg_smul]
  · simp [point, neg_smul, add_comm]

omit [DecidableEq X] in
theorem displacement (t : ℝ) (ht : 0 ≤ t) : ‖T.point t - q T.site‖ ≤ t := by
  have hh : ‖T.point t - T.point 0‖ ≤ 1 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (T.point_deriv s).hasDerivWithinAt)
      (fun s _ => (T.velocity_norm s).le) (convex_Icc (0:ℝ) t)
      (by simp [ht]) (by simp [ht])
  simpa [point, Real.norm_eq_abs, abs_of_nonneg ht] using hh

theorem config_deriv (t : ℝ) :
    HasDerivAt (fun s x => (T.config s x : Amb 3)) (Pi.single T.site (T.velocity t)) t := by
  apply hasDerivAt_pi.mpr
  intro x
  by_cases hx : x = T.site
  · subst x
    simpa only [config_site, Pi.single_eq_same] using T.point_deriv t
  · simpa only [T.config_same _ _ hx, Pi.single_eq_of_ne hx] using
      (hasDerivAt_const t (q x : Amb 3))

theorem field_velocity_deriv (t : ℝ) :
    HasDerivAt (fun s => (Pi.single T.site (T.velocity s) : X → Amb 3))
      (Pi.single T.site (-T.point t)) t := by
  apply hasDerivAt_pi.mpr
  intro x
  by_cases hx : x = T.site
  · subst x
    simpa only [Pi.single_eq_same] using T.velocity_deriv t
  · simpa only [Pi.single_eq_of_ne hx] using (hasDerivAt_const t (0 : Amb 3))

end SiteTurn

/-- A differentiable radial-normalized extension kills each radial direction. -/
theorem radial_single_zero {X : Type*} [Fintype X] [DecidableEq X]
    (U : Config X 3 → ℝ) (q : Config X 3) (y : X)
    (hU : DifferentiableAt ℝ (normalizedExtension U) (fun x => (q x : Amb 3))) :
    fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb 3))
      (Pi.single y (q y : Amb 3)) = 0 := by
  let p := fun x => (q x : Amb 3)
  let v : X → Amb 3 := Pi.single y (q y : Amb 3)
  have hline : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have heq : p + (0:ℝ) • v = p := by simp
  have hU' := hU.hasFDerivAt
  change HasFDerivAt (normalizedExtension U) _ p at hU'
  rw [← heq] at hU'
  have hd := hU'.comp_hasDerivAt 0 hline
  have he : (normalizedExtension U ∘ fun t : ℝ => p+t • v) =ᶠ[𝓝 0] fun _ => U q := by
    filter_upwards [Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
    let a := fun x : X => if x = y then 1+t else 1
    have ht' : -1 < t := ht
    have ha (x : X) : 0 < a x := by dsimp [a]; split <;> linarith
    have hp : p+t • v = fun x => a x • p x := by
      funext x
      by_cases hx : x = y
      · subst x
        simp [v, a, p, add_smul]
      · simp [v, a, hx]
    change normalizedExtension U (p+t • v) = U q
    rw [hp, normalizedExtension_pos_scale U p a ha, normalizedExtension_coe]
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (U q))

/-- A large normalized first derivative yields a unit tangent descent direction. -/
theorem descent_direction {X : Type*} [Fintype X] [DecidableEq X]
    (U : Config X 3 → ℝ) (q : Config X 3) (y : X) (v : Amb 3)
    (hv : ‖v‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hU : DifferentiableAt ℝ (normalizedExtension U) (fun x => (q x : Amb 3)))
    (hlarge : ε < |jet U q ![y] ![v]|) :
    ∃ T : SiteTurn q, T.site = y ∧
      jet U q ![T.site] ![T.direction] < -ε := by
  let a := (q y : Amb 3)
  let w := v - inner ℝ a v • a
  let L := fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb 3))
  have horth : inner ℝ a w = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, a]
  have hnorm : ‖w‖ ≤ 1 := by
    have h := norm_sub_sq_real v (inner ℝ a v • a)
    rw [norm_smul, Real.norm_eq_abs, show ‖a‖ = 1 by simp [a], mul_one, sq_abs,
      real_inner_smul_right] at h
    rw [real_inner_comm v a] at h
    have hw : w = v - inner ℝ v a • a := by simp [w, real_inner_comm a v]
    rw [← hw] at h
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    nlinarith [sq_nonneg (inner ℝ a v), mul_nonneg (sub_nonneg.mpr hv) (norm_nonneg v)]
  have hjet (u : Amb 3) : jet U q ![y] ![u] = L (Pi.single y u) := by
    simp [jet, iteratedFDeriv_one_apply, L]
  have he : L (Pi.single y w) = L (Pi.single y v) := by
    have hw : Pi.single y w = Pi.single y v - inner ℝ a v • (Pi.single y a : X → Amb 3) := by
      ext x
      by_cases hx : x = y <;> simp [w, hx]
    rw [hw, map_sub, map_smul, radial_single_zero U q y hU]
    simp
  have hwpos : 0 < ‖w‖ := by
    by_contra! hn
    have hwzero : w = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    rw [hjet, ← he, hwzero] at hlarge
    simp at hlarge
    linarith
  let b := ‖w‖⁻¹ • w
  have hb : ‖b‖ = 1 := by
    simp [b, norm_smul, hwpos.ne']
  have hbo : inner ℝ a b = 0 := by simp [b, real_inner_smul_right, horth]
  have hL : L (Pi.single y b) = ‖w‖⁻¹ * L (Pi.single y v) := by
    have hb' : Pi.single y b = ‖w‖⁻¹ • (Pi.single y w : X → Amb 3) := by
      ext x
      by_cases hx : x = y <;> simp [b, hx]
    rw [hb', map_smul, he, smul_eq_mul]
  have hbig : ε < |L (Pi.single y b)| := by
    rw [hL, abs_mul, abs_of_pos (inv_pos.mpr hwpos)]
    rw [hjet] at hlarge
    exact hlarge.trans_le (le_mul_of_one_le_left (abs_nonneg _)
      ((one_le_inv₀ hwpos).mpr hnorm))
  by_cases hsign : L (Pi.single y b) < 0
  · refine ⟨⟨y,b,hb,hbo⟩, rfl, ?_⟩
    change jet U q ![y] ![b] < -ε
    rw [hjet]
    rw [abs_of_neg hsign] at hbig
    linarith
  · have hneg : inner ℝ (q y : Amb 3) (-b) = 0 := by
      change inner ℝ a (-b) = 0
      simp [inner_neg_right,hbo]
    refine ⟨⟨y,-b,by simpa using hb,hneg⟩, rfl, ?_⟩
    change jet U q ![y] ![-b] < -ε
    rw [hjet]
    have hn : (Pi.single y (-b) : X → Amb 3) = -Pi.single y b := by
      ext x
      by_cases hx : x = y <;> simp [hx]
    rw [hn, map_neg]
    rw [abs_of_nonneg (le_of_not_gt hsign)] at hbig
    linarith

end
end SigmaModel.Replace

