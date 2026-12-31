module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Gaussian barrier for one contact coordinate

This is the factor in the proof of Lemma 5.7. It uses a square-root
prefactor with the two-dimensional Gaussian, leaving the positive
half in the drift heat operator.
-/

open Filter InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

/-- The factor indexed by the radius of the omitted disk and elapsed time. -/
@[expose] public noncomputable def contactGaussian (a s : ℝ) (z : Plane) : ℝ :=
  (2 * a / Real.sqrt (a ^ 2 + s)) * Real.exp (-‖z‖ ^ 2 / (4 * (a ^ 2 + s)))

public theorem contactGaussian_contDiff (a s : ℝ) :
    ContDiff ℝ 2 (contactGaussian a s) := by
  unfold contactGaussian
  have h : ContDiff ℝ 2 (fun z : Plane => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  exact (contDiff_const.mul (h.neg.div_const _).exp)

public theorem contactGaussian_continuousOn (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × Plane => contactGaussian a p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  have ht (p : ℝ × Plane) (hp : p ∈ Set.Ici 0 ×ˢ (Set.univ : Set Plane)) :
      0 < a ^ 2 + p.1 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) hp.1
  unfold contactGaussian
  apply ContinuousOn.mul
  · exact continuousOn_const.div₀ (by fun_prop) fun p hp => (Real.sqrt_pos.2 (ht p hp)).ne'
  · apply Real.continuous_exp.comp_continuousOn
    exact (by fun_prop : ContinuousOn (fun p : ℝ × Plane => -‖p.2‖ ^ 2) _).div₀
      (by fun_prop) fun p hp => mul_ne_zero (by norm_num) (ht p hp).ne'

public theorem contactGaussian_nonneg {a s : ℝ} (ha : 0 ≤ a) (z : Plane) :
    0 ≤ contactGaussian a s z := by unfold contactGaussian; positivity

/-- At the initial time the barrier covers the omitted disk. -/
public theorem contactGaussian_initial {a : ℝ} (ha : 0 < a) {z : Plane} (hz : ‖z‖ ≤ a) :
    1 ≤ contactGaussian a 0 z := by
  have htz : -(1 / 4 : ℝ) ≤ -‖z‖ ^ 2 / (4 * (a ^ 2)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith only [hh]
  have he := (Real.add_one_le_exp (-‖z‖ ^ 2 / (4 * a ^ 2))).trans'
    (show (3 / 4 : ℝ) ≤ -‖z‖ ^ 2 / (4 * a ^ 2) + 1 by linarith only [htz])
  unfold contactGaussian
  rw [add_zero, Real.sqrt_sq ha.le, mul_div_cancel_right₀ _ ha.ne']
  linarith only [he]

/-- At positive time the bound on the Gaussian is uniform over the disk. -/
public theorem contactGaussian_decay {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (z : Plane) :
    contactGaussian a s z ≤ 2 * a / Real.sqrt s := by
  have ht : 0 < a ^ 2 + s := add_pos_of_nonneg_of_pos (sq_nonneg a) hs
  have hex : Real.exp (-‖z‖ ^ 2 / (4 * (a ^ 2 + s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold contactGaussian
  exact (mul_le_of_le_one_right (by positivity) hex).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hs)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))))

private theorem exp_norm_sq_deriv (b : ℝ) (x v : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (b * ‖x + t • v‖ ^ 2))
      (Real.exp (b * ‖x + s • v‖ ^ 2) * (2 * b * ⟪x + s • v, v⟫)) s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have h := (hasStrictFDerivAt_norm_sq (x + s • v)).hasFDerivAt.comp_hasDerivAt s hl
  have hh := (h.const_mul b).exp
  simp only [two_nsmul, add_apply, innerSL_apply_apply] at hh
  convert hh using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

private theorem exp_norm_sq_second (b : ℝ) (x v : Plane) :
    iteratedFDeriv ℝ 2 (fun z : Plane => Real.exp (b * ‖z‖ ^ 2)) x ![v, v] =
      Real.exp (b * ‖x‖ ^ 2) * ((2 * b * ⟪x, v⟫) ^ 2 + 2 * b * ‖v‖ ^ 2) := by
  have hc : ContDiff ℝ 2 (fun z : Plane => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hf : ContDiffAt ℝ 2 (fun z : Plane => Real.exp (b * ‖z‖ ^ 2)) x :=
    (contDiff_const.mul hc).exp.contDiffAt
  rw [← contact_line_second hf]
  have he : deriv (fun s : ℝ => Real.exp (b * ‖x + s • v‖ ^ 2)) =
      fun s => Real.exp (b * ‖x + s • v‖ ^ 2) * (2 * b * ⟪x + s • v, v⟫) :=
    funext fun s => (exp_norm_sq_deriv b x v s).deriv
  rw [he]
  have hh : HasDerivAt (fun s : ℝ => 2 * b * ⟪x + s • v, v⟫) (2 * b * ‖v‖ ^ 2) 0 := by
    simp_rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add ⟪x, v⟫).const_mul (2 * b)
  have hh' := ((exp_norm_sq_deriv b x v 0).mul hh).deriv
  change deriv (fun s => Real.exp (b * ‖x + s • v‖ ^ 2) * (2 * b * ⟪x + s • v, v⟫)) 0 = _ at hh'
  rw [hh']
  simp only [zero_smul, add_zero]
  ring

private theorem exp_norm_sq_laplacian (b : ℝ) (x : Plane) :
    Δ (fun z : Plane => Real.exp (b * ‖z‖ ^ 2)) x =
      Real.exp (b * ‖x‖ ^ 2) * (4 * b ^ 2 * ‖x‖ ^ 2 + 4 * b) := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  simp only [exp_norm_sq_second, B.orthonormal.norm_eq_one, one_pow, mul_one, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp_rw [mul_pow, ← Finset.mul_sum, B.sum_sq_inner_left]
  simp only [two_nsmul]
  ring

/-- Gradient of the spatial Gaussian appearing in the barrier. -/
private theorem contactGaussian_gradient {a s : ℝ} (hs : 0 < a ^ 2 + s) (z : Plane) :
    gradient (contactGaussian a s) z =
      (-(contactGaussian a s z) / (2 * (a ^ 2 + s))) • z := by
  apply (toDual ℝ Plane).injective
  simp only [toDual_gradient, map_smul]
  ext v
  let b := -(1 / (4 * (a ^ 2 + s)))
  let c := 2 * a / Real.sqrt (a ^ 2 + s)
  have he : contactGaussian a s = fun x => c * Real.exp (b * ‖x‖ ^ 2) := by
    funext x
    unfold contactGaussian b c
    congr 2
    ring
  have h := (contact_line_deriv
    ((contactGaussian_contDiff a s).differentiable (by norm_num) z) v).deriv
  rw [← h, he]
  have hh := ((exp_norm_sq_deriv b z v 0).const_mul c).deriv
  change deriv (fun s => c * Real.exp (b * ‖z + s • v‖ ^ 2)) 0 = _ at hh
  rw [hh]
  simp only [zero_smul, add_zero, smul_apply, smul_eq_mul, toDual_apply_apply]
  unfold b
  field_simp [hs.ne']
  ring

/-- Spatial Laplacian in the contact coordinate. -/
private theorem contactGaussian_laplacian {a s : ℝ} (hs : 0 < a ^ 2 + s) (z : Plane) :
    Δ (contactGaussian a s) z =
      contactGaussian a s z * (‖z‖ ^ 2 / (4 * (a ^ 2 + s) ^ 2) - 1 / (a ^ 2 + s)) := by
  let b := -(1 / (4 * (a ^ 2 + s)))
  let c := 2 * a / Real.sqrt (a ^ 2 + s)
  have he : contactGaussian a s = c • fun x => Real.exp (b * ‖x‖ ^ 2) := by
    funext x
    unfold contactGaussian b c
    change _ = (2 * a / Real.sqrt (a ^ 2 + s)) * _
    congr 2
    ring
  have hc : ContDiff ℝ 2 (fun z : Plane => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  rw [he, laplacian_smul c (contDiff_const.mul hc).exp.contDiffAt, exp_norm_sq_laplacian]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold b
  field_simp [hs.ne']
  ring

/-- Time derivative of the contact Gaussian. -/
private theorem contactGaussian_hasDerivAt {a s : ℝ} (hs : 0 < a ^ 2 + s) (z : Plane) :
    HasDerivAt (fun t => contactGaussian a t z)
      (contactGaussian a s z *
        (‖z‖ ^ 2 / (4 * (a ^ 2 + s) ^ 2) - 1 / (2 * (a ^ 2 + s)))) s := by
  let A := fun t => a ^ 2 + t
  have hA : HasDerivAt A 1 s := by
    simpa only [A, id_eq] using (hasDerivAt_id s).const_add (a ^ 2)
  have hS : HasDerivAt (fun t => Real.sqrt (A t)) (1 / (2 * Real.sqrt (A s))) s := by
    have hh := (Real.hasDerivAt_sqrt hs.ne').comp s hA
    simpa only [mul_one] using
      (show HasDerivAt (fun t => Real.sqrt (A t)) ((1 / (2 * Real.sqrt (A s))) * 1) s from hh)
  have hA₄ : HasDerivAt (fun t => 4 * A t) 4 s := by
    simpa only [mul_one] using hA.const_mul 4
  have hp := (hasDerivAt_const s (2 * a)).fun_div hS (Real.sqrt_pos.2 hs).ne'
  have he := ((hasDerivAt_const s (-‖z‖ ^ 2)).fun_div hA₄ (mul_ne_zero (by norm_num) hs.ne')).exp
  have hh := hp.mul he
  convert hh using 1
  · rfl
  · change _ = ((0 * Real.sqrt (A s) - 2 * a * (1 / (2 * Real.sqrt (A s)))) /
        Real.sqrt (A s) ^ 2) * Real.exp (-‖z‖ ^ 2 / (4 * A s)) +
      (2 * a / Real.sqrt (A s)) * (Real.exp (-‖z‖ ^ 2 / (4 * A s)) *
        ((0 * (4 * A s) - -‖z‖ ^ 2 * 4) / (4 * A s) ^ 2))
    unfold contactGaussian
    change (2 * a / Real.sqrt (A s) * Real.exp (-‖z‖ ^ 2 / (4 * A s))) *
      (‖z‖ ^ 2 / (4 * (A s) ^ 2) - 1 / (2 * A s)) = _
    have hs' : Real.sqrt (A s) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have hsq : (Real.sqrt (A s)) ^ 2 = A s := Real.sq_sqrt hs.le
    generalize Real.sqrt (A s) = T at *
    rw [← hsq]
    field_simp
    ring

/-- The factor is a supersolution when the radial drift has the bound in the proof of Lemma 5.7. -/
public theorem contactGaussian_supersolution {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (z B : Plane) (hB : -(1 / 4 : ℝ) ≤ ⟪B, z⟫) :
    ∃ D : ℝ, HasDerivAt (fun t => contactGaussian a t z) D s ∧
      Δ (contactGaussian a s) z + 2 * ⟪B, gradient (contactGaussian a s) z⟫ ≤ D := by
  let A := a ^ 2 + s
  have hA : 0 < A := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) hs
  refine ⟨_, contactGaussian_hasDerivAt hA z, ?_⟩
  rw [contactGaussian_laplacian hA, contactGaussian_gradient hA, inner_smul_right]
  let F := contactGaussian a s z
  have hF : 0 ≤ F := contactGaussian_nonneg ha.le z
  have hn : 0 ≤ (1 / 2 + ⟪B, z⟫) / A * F :=
    mul_nonneg (div_nonneg (by linarith only [hB]) hA.le) hF
  change F * (‖z‖ ^ 2 / (4 * A ^ 2) - 1 / A) +
    2 * (-F / (2 * A) * ⟪B, z⟫) ≤ F * (‖z‖ ^ 2 / (4 * A ^ 2) - 1 / (2 * A))
  apply sub_nonneg.mp
  calc
    _ = (1 / 2 + ⟪B, z⟫) / A * F := by field_simp [hA.ne']; ring
    _ ≥ 0 := hn

/-- Spatial regularity of the planar free kernel. -/
public theorem contact_heat_contDiff (t : ℝ) : ContDiff ℝ 2 (heatKernel t) := by
  unfold heatKernel
  have h : ContDiff ℝ 2 (fun z : Plane => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  exact contDiff_const.mul (h.neg.div_const _).exp

/-- The diagonal spatial heat operator on the planar Gaussian. -/
private theorem contact_heat_laplacian {t : ℝ} (ht : 0 < t) (z : Plane) :
    Δ (heatKernel t) z = heatKernel t z * (‖z‖ ^ 2 / t ^ 2 - 2 / t) := by
  let b := -(1 / (2 * t))
  let C := (2 * Real.pi * t)⁻¹
  have he : heatKernel t = C • fun z => Real.exp (b * ‖z‖ ^ 2) := by
    funext z
    unfold heatKernel b C
    change _ = _ * Real.exp _
    congr 2
    ring
  have hc : ContDiff ℝ 2 (fun z : Plane => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  rw [he, laplacian_smul C (contDiff_const.mul hc).exp.contDiffAt, exp_norm_sq_laplacian]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold b
  field_simp [ht.ne']
  ring

/-- The spatial gradient of the planar Gaussian. -/
public theorem contact_heat_gradient {t : ℝ} (ht : 0 < t) (z : Plane) :
    gradient (heatKernel t) z = (-heatKernel t z / t) • z := by
  apply (toDual ℝ Plane).injective
  simp only [toDual_gradient, map_smul]
  ext v
  let b := -(1 / (2 * t))
  let C := (2 * Real.pi * t)⁻¹
  have he : heatKernel t = fun z => C * Real.exp (b * ‖z‖ ^ 2) := by
    funext z
    unfold heatKernel b C
    congr 2
    ring
  have hh := (contact_line_deriv
    ((contact_heat_contDiff t).differentiable (by norm_num) z) v).deriv
  rw [← hh, he]
  have hd := ((exp_norm_sq_deriv b z v 0).const_mul C).deriv
  change deriv (fun s => C * Real.exp (b * ‖z + s • v‖ ^ 2)) 0 = _ at hd
  rw [hd]
  simp only [zero_smul, add_zero, smul_apply, smul_eq_mul, toDual_apply_apply]
  unfold b
  field_simp [ht.ne']

/-- The time derivative of the planar free kernel is half of its Laplacian. -/
public theorem contact_heat_hasDerivAt {t : ℝ} (ht : 0 < t) (z : Plane) :
    HasDerivAt (fun s => heatKernel s z) (Δ (heatKernel t) z / 2) t := by
  let p := 2 * Real.pi
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  have h₁ : HasDerivAt (fun s => p * s) p t := by
    simpa only [one_mul, mul_one, id_eq] using (hasDerivAt_id t).const_mul p
  have h₂ : HasDerivAt (fun s => 2 * s) 2 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul 2
  have hh := (h₁.inv (mul_ne_zero hp.ne' ht.ne')).mul
    (((hasDerivAt_const t (-‖z‖ ^ 2)).fun_div h₂ (mul_ne_zero two_ne_zero ht.ne')).exp)
  rw [contact_heat_laplacian ht]
  convert hh using 1
  · rfl
  · unfold heatKernel
    change _ = (-p / (p * t) ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * t)) +
      (p * t)⁻¹ * (Real.exp (-‖z‖ ^ 2 / (2 * t)) *
        ((0 * (2 * t) - -‖z‖ ^ 2 * 2) / (2 * t) ^ 2))
    change (p * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * t)) * _ / 2 = _
    field_simp [ht.ne', hp.ne']
    ring

end KPZ.Contacts
