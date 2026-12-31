module

public import SigmaModel.Proofs.Compact.Quartic.Alignment
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Statements.Moves.Trace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Module

/-! Ambient derivative identities for CompactRemainderTrace, P2:L1563–1574. -/

public section

namespace SigmaModel.MovesRemainderTrace

open Compact CompactQuartic ContinuousLinearMap Filter
open scoped Topology

noncomputable section

variable {R n : ℕ} [NeZero R]

abbrev Hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (p : E) :=
  fderiv ℝ (fderiv ℝ F) p

@[expose] def basisVec (i : Fin n) : Amb n := EuclideanSpace.single i 1

theorem sum_basis_inner (v : Amb n) :
    ∑ i : Fin n, inner ℝ v (basisVec i) • basisVec i = v := by
  classical
  ext j
  simp [basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]

theorem radial_gradient (U : Config (Site R R) n → ℝ)
    {p : Field R n} (hp : DifferentiableAt ℝ (normalizedExtension U) p)
    (x : Site R R) :
    fderiv ℝ (normalizedExtension U) p (Pi.single x (p x)) = 0 := by
  let v : Field R n := Pi.single x (p x)
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hf : HasFDerivAt (normalizedExtension U) (fderiv ℝ (normalizedExtension U) p)
      (p + (0 : ℝ) • v) := by simpa using hp.hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hline
  have he : (fun t : ℝ => normalizedExtension U (p + t • v)) =ᶠ[𝓝 0]
      fun _ => normalizedExtension U p := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have heq : p + t • v = fun y => (if y = x then 1 + t else 1) • p y := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [v, add_smul]
      · simp [v, hy]
    rw [heq]
    apply normalizedExtension_pos_scale
    intro y
    change -1 < t at ht
    split <;> linarith
  have hh := h.congr_of_eventuallyEq he.symm
  simpa [v] using hh.deriv.symm

theorem radial_hessian (U : Config (Site R R) n → ℝ)
    {p : Field R n} (hp : ContDiffAt ℝ 2 (normalizedExtension U) p)
    (x : Site R R) (v : Field R n) :
    Hessian (normalizedExtension U) p v (Pi.single x (p x)) =
      -fderiv ℝ (normalizedExtension U) p (Pi.single x (v x)) := by
  let L : Field R n →L[ℝ] Field R n :=
    (ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x).comp (proj x)
  have hL (w : Field R n) : L w = Pi.single x (w x) := rfl
  have he : (fun w => fderiv ℝ (normalizedExtension U) w (L w)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hp.eventually (by decide)] with w hw
    rw [hL]
    exact radial_gradient U (hw.differentiableAt (by decide)) x
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h := congrArg (fun D : Field R n →L[ℝ] ℝ => D v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply hd L.differentiableAt, L.fderiv] at h
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_apply, flip_apply,
    comp_apply, hL] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [Hessian, add_comm] using h)

def skewMap (a b : Amb n) : Amb n →L[ℝ] Amb n :=
  (innerSL ℝ b).smulRight a - (innerSL ℝ a).smulRight b

theorem skewMap_apply (a b v : Amb n) :
    skewMap a b v = inner ℝ b v • a - inner ℝ a v • b := by
  simp [skewMap]

theorem skewMap_skew (a b : Amb n) : Bg.SpinSkew (skewMap a b) := by
  intro u v
  rw [skewMap_apply, skewMap_apply, inner_sub_left, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b u, real_inner_comm a u]
  ring

omit [NeZero R] in
theorem ambient_rotation_invariant {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {p : Field R n} (hp : p ∈ ambientChart (chart τ)) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    normalizedExtension U (fun x => g (p x)) = normalizedExtension U p := by
  obtain ⟨hp, hq⟩ := hp
  have hg (x : Site R R) : g (p x) ≠ 0 := fun h => hp x (g.injective (h.trans g.map_zero.symm))
  unfold normalizedExtension
  rw [dite_eq_left hg, dite_eq_left hp]
  have he : (fun x => unitSpin (g (p x)) (hg x)) =
      rotConfig g (fun x => unitSpin (p x) (hp x)) := by
    funext x
    apply Subtype.ext
    change hat (g (p x)) = g (hat (p x))
    simp [hat]
  rw [he]
  exact hInv g _ hq

theorem skew_gradient {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {p : Field R n} (hp : p ∈ ambientChart (chart τ))
    (hs : DifferentiableAt ℝ (normalizedExtension U) p)
    (A : Amb n →L[ℝ] Amb n) (hA : Bg.SpinSkew A) :
    fderiv ℝ (normalizedExtension U) p (fun x => A (p x)) = 0 := by
  let curve := fun (t : ℝ) (x : Site R R) => Bg.rotationExpIso A hA t (p x)
  have hcurve : HasDerivAt curve (fun x => A (p x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    simpa [curve, Bg.rotationExpIso_apply, Bg.rotationExp_zero] using
      Bg.hasDerivAt_rotationExp_apply A 0 (p x)
  have hzero : curve 0 = p := by
    funext x
    simp [curve, Bg.rotationExpIso_apply, Bg.rotationExp_zero]
  have hf : HasFDerivAt (normalizedExtension U) (fderiv ℝ (normalizedExtension U) p)
      (curve 0) := hzero ▸ hs.hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hcurve
  have he : normalizedExtension U ∘ curve = fun _ => normalizedExtension U p :=
    funext fun t => ambient_rotation_invariant hInv hp (Bg.rotationExpIso A hA t)
  rw [he] at h
  simpa using h.deriv.symm

theorem skew_hessian {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    {p : Field R n} (hp : p ∈ ambientChart (chart τ))
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) p)
    (A : Amb n →L[ℝ] Amb n) (hA : Bg.SpinSkew A) (v : Field R n) :
    Hessian (normalizedExtension U) p v (fun x => A (p x)) =
      -fderiv ℝ (normalizedExtension U) p (fun x => A (v x)) := by
  let L : Field R n →L[ℝ] Field R n :=
    ContinuousLinearMap.pi fun x => A.comp (proj x)
  have hL (w : Field R n) : L w = fun x => A (w x) := rfl
  have he : (fun w => fderiv ℝ (normalizedExtension U) w (L w)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(chart_open τ).mem_nhds hp,
      hs.eventually (by decide)] with w hw hw'
    rw [hL]
    exact skew_gradient hInv hw (hw'.differentiableAt (by decide)) A hA
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h := congrArg (fun D : Field R n →L[ℝ] ℝ => D v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply hd L.differentiableAt, L.fderiv] at h
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_apply, flip_apply,
    comp_apply, hL] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [Hessian, add_comm] using h)

/-- The denominator of the explicit flow is irrelevant to radially normalized energies. -/
def flowNumerator (η t : ℝ) (z q : Sph n) : Amb n :=
  (q : Amb n) + (inner ℝ (z : Amb n) (q : Amb n) * (Real.cosh (η*t) - 1) +
    Real.sinh (η*t)) • (z : Amb n)

theorem flowNumerator_deriv (η t : ℝ) (z q : Sph n) :
    HasDerivAt (fun t => flowNumerator η t z q)
      ((inner ℝ (z : Amb n) (q : Amb n) * (Real.sinh (η*t) * η) +
        Real.cosh (η*t) * η) • (z : Amb n)) t := by
  have ha : HasDerivAt (fun s : ℝ => η*s) η t := by
    simpa using (hasDerivAt_id t).const_mul η
  exact ((((Real.hasDerivAt_cosh (η*t)).comp t ha).sub_const 1 |>.const_mul
    (inner ℝ (z : Amb n) (q : Amb n))).add
    ((Real.hasDerivAt_sinh (η*t)).comp t ha) |>.smul_const (z : Amb n)).const_add (q : Amb n)

theorem flowNumerator_second (η : ℝ) (z q : Sph n) :
    HasDerivAt (deriv (fun t => flowNumerator η t z q))
      ((η ^ 2 * inner ℝ (z : Amb n) (q : Amb n)) • (z : Amb n)) 0 := by
  rw [show deriv (fun t => flowNumerator η t z q) = _ from
    funext fun t => (flowNumerator_deriv η t z q).deriv]
  have ha : HasDerivAt (fun s : ℝ => η*s) η 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul η
  have h := (((((Real.hasDerivAt_sinh (η*0)).comp 0 ha).mul_const η).const_mul
    (inner ℝ (z : Amb n) (q : Amb n))).add
    (((Real.hasDerivAt_cosh (η*0)).comp 0 ha).mul_const η)).smul_const (z : Amb n)
  convert h using 1 <;> simp only [Function.comp_apply, Pi.add_apply, mul_zero,
    Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, add_zero]
  module

theorem flowNumerator_eq (U : Config (Site R R) n → ℝ) (η : Site R R → ℝ)
    (z : Sph n) (q : Config (Site R R) n) :
    (fun t => normalizedExtension U (fun x => projectedFlow (η x) t z (q x))) =ᶠ[𝓝 0]
      fun t => normalizedExtension U (fun x => flowNumerator (η x) t z (q x)) := by
  let a (x : Site R R) (t : ℝ) :=
    Real.cosh (η x * t) + inner ℝ (z : Amb n) (q x : Amb n) * Real.sinh (η x * t)
  have ha (x : Site R R) : Continuous (a x) := by dsimp [a]; fun_prop
  have hpos (x : Site R R) : ∀ᶠ t in 𝓝 0, 0 < a x t := by
    exact continuousAt_const.eventually_lt (ha x).continuousAt (by simp [a])
  filter_upwards [eventually_all.mpr hpos] with t ht
  have he : (fun x => projectedFlow (η x) t z (q x)) =
      fun x => (a x t)⁻¹ • flowNumerator (η x) t z (q x) := by
    funext x
    dsimp [projectedFlow, flowNumerator, a]
    congr 1
    module
  rw [he, normalizedExtension_pos_scale U _ _ (fun x => inv_pos.mpr (ht x))]

theorem second_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (u : ℝ → E) {v a : E}
    (hF : ContDiffAt ℝ 2 F (u 0)) (hu : ∀ t, DifferentiableAt ℝ u t)
    (hv : deriv u 0 = v) (ha : HasDerivAt (deriv u) a 0) :
    deriv (deriv (F ∘ u)) 0 = Hessian F (u 0) v v + fderiv ℝ F (u 0) a := by
  have he : deriv (F ∘ u) =ᶠ[𝓝 0] fun t => fderiv ℝ F (u t) (deriv u t) := by
    filter_upwards [(hu 0).continuousAt.eventually (hF.eventually (by decide))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (hu t).hasDerivAt).deriv
  rw [he.deriv_eq]
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 (hu 0).hasDerivAt).clm_apply ha
  simpa only [Function.comp_apply, hv, Hessian] using h.deriv

theorem flowSecond_raw (U : Config (Site R R) n → ℝ) (η : Site R R → ℝ)
    (q : Config (Site R R) n) (z : Sph n)
    (hs : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n))) :
    flowSecond η U q z =
      Hessian (normalizedExtension U) (fun x => (q x : Amb n))
        (fun x => η x • (z : Amb n)) (fun x => η x • (z : Amb n)) +
      fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n))
        (fun x => (η x ^ 2 * inner ℝ (z : Amb n) (q x : Amb n)) • (z : Amb n)) := by
  let u : ℝ → Field R n := fun t x => flowNumerator (η x) t z (q x)
  have hu0 : u 0 = fun x => (q x : Amb n) := by
    funext x
    simp [u, flowNumerator]
  have hu (t : ℝ) : HasDerivAt u
      (fun x => (inner ℝ (z : Amb n) (q x : Amb n) * (Real.sinh (η x*t) * η x) +
        Real.cosh (η x*t) * η x) • (z : Amb n)) t := by
    exact hasDerivAt_pi.mpr fun x => flowNumerator_deriv (η x) t z (q x)
  have hv : deriv u 0 = fun x => η x • (z : Amb n) := by
    rw [(hu 0).deriv]
    simp
  have ha : HasDerivAt (deriv u)
      (fun x => (η x ^ 2 * inner ℝ (z : Amb n) (q x : Amb n)) • (z : Amb n)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    have he : (fun t => deriv u t x) = deriv (fun t => flowNumerator (η x) t z (q x)) :=
      funext fun t => by rw [(hu t).deriv, (flowNumerator_deriv (η x) t z (q x)).deriv]
    rw [he]
    exact flowNumerator_second (η x) z (q x)
  unfold flowSecond
  rw [(flowNumerator_eq U η z q).deriv.deriv_eq]
  have h := second_curve (normalizedExtension U) u (hu0.symm ▸ hs)
    (fun t => (hu t).differentiableAt) hv ha
  rw [hu0] at h
  exact h

end
end SigmaModel.MovesRemainderTrace
