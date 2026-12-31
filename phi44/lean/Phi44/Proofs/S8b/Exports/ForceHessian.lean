module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7b.Mix.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The Hessian of the Wick quartic in the inverse-wave identity, paper line 2635. -/

namespace Phi44.Proofs

open Matrix
open scoped Matrix ContDiff

private theorem centeredQuartic_deriv₂ (c u : ℝ) :
    iteratedDeriv 2 (fun z : ℝ => z ^ 4 - 6 * c * z ^ 2) u = 12 * (u ^ 2 - c) := by
  have hd : deriv (fun z : ℝ => z ^ 4 - 6 * c * z ^ 2) = fun z => 4 * z ^ 3 - 12 * c * z := by
    funext z
    have hz := hasDerivAt_id' z
    have h := (hz.pow 4).sub ((hz.pow 2).const_mul (6 * c))
    calc
      _ = _ := h.deriv
      _ = _ := by norm_num; ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
  have hz := hasDerivAt_id' u
  have h := ((hz.pow 3).const_mul 4).sub (hz.const_mul (12 * c))
  calc
    _ = _ := h.deriv
    _ = _ := by norm_num; ring

private noncomputable def exports_hessianRow {X Y : Type*} [Fintype X]
    (J : Matrix Y X ℝ) (x : Y) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ y, (J x y) • ContinuousLinearMap.proj y

private theorem exports_hessianRow_apply {X Y : Type*} [Fintype X]
    (J : Matrix Y X ℝ) (x : Y) (φ : X → ℝ) :
    exports_hessianRow J x φ = (J *ᵥ φ) x := by
  simp only [exports_hessianRow, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]

private theorem exports_hessianRow_single {X Y : Type*} [Fintype X] [DecidableEq X]
    (J : Matrix Y X ℝ) (x : Y) (y : X) :
    exports_hessianRow J x (Pi.single y 1) = J x y := by
  rw [exports_hessianRow_apply]
  simp [mulVec, dotProduct, Pi.single_apply]

private theorem siteQuartic_derivEntry₂ {N : ℕ} [NeZero N] {X : Type*}
    (J : Matrix X (TorusSite N) ℝ) (x : X) (c : ℝ) (φ : TorusField N) (u v : TorusSite N) :
    derivEntry 2 (fun ψ => (J *ᵥ ψ) x ^ 4 - 6 * c * (J *ᵥ ψ) x ^ 2) φ ![u, v] =
      12 * ((J *ᵥ φ) x ^ 2 - c) * J x u * J x v := by
  let L := exports_hessianRow J x
  let f (z : ℝ) := z ^ 4 - 6 * c * z ^ 2
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have he : (fun ψ => (J *ᵥ ψ) x ^ 4 - 6 * c * (J *ᵥ ψ) x ^ 2) = f ∘ L := by
    funext ψ
    simp only [Function.comp_apply, f, L, exports_hessianRow_apply]
  rw [he, derivEntry, L.iteratedFDeriv_comp_right hf φ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L, exports_hessianRow_single]
  rw [exports_hessianRow_apply]
  let M := iteratedFDeriv ℝ 2 f ((J *ᵥ φ) x)
  have hc : (fun i => J x (![u, v] i)) = fun i => (J x (![u, v] i)) • (1 : ℝ) := by
    simp only [smul_eq_mul, mul_one]
  rw [hc]
  change M (fun i => J x (![u, v] i) • (1 : ℝ)) = _
  rw [ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv,
    centeredQuartic_deriv₂, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  simp only [Matrix.cons_val_zero]
  ring

/-- The transported Wick quartic contributes the centered square times the
two conditional-mean entries to the Hessian. -/
public theorem exports_quartic_hessian {N b : ℕ} [NeZero N] [NeZero b]
    (m : ℕ) (ν t g : ℝ) (φ : TorusField N) (u v : TorusSite N) :
    let J := condMean b 0 m N ν t
    let C := levelZeroCov b m N ν t
    hessian (quarticPart b m N ν t g) φ u v =
      (3 * ν ^ 2 * g) * ∑ x, ((J *ᵥ φ) x ^ 2 - C x x) * J x u * J x v := by
  intro J C
  let F (x : TorusSite (b ^ (m - 0) * N)) (ψ : TorusField N) :=
    (J *ᵥ ψ) x ^ 4 - 6 * C x x * (J *ᵥ ψ) x ^ 2
  have hF (x) : ContDiff ℝ 2 (F x) := by unfold F Matrix.mulVec dotProduct; fun_prop
  change derivEntry 2 (quarticPart b m N ν t g) φ ![u, v] = _
  have hQ : quarticPart b m N ν t g = fun ψ => (ν ^ 2 * g / 4) • ∑ x, F x ψ := rfl
  rw [hQ, derivEntry]
  rw [iteratedFDeriv_const_smul_apply' (ContDiff.sum (fun x _ => hF x)).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun x _ => (hF x).contDiffAt), _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  change (ν ^ 2 * g / 4) * ∑ x, derivEntry 2 (F x) φ ![u, v] = _
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := siteQuartic_derivEntry₂ J x (C x x) φ u v
  change derivEntry 2 (F x) φ ![u, v] = _ at h
  rw [h]
  ring

/-- The pointwise Hessian identity from the energy expansion at paper line 2635. -/
public theorem exports_hessian_expansion {N b : ℕ} [NeZero N] [NeZero b]
    (m : ℕ) (ν t g : ℝ) (H : TorusField N → ℝ) (hH : ContDiff ℝ ∞ H)
    (hC : (refCov b m N ν t).PosDef) (φ : TorusField N) (u v : TorusSite N) :
    let J := condMean b 0 m N ν t
    let C := levelZeroCov b m N ν t
    hessian H φ u v = (refCov b m N ν t)⁻¹ u v +
      (3 * ν ^ 2 * g) * ∑ x, ((J *ᵥ φ) x ^ 2 - C x x) * J x u * J x v +
      hessian (expandRemainder b m N ν t g H) φ u v := by
  intro J C
  let Q := refQuad b m N ν t
  let P := quarticPart b m N ν t g
  let R := expandRemainder b m N ν t g H
  have hQ := mix_quadratic_derivatives hC.inv.isHermitian.isSymm
  have hQc : ContDiff ℝ 2 Q := hQ.1.1.of_le (by simp)
  have hP : ContDiff ℝ 2 P := by unfold P quarticPart Matrix.mulVec dotProduct; fun_prop
  have hR : ContDiff ℝ 2 R := (((hH.of_le (by simp)).sub contDiff_const).sub hQc).sub hP
  have hQR : H = fun ψ => Q ψ + P ψ + R ψ + H 0 := by
    funext ψ
    change H ψ = Q ψ + P ψ + (H ψ - H 0 - Q ψ - P ψ) + H 0
    ring
  have he : hessian H φ u v = hessian Q φ u v + hessian P φ u v + hessian R φ u v := by
    change derivEntry 2 H φ ![u, v] = _
    rw [hQR, derivEntry, fun_iteratedFDeriv_add_apply ((hQc.add hP).add hR).contDiffAt contDiffAt_const]
    rw [_root_.add_apply, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply, _root_.zero_apply, add_zero,
      fun_iteratedFDeriv_add_apply (hQc.add hP).contDiffAt hR.contDiffAt, _root_.add_apply,
      fun_iteratedFDeriv_add_apply hQc.contDiffAt hP.contDiffAt, _root_.add_apply]
    rfl
  change _ = _ + _ + hessian R φ u v
  rw [he, show hessian Q φ = (refCov b m N ν t)⁻¹ from hQ.2 φ,
    show hessian P φ u v = _ from exports_quartic_hessian m ν t g φ u v]

end Phi44.Proofs
