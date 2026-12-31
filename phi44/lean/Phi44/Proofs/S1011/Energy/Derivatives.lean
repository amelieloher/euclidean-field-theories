module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7b.Mix.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The two derivatives of the Wick quartic in paper lines 3547–3550. -/

open Finset Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N b : ℕ} [NeZero N] [NeZero b]

private theorem entry_one (H : TorusField N → ℝ) (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 H φ ![x] = sitePartial x H φ := by
  rw [derivEntry, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

private theorem refQuad_gradient (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.IsSymm)
    (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))) φ ![x] = (A *ᵥ φ) x := by
  classical
  let L : TorusField N →L[ℝ] TorusField N := A.mulVecLin.toContinuousLinearMap
  have hd (i : TorusSite N) :
      HasFDerivAt (fun ψ : TorusField N => ψ i * (L ψ) i)
        (φ i • ((ContinuousLinearMap.proj i).comp L) + (L φ) i • (ContinuousLinearMap.proj i)) φ :=
    (ContinuousLinearMap.proj i).hasFDerivAt.mul ((ContinuousLinearMap.proj i).comp L).hasFDerivAt
  have hd' := (HasFDerivAt.fun_sum (u := univ) (fun i _ => hd i)).const_mul (1 / 2 : ℝ)
  rw [entry_one, sitePartial]
  change fderiv ℝ (fun ψ : TorusField N => (1 / 2 : ℝ) * ∑ i, ψ i * (L ψ) i) φ (Pi.single x 1) = _
  rw [hd'.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_add_distrib, L, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one, Pi.single_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  have hs : ∑ i, φ i * A i x = (A *ᵥ φ) x :=
    sum_congr rfl fun i _ => by
      change φ i * A i x = A x i * φ i
      rw [hA.apply i x, mul_comm]
  simp only [show MulOpposite.op (1 : ℝ) = 1 from rfl, one_smul, Matrix.col_apply]
  rw [hs]
  ring

private noncomputable def centeredPoly (a u : ℝ) : ℝ := u ^ 4 - 6 * a * u ^ 2

private theorem centeredPoly_first (a u : ℝ) :
    HasDerivAt (centeredPoly a) (4 * u ^ 3 - 12 * a * u) u := by
  have h := ((hasDerivAt_id' u).pow 4).sub (((hasDerivAt_id' u).pow 2).const_mul (6 * a))
  have hh : HasDerivAt (centeredPoly a)
      ((4 : ℝ) * u ^ (4 - 1 : ℕ) * 1 - 6 * a * ((2 : ℝ) * u ^ (2 - 1 : ℕ) * 1)) u := h
  convert hh using 1
  norm_num
  ring

private theorem centeredPoly_second (a u : ℝ) :
    iteratedDeriv 2 (centeredPoly a) u = 12 * (u ^ 2 - a) := by
  have he : deriv (centeredPoly a) = fun v => 4 * v ^ 3 - 12 * a * v :=
    funext fun v => (centeredPoly_first a v).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he]
  calc
    _ = _ := ((((hasDerivAt_id' u).pow 3).const_mul 4).sub
      ((hasDerivAt_id' u).const_mul (12 * a))).deriv
    _ = _ := by norm_num; ring

private theorem centeredPoly_smooth (a : ℝ) : ContDiff ℝ 2 (centeredPoly a) := by
  unfold centeredPoly
  fun_prop

private theorem row_apply_single {X : Type*} (J : Matrix X (TorusSite N) ℝ)
    (a : X) (x : TorusSite N) :
    (J *ᵥ Pi.single x 1) a = J a x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

private theorem row_force {X : Type*} (J : Matrix X (TorusSite N) ℝ) (a : X) (v : ℝ)
    (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 (fun ψ => centeredPoly v ((J *ᵥ ψ) a)) φ ![x] =
      (4 * ((J *ᵥ φ) a) ^ 3 - 12 * v * (J *ᵥ φ) a) * J a x := by
  let L : TorusField N →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp J.mulVecLin.toContinuousLinearMap
  have hd := (centeredPoly_first v (L φ)).comp_hasFDerivAt φ L.hasFDerivAt
  rw [entry_one, sitePartial]
  change fderiv ℝ (fun ψ => centeredPoly v (L ψ)) φ (Pi.single x 1) = _
  rw [show (fun ψ => centeredPoly v (L ψ)) = centeredPoly v ∘ L from rfl, hd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, row_apply_single]

private theorem row_hessian {X : Type*} (J : Matrix X (TorusSite N) ℝ) (a : X) (v : ℝ)
    (φ : TorusField N) (x y : TorusSite N) :
    derivEntry 2 (fun ψ => centeredPoly v ((J *ᵥ ψ) a)) φ ![x, y] =
      12 * (((J *ᵥ φ) a) ^ 2 - v) * J a x * J a y := by
  let L : TorusField N →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp J.mulVecLin.toContinuousLinearMap
  change derivEntry 2 (centeredPoly v ∘ L) φ ![x, y] = _
  rw [derivEntry, L.iteratedFDeriv_comp_right (centeredPoly_smooth v) φ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, row_apply_single]
  let M := iteratedFDeriv ℝ 2 (centeredPoly v) ((J *ᵥ φ) a)
  change M (fun j => J a (![x, y] j)) = _
  rw [show (fun j => J a (![x, y] j)) = (fun j => J a (![x, y] j) • (1 : ℝ)) by
    simp only [smul_eq_mul, mul_one]]
  rw [ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, centeredPoly_second,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  simp only [Matrix.cons_val_zero]
  ring

private theorem wick_derivatives (m : ℕ) (ν t g : ℝ) (φ : TorusField N) :
    let J := condMean b 0 m N ν t
    let V := levelZeroCov b m N ν t
    let Q := quarticPart b m N ν t g
    (∀ x, derivEntry 1 Q φ ![x] =
      (ν ^ 2 * g) * ∑ a, J a x * (((J *ᵥ φ) a) ^ 3 - 3 * V a a * (J *ᵥ φ) a)) ∧
    ∀ x y, hessian Q φ x y =
      (3 * ν ^ 2 * g) * ∑ a, J a x * J a y * (((J *ᵥ φ) a) ^ 2 - V a a) := by
  intro J V Q
  let F a := fun ψ : TorusField N => centeredPoly (V a a) ((J *ᵥ ψ) a)
  have hc (a : TorusSite (b ^ (m - 0) * N)) : ContDiff ℝ 2 (F a) :=
    (centeredPoly_smooth _).comp
      (((ContinuousLinearMap.proj a).comp J.mulVecLin.toContinuousLinearMap).contDiff)
  have hsum (k : ℕ) (hk : k ≤ 2) (xs : Fin k → TorusSite N) :
      derivEntry k Q φ xs = (ν ^ 2 * g / 4) * ∑ a, derivEntry k (F a) φ xs := by
    change derivEntry k (fun ψ => (ν ^ 2 * g / 4) • ∑ a, F a ψ) φ xs = _
    rw [derivEntry, iteratedFDeriv_const_smul_apply'
      (ContDiff.sum (fun a _ => (hc a).of_le (by exact_mod_cast hk))).contDiffAt,
      iteratedFDeriv_fun_sum_apply (fun a _ => ((hc a).of_le (by exact_mod_cast hk)).contDiffAt),
      _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    rfl
  constructor
  · intro x
    rw [hsum 1 (by decide)]
    simp only [F, row_force, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  · intro x y
    change derivEntry 2 Q φ ![x, y] = _
    rw [hsum 2 (by decide)]
    simp only [F, row_hessian, mul_sum]
    exact sum_congr rfl fun a _ => by ring

/-- Both derivatives split into the reference precision, the Wick polynomial, and the remainder. -/
public theorem tunedEnergy_derivatives (m : ℕ) (ν t g : ℝ) (H : TorusField N → ℝ)
    (hH : ContDiff ℝ 2 H) (hC : (refCov b m N ν t).PosDef) (φ : TorusField N) :
    let A := (refCov b m N ν t)⁻¹
    let J := condMean b 0 m N ν t
    let V := levelZeroCov b m N ν t
    let R := expandRemainder b m N ν t g H
    (∀ x, derivEntry 1 H φ ![x] - (A *ᵥ φ) x =
      (ν ^ 2 * g) * (∑ a, J a x * (((J *ᵥ φ) a) ^ 3 - 3 * V a a * (J *ᵥ φ) a)) +
        derivEntry 1 R φ ![x]) ∧
    ∀ x y, hessian H φ x y - A x y =
      (3 * ν ^ 2 * g) * (∑ a, J a x * J a y * (((J *ᵥ φ) a) ^ 2 - V a a)) +
        derivEntry 2 R φ ![x, y] := by
  intro A J V R
  let Q := refQuad b m N ν t
  let P := quarticPart b m N ν t g
  have hA : A.IsSymm := hC.inv.isHermitian.isSymm
  have hQ := mix_quadratic_derivatives hA
  have hQc : ContDiff ℝ 2 Q := hQ.1.1.of_le (by simp)
  have hPc : ContDiff ℝ 2 P := by unfold P quarticPart Matrix.mulVec dotProduct; fun_prop
  have hRc : ContDiff ℝ 2 R := (((hH.sub contDiff_const).sub hQc).sub hPc)
  have hsplit : H = fun ψ => Q ψ + P ψ + R ψ + H 0 := by
    funext ψ
    change H ψ = Q ψ + P ψ + (H ψ - H 0 - Q ψ - P ψ) + H 0
    ring
  have he (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) (xs : Fin k → TorusSite N) :
      derivEntry k H φ xs = derivEntry k Q φ xs + derivEntry k P φ xs + derivEntry k R φ xs := by
    have hq : ContDiff ℝ k Q := hQc.of_le (by exact_mod_cast hk')
    have hp : ContDiff ℝ k P := hPc.of_le (by exact_mod_cast hk')
    have hr : ContDiff ℝ k R := hRc.of_le (by exact_mod_cast hk')
    conv_lhs => rw [hsplit]
    unfold derivEntry
    rw [fun_iteratedFDeriv_add_apply ((hq.add hp).add hr).contDiffAt contDiffAt_const,
      _root_.add_apply, iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, _root_.zero_apply, add_zero,
      fun_iteratedFDeriv_add_apply (hq.add hp).contDiffAt hr.contDiffAt, _root_.add_apply,
      fun_iteratedFDeriv_add_apply hq.contDiffAt hp.contDiffAt, _root_.add_apply]
  obtain ⟨hp₁, hp₂⟩ := wick_derivatives (b := b) m ν t g φ
  constructor
  · intro x
    rw [he 1 (by decide) (by decide), show derivEntry 1 Q φ ![x] = _ from refQuad_gradient A hA φ x,
      show derivEntry 1 P φ ![x] = _ from hp₁ x]
    ring
  · intro x y
    change derivEntry 2 H φ ![x, y] - A x y = _
    rw [he 2 (by decide) (by decide), show derivEntry 2 Q φ ![x, y] = A x y from congrFun (congrFun (hQ.2 φ) x) y,
      show derivEntry 2 P φ ![x, y] = _ from hp₂ x y]
    ring

end Phi44.Proofs
