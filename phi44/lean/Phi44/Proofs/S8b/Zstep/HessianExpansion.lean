module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S8b.Zstep.FieldDerivative
import Phi44.Proofs.S8b.Zstep.AverageBounds

/-! # Averaging the field Hessian of the differentiated step (paper line 2237) -/

open MeasureTheory
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

/-- The Gaussian image of the mass quadratic contributes exactly (b^2 T)
to the Hessian and has third derivative zero. -/
public theorem zstep_quadratic_image {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Q : TorusField N → ℝ} (hQ : ∃ c : ℝ, ∀ φ,
      Q φ = 1 / 2 * (b : ℝ) ^ 2 * (φ ⬝ᵥ (refInvDerivT b m N ν t *ᵥ φ)) + c) :
    ContDiff ℝ 3 Q ∧ (∀ φ xs, derivEntry 3 Q φ xs = 0) ∧
      ∀ φ x y, hessian Q φ x y = (b : ℝ) ^ 2 * refInvDerivT b m N ν t x y := by
  obtain ⟨c, hc⟩ := hQ
  let T := refInvDerivT b m N ν t
  let A := (b : ℝ) ^ 2 • T
  have hT : T.IsSymm := by
    apply Matrix.IsSymm.ext
    intro x y
    have h : (fun u => (refCov b m N ν u)⁻¹ x y) =ᶠ[nhds t]
        (fun u => (refCov b m N ν u)⁻¹ y x) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      have hh := ((referenceMatricesPosDef N).2 b m ν u hν hu).2.inv.isHermitian
      simpa only [star_trivial] using (hh.apply x y).symm
    exact h.deriv_eq.symm
  have hA : A.IsSymm := hT.smul _
  have hx : Q = fun φ => (1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))) + c := by
    funext φ
    rw [hc]
    simp only [A, T, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  let G (φ : TorusField N) := 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))
  have hg := mix_quadratic_derivatives hA
  have hG : ContDiff ℝ 3 G := hg.1.1.of_le (by simp)
  have he (φ : TorusField N) : hessian Q φ = A := by
    rw [hx]
    ext x y
    have hh := congrFun (congrFun (hg.2 φ) x) y
    change derivEntry 2 G φ ![x, y] = A x y at hh
    change derivEntry 2 (fun p => G p + c) φ ![x, y] = A x y
    unfold derivEntry at hh ⊢
    rw [fun_iteratedFDeriv_add_apply (hG.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      contDiffAt_const, add_apply, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply,
      zero_apply, add_zero, hh]
  have hQ3 : ContDiff ℝ 3 Q := hx.symm ▸ hG.add contDiff_const
  refine ⟨hQ3, ?_, fun φ x y => congrFun (congrFun (he φ) x) y⟩
  intro φ xs
  classical
  let v : TorusField N := Pi.single (xs 0) 1
  let ys : Fin 2 → TorusSite N := Fin.tail xs
  have hEq : (fun u : ℝ => derivEntry 2 Q (φ + u • v) ys) = fun _ => A (ys 0) (ys 1) := by
    funext u
    have hVec : (![ys 0, ys 1] : Fin 2 → TorusSite N) = ys := by
      funext i
      fin_cases i <;> rfl
    have h := congrFun (congrFun (he (φ + u • v)) (ys 0)) (ys 1)
    change derivEntry 2 Q (φ + u • v) ![ys 0, ys 1] = _ at h
    rwa [hVec] at h
  have hDer := zstep_hasDerivAt_field_entry (k := 2) hQ3 φ v ys 0
  rw [hEq] at hDer
  have h₀ := hDer.unique (hasDerivAt_const (0 : ℝ) (A (ys 0) (ys 1)))
  simpa only [zero_smul, add_zero, v, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ys, Fin.cons_self_tail] using h₀

/-- Linearity of the averaged Hessian is applied only once the individual
entries are integrable. -/
public theorem zstep_avg_interpolation_hessian {ν t z : ℝ}
    {D Q F Cov Err : TorusField N → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hF : ContDiff ℝ 2 F)
    (hCov : ContDiff ℝ 2 Cov) (hE : ContDiff ℝ 2 Err)
    (hQ₂ : ∀ φ x y, hessian Q φ x y = (b : ℝ) ^ 2 * refInvDerivT b m N ν t x y)
    (hFI : ∀ x y, Integrable (fun φ => hessian F φ x y) (refLaw b m N ν t))
    (hCI : ∀ x y, Integrable (fun φ => hessian Cov φ x y) (refLaw b m N ν t))
    (hEI : ∀ x y, Integrable (fun φ => hessian Err φ x y) (refLaw b m N ν t))
    (hEq : (fun φ => (b : ℝ) ^ 2 * D φ) =
      fun φ => z * Q φ + F φ - z * Cov φ + Err φ)
    (hD : ContDiff ℝ 2 D) (x y : TorusSite N) :
    (b : ℝ) ^ 2 * refAvgHessian b m N ν t D x y =
      z * (b : ℝ) ^ 2 * refInvDerivT b m N ν t x y + refAvgHessian b m N ν t F x y -
        z * refAvgHessian b m N ν t Cov x y + refAvgHessian b m N ν t Err x y := by
  let μ := refLaw b m N ν t
  have : IsProbabilityMeasure μ := by unfold μ refLaw; infer_instance
  let R (φ : TorusField N) := z * Q φ + F φ - z * Cov φ + Err φ
  have hR₂ (φ : TorusField N) :
      hessian R φ x y = z * ((b : ℝ) ^ 2 * refInvDerivT b m N ν t x y) + hessian F φ x y -
        z * hessian Cov φ x y + hessian Err φ x y := by
    have hQz : ContDiff ℝ 2 (z • Q) := contDiff_const.mul hQ
    have hCz : ContDiff ℝ 2 (z • Cov) := contDiff_const.mul hCov
    change derivEntry 2 (fun p => ((z • Q) p + F p) - (z • Cov) p + Err p) φ ![x, y] = _
    have hQφ := hQ₂ φ x y
    simp only [hessian, Matrix.of_apply, derivEntry] at hQφ ⊢
    rw [fun_iteratedFDeriv_add_apply ((hQz.add hF).sub hCz).contDiffAt hE.contDiffAt, add_apply,
      fun_iteratedFDeriv_sub_apply (hQz.add hF).contDiffAt hCz.contDiffAt, sub_apply,
      fun_iteratedFDeriv_add_apply hQz.contDiffAt hF.contDiffAt, add_apply,
      iteratedFDeriv_const_smul_apply hQ.contDiffAt, iteratedFDeriv_const_smul_apply hCov.contDiffAt,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hQφ]
  have hScale (φ : TorusField N) : hessian R φ x y = (b : ℝ) ^ 2 * hessian D φ x y := by
    change hessian (fun ψ => z * Q ψ + F ψ - z * Cov ψ + Err ψ) φ x y = _
    rw [← hEq]
    change derivEntry 2 ((b : ℝ) ^ 2 • D) φ ![x, y] = _
    simp only [hessian, Matrix.of_apply, derivEntry]
    rw [iteratedFDeriv_const_smul_apply hD.contDiffAt, smul_apply, smul_eq_mul]
  change (b : ℝ) ^ 2 * (∫ φ, hessian D φ x y ∂μ) = _
  rw [← integral_const_mul]
  simp_rw [← hScale, hR₂]
  let q := z * ((b : ℝ) ^ 2 * refInvDerivT b m N ν t x y)
  let f (φ : TorusField N) := hessian F φ x y
  let c (φ : TorusField N) := z * hessian Cov φ x y
  let e (φ : TorusField N) := hessian Err φ x y
  have hf : Integrable f μ := hFI x y
  have hc : Integrable c μ := (hCI x y).const_mul z
  have he : Integrable e μ := hEI x y
  have hq : Integrable (fun _ : TorusField N => q) μ := integrable_const _
  calc
    (∫ φ, q + f φ - c φ + e φ ∂μ) =
        (∫ φ, q + f φ - c φ ∂μ) + ∫ φ, e φ ∂μ := integral_add ((hq.add hf).sub hc) he
    _ = ((∫ φ, q + f φ ∂μ) - ∫ φ, c φ ∂μ) + ∫ φ, e φ ∂μ :=
      congrArg (· + ∫ φ, e φ ∂μ) (integral_sub (hq.add hf) hc)
    _ = ((q + ∫ φ, f φ ∂μ) - ∫ φ, c φ ∂μ) + ∫ φ, e φ ∂μ := by
      have hh : (∫ φ, q + f φ ∂μ) = q + ∫ φ, f φ ∂μ :=
        (integral_add hq hf).trans (by rw [integral_const, probReal_univ, one_smul])
      rw [hh]
    _ = _ := by
      change ((q + ∫ φ, f φ ∂μ) - ∫ φ, z * hessian Cov φ x y ∂μ) + ∫ φ, e φ ∂μ = _
      rw [integral_const_mul]
      change z * ((b : ℝ) ^ 2 * refInvDerivT b m N ν t x y) + _ - _ + _ = _
      rw [mul_assoc]
      rfl

end Phi44.Proofs
