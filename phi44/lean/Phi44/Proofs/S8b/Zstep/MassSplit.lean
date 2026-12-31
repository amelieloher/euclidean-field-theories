module

public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S8b.Zstep.FieldDerivative
import Phi44.Proofs.S8b.Zstep.Remainder
import Phi44.Proofs.S8b.Zstep.GaussianMoments

/-! # Subtracting the quadratic bare-mass direction (paper line 2221) -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

private theorem zstep_massKernel_symm {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    (refInvDerivT b m N ν t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  have he : (fun s => (refCov b m N ν s)⁻¹ x y) =ᶠ[nhds t]
      (fun s => (refCov b m N ν s)⁻¹ y x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hc := (referenceMatricesPosDef N).2 b m ν s hν hs
    simpa only [star_trivial] using (hc.2.inv.isHermitian.apply x y).symm
  exact he.deriv_eq.symm

private theorem zstep_quadratic_third_zero {A : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hA : A.IsSymm) (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntry 3 (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))) φ xs = 0 := by
  classical
  let Q : TorusField N → ℝ := fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))
  let v : TorusField N := Pi.single (xs 0) 1
  let ys : Fin 2 → TorusSite N := Fin.tail xs
  have hQ := mix_quadratic_derivatives hA
  have hd := zstep_hasDerivAt_field_entry (k := 2) (H := Q) (hQ.1.1.of_le (by simp)) φ v ys 0
  have hs : (fun u : ℝ => derivEntry 2 Q (φ + u • v) ys) = (fun _ => A (ys 0) (ys 1)) := by
    funext u
    have heq : (![ys 0, ys 1] : Fin 2 → TorusSite N) = ys := by
      funext i
      fin_cases i <;> rfl
    have hh := congrFun (congrFun (hQ.2 (φ + u • v)) (ys 0)) (ys 1)
    change derivEntry 2 Q (φ + u • v) ![ys 0, ys 1] = _ at hh
    rwa [heq] at hh
  rw [hs] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (A (ys 0) (ys 1)))
  simpa only [zero_smul, add_zero, v, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ys, Fin.cons_self_tail] using hz

omit [NeZero b] [NeZero N] in
/-- Evenness in the field passes to the bare derivative from a neighbourhood in
the bare mass. -/
public theorem zstep_bareDeriv_even {H : ℝ → TorusField N → ℝ} {l : ℝ}
    (hH : ∀ᶠ u in nhds l, ∀ φ, H u (-φ) = H u φ) (φ : TorusField N) :
    bareDeriv b m H l (-φ) = bareDeriv b m H l φ := by
  have he : (fun u => H u (-φ)) =ᶠ[nhds l] (fun u => H u φ) :=
    hH.mono fun _ h => h φ
  simp only [bareDeriv, he.deriv_eq]

/-- Subtracting the mass quadratic leaves an even observable with zero
Hessian total and with the radii and strengths needed for the cumulant lemma. -/
public theorem zstep_mass_split
    {r ν t ε V : ℝ} {Hdot : TorusField N → ℝ}
    (hr : 0 < r) (hR : DerivRemainderLE b m N r ν t Hdot ε)
    (he : ∀ φ, Hdot (-φ) = Hdot φ) (hV : ∀ y, refCov b m N ν t y y ≤ V) :
    let F (φ : TorusField N) := Hdot φ - zCirc b m N ν t Hdot * massQuad b m N ν t φ
    let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
    let C := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
    ContDiff ℝ 3 F ∧ (∀ φ, F (-φ) = F φ) ∧
      (∀ x y, Integrable (fun φ => hessian F φ x y) (refLaw b m N ν t)) ∧
      matrixTotal (refAvgHessian b m N ν t F) = 0 ∧
      (∀ x, ∑ y, Real.exp (r * torusDist x y) * |refAvgHessian b m N ν t F x y| ≤ ε) ∧
      DerivBound r 3 F ε ∧ DerivBound r 1 F (2 * W * C * ε) ∧ DerivBound r 2 F (C * ε) := by
  dsimp only
  let μ := refLaw b m N ν t
  let T := refInvDerivT b m N ν t
  let z := zCirc b m N ν t Hdot
  let A := z • T
  let Q : TorusField N → ℝ := fun φ => 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))
  let F : TorusField N → ℝ := fun φ => Hdot φ - z * massQuad b m N ν t φ
  have hQeq (φ : TorusField N) : Q φ = z * massQuad b m N ν t φ := by
    simp only [Q, A, massQuad, T, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hA : A.IsSymm := (zstep_massKernel_symm (b := b) (N := N) (m := m)
    (lt_of_lt_of_le (by norm_num) hR.1.1) hR.2.1).smul z
  have hQ := mix_quadratic_derivatives hA
  have hHQ : F = fun φ => Hdot φ - Q φ := funext fun φ => by rw [hQeq]
  have hQ3 : ContDiff ℝ 3 Q := hQ.1.1.of_le (by simp)
  have hF : ContDiff ℝ 3 F := hHQ ▸ (hR.contDiff b m N).sub hQ3
  have hEven (φ : TorusField N) : F (-φ) = F φ := by
    rw [hHQ]
    simp only [he, Q, Matrix.mulVec_neg, neg_dotProduct_neg]
  have hHess (φ : TorusField N) (x y : TorusSite N) :
      hessian F φ x y = hessian Hdot φ x y - z * T x y := by
    have hh := congrFun (congrFun (hQ.2 φ) x) y
    change derivEntry 2 Q φ ![x, y] = z * T x y at hh
    rw [hHQ]
    change derivEntry 2 (fun φ => Hdot φ - Q φ) φ ![x, y] =
      derivEntry 2 Hdot φ ![x, y] - z * T x y
    have hHd₂ : ContDiff ℝ 2 Hdot := (hR.contDiff b m N).of_le (by norm_num)
    have hQ₂ : ContDiff ℝ 2 Q := hQ3.of_le (by norm_num)
    unfold derivEntry at hh ⊢
    rw [fun_iteratedFDeriv_sub_apply hHd₂.contDiffAt hQ₂.contDiffAt, sub_apply, hh]
  let : IsProbabilityMeasure μ := by
    unfold μ refLaw
    infer_instance
  have hInt (x y : TorusSite N) : Integrable (fun φ => hessian F φ x y) μ := by
    simp_rw [hHess]
    have hi : Integrable (fun φ => hessian Hdot φ x y) μ := hR.2.2.2.2.2.1 x y
    exact hi.sub (integrable_const _)
  have hAvg (x y : TorusSite N) :
      refAvgHessian b m N ν t F x y = refAvgHessian b m N ν t Hdot x y - z * T x y := by
    change (∫ φ, hessian F φ x y ∂μ) = (∫ φ, hessian Hdot φ x y ∂μ) - z * T x y
    simp_rw [hHess]
    have hi : Integrable (fun φ => hessian Hdot φ x y) μ := hR.2.2.2.2.2.1 x y
    rw [integral_sub hi (integrable_const _)]
    simp
  have h3 : DerivBound r 3 F ε := by
    intro φ xs
    rw [hHQ]
    have hz : derivEntry 3 Q φ xs = 0 := zstep_quadratic_third_zero hA φ xs
    have hh := hR.2.2.2.2.2.2.2 φ xs
    unfold derivEntry at hz hh ⊢
    rw [fun_iteratedFDeriv_sub_apply (hR.contDiff b m N).contDiffAt hQ3.contDiffAt,
      sub_apply, hz, sub_zero]
    exact hh
  have hrow (x : TorusSite N) :
      ∑ y, Real.exp (r * torusDist x y) * |refAvgHessian b m N ν t F x y| ≤ ε := by
    simp_rw [hAvg]
    exact hR.2.2.2.2.2.2.1 x
  have htot : matrixTotal (refAvgHessian b m N ν t F) = 0 := by
    unfold matrixTotal
    simp_rw [hAvg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change matrixTotal (refAvgHessian b m N ν t Hdot) - z * matrixTotal T = 0
    rw [show z = matrixTotal (refAvgHessian b m N ν t Hdot) / matrixTotal T from rfl,
      div_mul_cancel₀ _ (ne_of_gt hR.2.2.2.1), sub_self]
  refine ⟨hF, hEven, hInt, htot, hrow, h3, ?_⟩
  apply zstep_lower_jets (μ := μ) hF hEven hr (zstep_remainder_nonneg hR) (by positivity)
    (fun y => ?_) (fun x y => ?_) h3
  · simpa only [one_pow, mul_one, one_mul] using zstep_refLaw_site_exp_abs (q := 1) hR.2.2.1 y (hV y)
  · refine ⟨hInt x y, ?_⟩
    change |refAvgHessian b m N ν t F x y| ≤ _
    have hsingle := Finset.single_le_sum (f := fun u => Real.exp (r * torusDist x u) *
      |refAvgHessian b m N ν t F x u|) (fun u _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
      (Finset.mem_univ y) |>.trans (hrow x)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hsingle)

end Phi44.Proofs
