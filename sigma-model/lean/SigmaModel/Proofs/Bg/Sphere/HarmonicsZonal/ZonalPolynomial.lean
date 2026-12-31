module

public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.TensorForm
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.DiagonalDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Homogeneous polynomials for HarmonicZonal

The diagonal determines a symmetric form. The tangent Laplacian of the radial monomial
has positive coefficient in positive even degree, as used in the recurrence at L3383.
-/

public section

namespace SigmaModel.Bg.HarmonicsZonal

open Function Finset Filter
open scoped RealInnerProductSpace Topology

theorem tensorForm_diag_ext {n l : ℕ} {T : SpinTensor n l} (hT : IsSymmetricTraceless T)
    (h : ∀ x : Amb n, tensorForm T (fun _ => x) = 0) : T = 0 := by
  classical
  let _ : DecidableEq (Fin l) := fun a b => Classical.propDecidable (a = b)
  let A := tensorForm T
  let L := ContinuousLinearMap.pi (fun _ : Fin l => ContinuousLinearMap.id ℝ (Amb n))
  have hL : (⇑A ∘ ⇑L) = (fun _ => 0) := funext h
  have hD := L.iteratedFDeriv_comp_right A.contDiff (0 : Amb n) (i := l) le_rfl
  rw [hL, map_zero, A.iteratedFDeriv_eq] at hD
  have hzero : iteratedFDeriv ℝ l (fun _ : Amb n => (0 : ℝ)) 0 = 0 := by
    cases l with
    | zero => ext m; simp
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb n) (Nat.succ_ne_zero l) (0 : ℝ)]
      rfl
  rw [hzero] at hD
  have hval (v : Fin l → Amb n) : A v = 0 := by
    have hv := (DFunLike.congr_fun hD v).symm
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, zero_apply,
      ContinuousMultilinearMap.iteratedFDeriv, _root_.sum_apply,
      ContinuousMultilinearMap.iteratedFDerivComponent_apply] at hv
    have ht (b : Fin l ↪ Fin l) :
        A (fun j => if h : j ∈ Set.range b then L (v (b.toEquivRange.symm ⟨j, h⟩)) j else 0) =
          A v := by
      let σ := Equiv.ofBijective b
        ((Fintype.bijective_iff_injective_and_card b).2 ⟨b.injective, rfl⟩)
      have hσ : (fun j => if h : j ∈ Set.range b
          then L (v (b.toEquivRange.symm ⟨j, h⟩)) j else 0) = v ∘ σ.symm := by
        funext j
        obtain ⟨i, rfl⟩ := σ.surjective j
        have hi : σ i = b i := rfl
        simp [hi, L, show σ.symm (b i) = i by simp [← hi]]
      rw [hσ, tensorForm_symm hT]
    change (∑ b : Fin l ↪ Fin l, A (fun j => if h : j ∈ Set.range b then
      L (v (b.toEquivRange.symm ⟨j, h⟩)) j else 0)) = 0 at hv
    simp only [ht, sum_const, card_univ, nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by
      have : Nonempty (Fin l ↪ Fin l) := ⟨Function.Embedding.refl _⟩
      exact_mod_cast Fintype.card_ne_zero)
  ext i
  simpa only [A, tensorForm_axis, WithLp.ofLp_zero, Pi.zero_apply] using
    hval (fun a => EuclideanSpace.single (i a) 1)

/-- The second line derivative of a positive even power of the radius at a unit vector. -/
theorem radial_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x w : E) (hx : ‖x‖ = 1) (m : ℕ) :
    deriv (deriv (fun t : ℝ => ‖x + t • w‖ ^ (2 * (m + 1)))) 0 =
      (m + 1 : ℝ) * (2 * ‖w‖ ^ 2 + (m : ℝ) * (2 * ⟪x, w⟫) ^ 2) := by
  let a := 2 * ⟪x, w⟫
  let b := ‖w‖ ^ 2
  let p (t : ℝ) := 1 + a * t + b * t ^ 2
  have hp (t : ℝ) : HasDerivAt p (a + b * (2 * t)) t := by
    change HasDerivAt ((fun z => 1 + a * z) + fun z => b * z ^ 2) _ t
    simpa using (((hasDerivAt_id t).const_mul a).const_add 1).add
      (((hasDerivAt_id t).pow 2).const_mul b)
  have hp' (t : ℝ) : HasDerivAt (fun t => a + b * (2 * t)) (b * 2) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).const_mul b).const_add a
  have heq : (fun t : ℝ => ‖x + t • w‖ ^ (2 * (m + 1))) = fun t => p t ^ (m + 1) := by
    funext t
    rw [pow_mul, norm_add_sq_real, hx, norm_smul, real_inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, p, a, b]
    ring
  have hfirst : deriv (fun t => p t ^ (m + 1)) =
      fun t => (m + 1 : ℝ) * p t ^ m * (a + b * (2 * t)) := by
    funext t
    change deriv (p ^ (m + 1)) t = _
    simpa using ((hp t).pow (m + 1)).deriv
  rw [heq, hfirst]
  have hsecond := (((hp 0).pow m).const_mul (m + 1 : ℝ)).mul (hp' 0)
  convert hsecond.deriv using 1
  simp [p]
  ring

end SigmaModel.Bg.HarmonicsZonal
