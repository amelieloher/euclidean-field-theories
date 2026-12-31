module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Phi44.Proofs.S7.Ref.Form

/-! The bare wave generator of Proposition 8.22, paper line 2652. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ContDiff

variable {L : ℕ} [NeZero L]

private abbrev exports_evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev exports_bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  exports_evalSite (i + unitSite k) - exports_evalSite i

private noncomputable def exports_linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, exports_bond x k (Pi.single i 1) • exports_bond x k) + mass • exports_evalSite i

private theorem exports_partialEnergy (mass g : ℝ) (i : TorusSite L) (z : TorusField L) :
    sitePartial i (gibbsEnergy L mass g) z = exports_linearDrift mass i z + g * z i ^ 3 := by
  classical
  have hb (x : TorusSite L) (k : Fin 4) :=
    ((exports_bond x k).hasFDerivAt (x := z)).pow 2
  have hd (x : TorusSite L) :=
    (((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hb x k).const_mul (1 / 2 : ℝ)).add
      (((exports_evalSite x).hasFDerivAt (x := z)).pow 2 |>.const_mul (mass / 2))).add
      (((exports_evalSite x).hasFDerivAt (x := z)).pow 4 |>.const_mul (g / 4))
  have hf := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x).fderiv
  unfold sitePartial
  rw [show fderiv ℝ (gibbsEnergy L mass g) z = _ from hf]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, exports_linearDrift,
    show ∀ (x : TorusSite L) (z : TorusField L), exports_evalSite x z = z x from fun _ _ => rfl,
    Pi.single_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  have hquad (x : TorusSite L) :
      1 / 2 * ∑ k : Fin 4, (2 * exports_bond x k z) * exports_bond x k (Pi.single i 1) =
        ∑ k : Fin 4, exports_bond x k (Pi.single i 1) * exports_bond x k z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hquad, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem exports_linearDrift_eq (mass : ℝ) (i : TorusSite L) (z : TorusField L) :
    exports_linearDrift mass i z = -(laplacian L *ᵥ z) i + mass * z i := by
  classical
  rw [laplacian_mulVec_apply, exports_linearDrift]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [exports_bond, _root_.sub_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have he (x : TorusSite L) : x + unitSite k = i ↔ x = i - unitSite k :=
    eq_sub_iff_add_eq.symm
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_add_cancel]
  ring


omit [NeZero L] in
private theorem exports_spin_laplacian_symm (i j : TorusSite L) :
    laplacian L i j = laplacian L j i := by
  simp only [laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (j = i + unitSite k) ↔ (i = j - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (j = i - unitSite k) ↔ (i = j + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := j)]

/-- The nonlinearity of the bare generator is exactly the cubic force. -/
public theorem exports_spin_generator (mass g : ℝ) (p : TorusSite L) (φ : TorusField L) :
    generator (gibbsEnergy L mass g) (wave p) φ =
      -((omegaSymbol (torusMomentum p) + mass : ℝ) : ℂ) * wave p φ -
        (g : ℂ) * wave p (fun x => φ x ^ 3) := by
  have hrow (x : TorusSite L) : ∑ y, (laplacian L x y : ℂ) * waveCoeff p y =
      -((omegaSymbol (torusMomentum p) : ℝ) : ℂ) * waveCoeff p x := by
    have hh := laplacian_formWave p x
    simp only [waveCoeff, ← mul_left_comm ((L : ℂ) ^ 2)⁻¹, ← Finset.mul_sum]
    change ((L : ℂ) ^ 2)⁻¹ * (∑ y, (laplacian L x y : ℂ) * formWave p y) =
      ((L : ℂ) ^ 2)⁻¹ * (-(omegaSymbol (torusMomentum p) : ℂ) * formWave p x)
    rw [hh]
  have hlap : wave p (laplacian L *ᵥ φ) = -(omegaSymbol (torusMomentum p) : ℂ) * wave p φ := by
    simp only [wave, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he (y : TorusSite L) : waveCoeff p y * ((laplacian L y x : ℂ) * (φ x : ℂ)) =
        ((laplacian L x y : ℂ) * waveCoeff p y) * (φ x : ℂ) := by
      rw [exports_spin_laplacian_symm y x]
      ring
    simp_rw [he, ← Finset.sum_mul, hrow]
    ring
  rw [exports_generator_wave]
  simp only [exports_partialEnergy, exports_linearDrift_eq, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_pow, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hw (ψ : TorusField L) : (∑ x, (ψ x : ℂ) * waveCoeff p x) = wave p ψ :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_assoc, ← Finset.mul_sum, hw, ← Complex.ofReal_pow, hlap]
  ring

end Phi44.Proofs
