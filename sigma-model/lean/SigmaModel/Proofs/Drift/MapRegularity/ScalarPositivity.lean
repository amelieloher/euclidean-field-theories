module

public import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import Mathlib.Analysis.Matrix.Order

/-!
# Positive finite covariance for `DriftMapRegularity`

L2309–L2315 and L2341–L2344. A summable even scalar kernel with nonnegative
real symbol has a positive semidefinite fold. The finite average adds a Gram matrix.
The calculation is from the sigma-model repository's
`SigmaModel/Proofs/Drift/MapFolding/FoldedPositivity.lean`, which uses
`SigmaModel/Proofs/Lift/Chart/Fourier.lean`.
-/

public section

open scoped Matrix Kronecker

namespace SigmaModel.DriftMapRegularity

open LiftChartBounds

variable {G : Type} [AddCommGroup G]

private theorem fold_conv_eigen [Fintype G] (T : Periods G) (κ : Lattice → ℝ)
    (hs : Summable fun z => |κ z|) (he : ∀ z, κ (-z) = κ z)
    (χ : AddChar G ℂ) (p : Fin 2 → ℝ)
    (hp : ∀ z, χ (T.proj z) = Bg.latticeWave (ObsEdgeLift.realMomentum p) z) :
    (Matrix.of (fun x y => (foldKernel T.lift T.proj (convKer κ) x y : ℂ))) *ᵥ
      (χ : G → ℂ) = (formSymbol κ p : ℂ) • (χ : G → ℂ) := by
  have hn : Summable (fun z => ‖(κ z : ℂ)‖) := by simpa using hs
  have hw := (Bg.QuotientFourierMultiplier.proof Lattice G T.proj
    (fun z => (κ z : ℂ)) χ hn).2.2
  funext x
  simp_rw [hp] at hw
  rw [show (∑' z, (κ z : ℂ) * Bg.latticeWave (ObsEdgeLift.realMomentum p) z) =
    (formSymbol κ p : ℂ) from ObsEdgeLift.waveSymbol_real he hs p] at hw
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  apply Finset.sum_congr rfl
  intro y _
  rw [fold_conv_displacement, Complex.ofReal_tsum]

private theorem char_dot [Fintype G] (χ ψ : AddChar G ℂ) :
    star (χ : G → ℂ) ⬝ᵥ (ψ : G → ℂ) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  have h := AddChar.wInner_cWeight_eq_boole χ ψ
  have he : RCLike.wInner (𝕜 := ℂ) RCLike.cWeight (χ : G → ℂ) (ψ : G → ℂ) =
      (Fintype.card G : ℂ)⁻¹ * (star (χ : G → ℂ) ⬝ᵥ (ψ : G → ℂ)) := by
    rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
    simp [RCLike.inner_apply, dotProduct, mul_comm]
  rw [he] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_eq_div, div_eq_iff hc] at h
  simpa only [ite_mul, one_mul, zero_mul] using h

private theorem char_quad_nonneg [Fintype G] (M : Matrix G G ℂ) (lam : AddChar G ℂ → ℝ)
    (hm : ∀ χ : AddChar G ℂ, M *ᵥ (χ : G → ℂ) = (lam χ : ℂ) • (χ : G → ℂ))
    (hlam : ∀ χ, 0 ≤ lam χ) (v : G → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  classical
  let B := AddChar.complexBasis G
  let a (χ : AddChar G ℂ) := B.repr v χ
  have hv : (∑ χ : AddChar G ℂ, a χ • (χ : G → ℂ)) = v := by
    simpa only [a, B, AddChar.complexBasis_apply] using B.sum_repr v
  rw [← hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hm, smul_smul, star_sum, star_smul,
    sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, char_dot]
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun χ _ => ?_
  rw [show a χ * (lam χ : ℂ) * (star (a χ) * (Fintype.card G : ℂ)) =
      (a χ * star (a χ)) * (lam χ : ℂ) * (Fintype.card G : ℂ) by ring,
    Complex.star_def, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hlam χ)) (Nat.cast_nonneg _)

theorem positive_conv_fold [Fintype G] (T : Periods G)
    {κ : Lattice → ℝ} (hs : Summable fun z => |κ z|) (he : ∀ z, κ (-z) = κ z)
    (hl : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) :
    (Matrix.of (foldKernel T.lift T.proj (convKer κ))).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · ext i j
    exact fold_conv_symmetric T he j i
  intro v
  have hex (χ : AddChar G ℂ) := Bg.QuotientMomentum.proof G T.proj χ
  let p (χ : AddChar G ℂ) := (hex χ).choose
  let K : Matrix G G ℂ := Matrix.of fun x y => (foldKernel T.lift T.proj (convKer κ) x y : ℂ)
  let lam (χ : AddChar G ℂ) := formSymbol κ (p χ)
  have hm (χ : AddChar G ℂ) : K *ᵥ (χ : G → ℂ) = (lam χ : ℂ) • (χ : G → ℂ) :=
    fold_conv_eigen T κ hs he χ (p χ) (hex χ).choose_spec.2
  have hlam (χ : AddChar G ℂ) : 0 ≤ lam χ := by
    apply hl (p χ) fun i => abs_le.mpr ?_
    exact ⟨((hex χ).choose_spec.1 i).1.le, ((hex χ).choose_spec.1 i).2⟩
  let vC (x : G) := (v x : ℂ)
  have hquad :
      (star vC ⬝ᵥ (K *ᵥ vC)) =
        (↑(v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer κ)) *ᵥ v)) : ℂ) := by
    simp only [K, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, vC,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  have hh := char_quad_nonneg K lam hm hlam vC
  rw [hquad, Complex.ofReal_re] at hh
  simpa only [star_trivial] using hh

theorem positive_covariance_fold [Fintype G] [DecidableEq G]
    {Y : Type} [Fintype Y] (P : Periods G) (Q : Matrix Y G ℝ)
    {κ : Lattice → ℝ} (hs : Summable fun z => |κ z|) (he : ∀ z, κ (-z) = κ z)
    (hl : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) :
    ((Matrix.of (foldKernel P.lift P.proj (convKer κ)) + Qᵀ * Q)⁻¹).PosSemidef := by
  have hQ : (Qᵀ * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Q
  exact ((positive_conv_fold P hs he hl).add hQ).inv

theorem positive_covariance_colors {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    (C : Matrix X X ℝ) (hC : C.PosSemidef) :
    (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0)).PosSemidef := by
  have he : Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0) =
      C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext x y
    by_cases h : x.2 = y.2 <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  rw [he]
  exact hC.kronecker Matrix.PosSemidef.one

end SigmaModel.DriftMapRegularity

