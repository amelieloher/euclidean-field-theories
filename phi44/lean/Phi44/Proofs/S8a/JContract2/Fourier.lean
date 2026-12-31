module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Defs.S8a.Symbols
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Proofs.S7.Ref.ProfileFourier
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth

/-!
# The Fourier symbol of the two-index contraction

The two block waves and the covariance eigenvalues give the alias formula
in paper line 1987.
-/

open Matrix Complex Finset
open scoped Matrix

namespace Phi44.Proofs.JContract2

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem adjoint_wave (h : BlockAverage.adjointPlaneWave.Stmt)
    (ho : Odd b) (j : TorusSite N) :
    (blockAvg b N)ᵀ.map ofRealHom *ᵥ formWave j =
      ((b : ℂ)^3)⁻¹ • ∑ k : Fin 4 → Fin b,
        (aliasF b (torusMomentum j) k : ℂ) • formWave (profileAliasIndex b N (j, k)) := by
  funext x
  simpa only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    formWave, wavePhase, profileAliasIndex_val, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ofReal_inv, ofReal_pow, ofReal_natCast, Nat.cast_mul] using h b N ho j x

private theorem forward_wave (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (ho : Odd b) (j : TorusSite N) (k : Fin 4 → Fin b) :
    (blockAvg b N).map ofRealHom *ᵥ formWave (profileAliasIndex b N (j, k)) =
      ((b : ℂ) * aliasF b (torusMomentum j) k) • formWave j := by
  funext y
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    formWave, wavePhase, profileAliasIndex_val, Pi.smul_apply, smul_eq_mul,
    ofReal_mul, ofReal_natCast, Nat.cast_mul] using
    gaussianReferencePlaneWave_of h6 h7 b ho N j k y

private theorem inv_wave (h2 : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (j : TorusSite N) :
    ((refCov b m N ν t)⁻¹).map ofRealHom *ᵥ formWave j =
      (((refSymbol b m ν t (torusMomentum j))⁻¹ : ℝ) : ℂ) • formWave j := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hA := (isUnit_iff_isUnit_det _).mp ((referenceMatricesPosDef N).2 b m ν t hν' ht).2.isUnit
  have hC := (refZ4_cov_pos (b := b) m hν'.le ht (torusMomentum j)).ne'
  exact funext (inv_formWave _ hA _ _ hC (h2 b hb ho N hN m ν hν t ht j))

/-- The factor, apart from the normalization of the torus Fourier basis,
by which the transpose of the one-step link sends a fine wave to its coarse wave. -/
@[expose] public noncomputable def linkAmplitude (b : ℕ) [NeZero b]
    (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) : ℝ :=
  (b : ℝ) * aliasF b q k *
    refSymbol b m ν t (aliasMomentum b q k) *
    (refSymbol b (m + 1) ν ((b : ℝ)^2 * t) q)⁻¹

/-- The transpose link maps each fine plane wave to the corresponding coarse wave. -/
private theorem transpose_link_wave (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (j : TorusSite N) (k : Fin 4 → Fin b) :
    (refJ b m N ν t)ᵀ.map ofRealHom *ᵥ formWave (profileAliasIndex b N (j, k)) =
      (linkAmplitude b m ν t (torusMomentum j) k : ℂ) • formWave j := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have ht' : 0 < (b : ℝ)^2 * t := by positivity
  have hsym (n : ℕ) [NeZero n] (i : ℕ) {u : ℝ} (hu : 0 < u) :
      (refCov b i n ν u)ᵀ = refCov b i n ν u := by
    exact ((referenceMatricesPosDef n).2 b i ν u hν' hu).2.isHermitian
  rw [(h4 b ho N m ν t hν' ht).2.2, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hsym N _ ht', hsym (b * N) _ ht,
    Matrix.map_mul (f := ofRealHom), Matrix.map_mul (f := ofRealHom), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have hw : (refCov b m (b * N) ν t).map ofRealHom *ᵥ formWave (profileAliasIndex b N (j, k)) =
      (refSymbol b m ν t (aliasMomentum b (torusMomentum j) k) : ℂ) •
        formWave (profileAliasIndex b N (j, k)) := by
    rw [← profileAliasIndex_momentum]
    exact funext (h2 b hb ho (b * N) (hN.mul_left b) m ν hν t ht _)
  rw [hw, Matrix.mulVec_smul, forward_wave h6 h7 ho, Matrix.mulVec_smul, Matrix.mulVec_smul,
    inv_wave h2 hb ho hN (m + 1) hν ht']
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, linkAmplitude, ofReal_mul, ofReal_inv, ofReal_natCast]
  ring

private theorem link_wave (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (j : TorusSite N) :
    (refJ b m N ν t).map ofRealHom *ᵥ formWave j =
      ((b : ℂ)^4)⁻¹ • ∑ k : Fin 4 → Fin b,
        (linkAmplitude b m ν t (torusMomentum j) k : ℂ) • formWave (profileAliasIndex b N (j, k)) := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have ht' : 0 < (b : ℝ)^2 * t := by positivity
  rw [(h4 b ho N m ν t hν' ht).2.2, Matrix.map_mul (f := ofRealHom),
    Matrix.map_mul (f := ofRealHom), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    inv_wave h2 hb ho hN (m + 1) hν ht', Matrix.mulVec_smul, adjoint_wave h7 ho]
  have hw (k : Fin 4 → Fin b) :
      (refCov b m (b * N) ν t).map ofRealHom *ᵥ formWave (profileAliasIndex b N (j, k)) =
        (refSymbol b m ν t (aliasMomentum b (torusMomentum j) k) : ℂ) •
          formWave (profileAliasIndex b N (j, k)) := by
    rw [← profileAliasIndex_momentum]
    exact funext (h2 b hb ho (b * N) (hN.mul_left b) m ν hν t ht _)
  have hb₀ : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  funext x
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, hw, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    linkAmplitude, ofReal_mul, ofReal_inv, ofReal_natCast, Finset.mul_sum]
  exact sum_congr rfl fun k _ => by field_simp

/-- The eigenvalue in line 1987, written using the link amplitudes. -/
public theorem contraction_wave (h2 : GaussianReference.alias.Stmt) (h4 : ReferenceChain.Stmt)
    (h6 : TorusFourier.Stmt) (h7 : BlockAverage.adjointPlaneWave.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (f : TorusSite (b * N) → ℂ)
    (hF : ∀ i, F.map ofRealHom *ᵥ formWave i = f i • formWave i)
    (j : TorusSite N) :
    let J := refJ b m N ν t
    ((Jᵀ * F * J).map ofRealHom) *ᵥ formWave j =
      (((b : ℂ)^4)⁻¹ * ∑ k : Fin 4 → Fin b,
        (linkAmplitude b m ν t (torusMomentum j) k : ℂ)^2 * f (profileAliasIndex b N (j, k))) •
        formWave j := by
  dsimp only
  rw [Matrix.map_mul (f := ofRealHom), Matrix.map_mul (f := ofRealHom),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, link_wave h2 h4 h7 hb ho hN m hν ht]
  funext x
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, hF,
    transpose_link_wave h2 h4 h6 h7 hb ho hN m hν ht, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Phi44.Proofs.JContract2
