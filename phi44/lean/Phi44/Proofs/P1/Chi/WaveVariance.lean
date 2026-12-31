module

public import Phi44.Proofs.S1011.Cov.AliasSymbol
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage

/-! The stopped observation variances (paper lines 2614–2620 and 2987).
Adapted from `Phi44/Proofs/S8b/Exports/ChainVariance.lean`. -/

namespace Phi44.Proofs

open Matrix Complex MeasureTheory
open scoped Matrix

private theorem cadd {X Y : Type*} (A B : Matrix X Y ℝ) :
    covariance_complexMatrix (A + B) = covariance_complexMatrix A + covariance_complexMatrix B := by
  ext i j
  exact ofReal_add _ _

private theorem csmul {X Y : Type*} (t : ℝ) (A : Matrix X Y ℝ) :
    covariance_complexMatrix (t • A) = (t : ℂ) • covariance_complexMatrix A := by
  ext i j
  exact ofReal_mul _ _

private theorem cone {X : Type*} [DecidableEq X] :
    covariance_complexMatrix (1 : Matrix X X ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [covariance_complexMatrix, Matrix.one_apply, h]

private theorem tau_succ (b m : ℕ) : tau b (m + 1) = ((b : ℝ) ^ 2)⁻¹ * tau b m + 1 := by
  simp only [tau, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum]

private theorem chi_chain_moments (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (m : ℕ) (hm : m ≤ M)
    (hI : ∀ l ≤ m, ∀ x : TorusSite (levelSide Q b M l),
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g l))
    (hspin : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g)) :
    let T := covariance_blockProduct b Q M m hm
    let B := smoothing (levelSide Q b M 0)
    covariance_secondMoments (levelLaw b Q M mass g m) =
      T * (B * covariance_secondMoments (spinLaw b Q M mass g) * Bᵀ + (64 : ℝ)⁻¹ • B) * Tᵀ +
        tau b m • 1 := by
  induction m with
  | zero =>
    simp only [covariance_blockProduct, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
    exact covariance_level_zero_moments h hg hspin
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let e := siteCast (levelSide_succ Q b M m hm).symm
    let A := blockAvg b N
    let P := covariance_blockProduct b Q M m (Nat.le_of_succ_le hm)
    let B := smoothing (levelSide Q b M 0)
    let S := B * covariance_secondMoments (spinLaw b Q M mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    change covariance_secondMoments (levelLaw b Q M mass g (m + 1)) =
      (A * P.submatrix e id) * S * (A * P.submatrix e id)ᵀ + tau b (m + 1) • 1
    have hprev : covariance_secondMoments (levelLaw b Q M mass g m) =
        P * S * Pᵀ + tau b m • 1 := ih (Nat.le_of_succ_le hm)
        (fun l hl => hI l (hl.trans (Nat.le_succ m)))
    have hnext : covariance_secondMoments (levelLaw b Q M mass g (m + 1)) =
        A * (covariance_secondMoments (levelLaw b Q M mass g m)).submatrix e e * Aᵀ + 1 :=
      covariance_level_succ_moments h hg hm (hI m (Nat.le_succ m))
    have hdet : (P * S * Pᵀ).submatrix e e = P.submatrix e id * S * (P.submatrix e id)ᵀ := by
      rw [Matrix.transpose_submatrix]
      change _ = (P.submatrix e (Equiv.refl _) * S.submatrix (Equiv.refl _) (Equiv.refl _)) *
        Pᵀ.submatrix (Equiv.refl _) e
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hnext, hprev]
    change A * ((P * S * Pᵀ).submatrix e e +
        tau b m • (1 : Matrix (TorusSite (levelSide Q b M m)) _ ℝ).submatrix e e) * Aᵀ + 1 = _
    rw [Matrix.submatrix_one_equiv, hdet, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      add_assoc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      show A * Aᵀ = ((b : ℝ) ^ 2)⁻¹ • 1 from blockAvgMulTranspose b ho N, smul_smul, tau_succ]
    simp only [Matrix.mul_assoc, add_smul, one_smul, mul_comm (tau b m)]

private theorem cast_spin_moments {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    (mass g : ℝ) :
    let B := smoothing L
    let B' := smoothing L'
    let C := B * covariance_secondMoments (torusGibbs L mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    let C' := B' * covariance_secondMoments (torusGibbs L' mass g) * B'ᵀ + (64 : ℝ)⁻¹ • B'
    C.submatrix (siteCast h.symm) (siteCast h.symm) = C' := by
  subst L'
  rfl

private theorem cast_integrable_spin_products {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    {mass g : ℝ}
    (hI : ∀ x y : TorusSite L, Integrable (fun φ => φ x * φ y) (torusGibbs L mass g)) :
    ∀ x y : TorusSite L', Integrable (fun φ => φ x * φ y) (torusGibbs L' mass g) := by
  subst L'
  exact hI

/-- The variance formula at paper line 2619, using only the second moments
through the observation level in question. -/
public theorem chi_chain_wave_variance (h : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (m : ℕ) (hm : m ≤ M)
    (hl : ∀ l ≤ m, ∀ x : TorusSite (levelSide Q b M l),
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g l))
    (hspin : ∀ x : TorusSite (levelSide Q b M 0),
      MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g))
    (j : TorusSite (levelSide Q b M m)) :
    let N := levelSide Q b M m
    let s := b ^ m
    let q := torusMomentum j
    let G (k : Fin 4 → Fin s) :=
      ∫ φ, ‖wave (covariance_aliasIndex j k) φ‖ ^ 2 ∂torusGibbs (s * N) mass g
    let Bhat (k : Fin 4 → Fin s) := 1 - omegaSymbol (torusMomentum (covariance_aliasIndex j k)) / 64
    (∫ φ, ‖wave j φ‖ ^ 2 ∂levelLaw b Q M mass g m) =
      tau b m + (s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 * (Bhat k ^ 2 * G k + Bhat k / 64) := by
  classical
  intro N s q G Bhat
  have hI : ∀ x y : TorusSite (s * N),
      Integrable (fun φ => φ x * φ y) (torusGibbs (s * N) mass g) :=
    cast_integrable_spin_products (covariance_levelSide_split b Q M m hm)
      (fun x y => (hspin x).integrable_mul (hspin y))
  let B := smoothing (s * N)
  let S := B * covariance_secondMoments (torusGibbs (s * N) mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
  let A := blockAvg s N
  let eig (l : TorusSite (s * N)) :=
    let u := 1 - omegaSymbol (torusMomentum l) / 64
    u ^ 2 * (∫ φ, ‖wave l φ‖ ^ 2 ∂torusGibbs (s * N) mass g) + u / 64
  have heig (l : TorusSite (s * N)) : covariance_complexMatrix S *ᵥ covariance_planeWave l =
      (eig l : ℂ) • covariance_planeWave l := covariance_first_symbol mass g hI l
  let e := siteCast (covariance_levelSide_split b Q M m hm)
  have hc : covariance_secondMoments (levelLaw b Q M mass g m) =
      A * S * Aᵀ + tau b m • 1 := by
    have hh := chi_chain_moments h hg ho m hm hl hspin
    dsimp only at hh
    rw [covariance_blockProduct_eq b Q M ho m hm] at hh
    let B₀ := smoothing (levelSide Q b M 0)
    let S₀ := B₀ * covariance_secondMoments (torusGibbs (levelSide Q b M 0) mass g) * B₀ᵀ +
      (64 : ℝ)⁻¹ • B₀
    change covariance_secondMoments (levelLaw b Q M mass g m) =
      A.submatrix id e * S₀ * (A.submatrix id e)ᵀ + tau b m • 1 at hh
    rw [hh]
    congr 1
    have hS : S₀.submatrix e.symm e.symm = S := by
      exact cast_spin_moments (covariance_levelSide_split b Q M m hm) mass g
    rw [Matrix.transpose_submatrix]
    have hleft : A.submatrix id e * S₀ = (A * S).submatrix id e := by
      rw [← hS, ← Matrix.submatrix_mul_equiv A _ id e e, Matrix.submatrix_submatrix]
      have hcom : (e.symm : TorusSite (s * N) → TorusSite (levelSide Q b M 0)) ∘ e = id :=
        funext e.symm_apply_apply
      rw [hcom]
      rfl
    rw [hleft, Matrix.submatrix_mul_equiv _ _ id e id]
    rfl
  apply covariance_wave_variance_of_eigenvalue (fun x y => (hl m le_rfl x).integrable_mul (hl m le_rfl y))
  rw [hc, cadd, csmul, cone, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    covariance_block_symbol hp ho.pow j S eig heig]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_pow,
    ofReal_inv, ofReal_natCast, ofReal_sum, eig, Bhat, G]
  ring

end Phi44.Proofs
