module

public import Phi44.Proofs.S1011.Cov.BlockWave
public import Phi44.Proofs.S1011.Cov.BlockProduct
public import Phi44.Proofs.S1011.Cov.MomentSymbol
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! Aliasing of the covariance symbol of a linear observation, as in paper lines 3065–3070. -/

namespace Phi44.Proofs

open Matrix Complex MeasureTheory
open scoped Matrix

private theorem ofRealHom_coe (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl

private theorem cmul {X Y Z : Type*} [Fintype Y] (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) :
    covariance_complexMatrix (A * B) = covariance_complexMatrix A * covariance_complexMatrix B :=
  Matrix.map_mul (f := Complex.ofRealHom)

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

/-- The covariance symbol after one block average of arbitrary odd block side. -/
public theorem covariance_block_symbol (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N)
    (C : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ) (eig : TorusSite (s * N) → ℝ)
    (hC : ∀ l, covariance_complexMatrix C *ᵥ covariance_planeWave l =
      (eig l : ℂ) • covariance_planeWave l) :
    covariance_complexMatrix (blockAvg s N * C * (blockAvg s N)ᵀ) *ᵥ covariance_planeWave j =
      ((s : ℂ)⁻¹ ^ 2 * ∑ k : Fin 4 → Fin s,
        (aliasF s (torusMomentum j) k : ℂ) ^ 2 * eig (covariance_aliasIndex j k)) • covariance_planeWave j := by
  classical
  let A := blockAvg s N
  let f (k : Fin 4 → Fin s) : ℂ := aliasF s (torusMomentum j) k
  let v (k : Fin 4 → Fin s) := covariance_planeWave (covariance_aliasIndex j k)
  let w := covariance_planeWave j
  have ha : covariance_complexMatrix Aᵀ *ᵥ w =
      ((s : ℂ) ^ 3)⁻¹ • ∑ k, f k • v k := by
    funext x
    simpa only [covariance_complexMatrix, A, Matrix.map_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, w, v, f, covariance_planeWave, wavePhase, covariance_aliasIndex_val, Nat.cast_mul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ofRealHom_coe, ofReal_inv, ofReal_pow,
      ofReal_natCast] using blockAverageAdjointPlaneWave s N hs j x
  have hd (k : Fin 4 → Fin s) : covariance_complexMatrix A *ᵥ v k =
      ((s : ℂ) * f k) • w := by
    funext y
    simpa only [covariance_complexMatrix, A, Matrix.map_apply, Matrix.mulVec, dotProduct, w, v, f,
      covariance_planeWave, wavePhase, covariance_aliasIndex_val, Nat.cast_mul, Pi.smul_apply,
      smul_eq_mul, ofRealHom_coe, ofReal_mul, ofReal_natCast] using hp s hs N j k y
  change covariance_complexMatrix (A * C * Aᵀ) *ᵥ w = _
  rw [cmul, cmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, v, hC, hd, smul_smul]
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  change ((s : ℂ) ^ 3)⁻¹ * (_ * w y) = _
  rw [mul_assoc]
  -- Cancel the block normalization within each alias.
  field_simp
  ring

/-- Smoothing the input spins multiplies their variance by `B̂²`, while
the centered first noise adds `B̂/64`. -/
public theorem covariance_first_symbol {N : ℕ} [NeZero N] (mass g : ℝ)
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) (torusGibbs N mass g))
    (j : TorusSite N) :
    let B := smoothing N
    let Bhat := 1 - omegaSymbol (torusMomentum j) / 64
    covariance_complexMatrix
      (B * covariance_secondMoments (torusGibbs N mass g) * Bᵀ + (64 : ℝ)⁻¹ • B) *ᵥ
        covariance_planeWave j =
      ((Bhat ^ 2 * (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) + Bhat / 64 : ℝ) : ℂ) •
        covariance_planeWave j := by
  intro B Bhat
  have hB : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (referenceMatricesPosDef N).1.isHermitian.eq
  have hw : covariance_complexMatrix B *ᵥ covariance_planeWave j =
      (Bhat : ℂ) • covariance_planeWave j := covariance_smoothing_planeWave j
  rw [hB, cadd, csmul, cmul, cmul, Matrix.add_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul,
    covariance_spin_eigenvalue mass g hI j]
  simp only [Matrix.mulVec_smul, hw]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_div,
    ofReal_pow, ofReal_inv, ofReal_ofNat]
  ring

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

/-- The finite-torus wave-variance identity `e.Ysym` at paper line 3068.
The fine torus is written with side `b^m N`, equal to the side at level zero. -/
public theorem covariance_level_symbol (h : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) (j : TorusSite (levelSide Q b M m)) :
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
  obtain ⟨hl, hspin⟩ := covariance_subGaussian_L2 hmom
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
    have hh := covariance_chain_moments h hg ho hl hspin m hm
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
  apply covariance_wave_variance_of_eigenvalue (fun x y => (hl m hm x).integrable_mul (hl m hm y))
  rw [hc, cadd, csmul, cone, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    covariance_block_symbol hp ho.pow j S eig heig]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_pow,
    ofReal_inv, ofReal_natCast, ofReal_sum, eig, Bhat, G]
  ring

end Phi44.Proofs
