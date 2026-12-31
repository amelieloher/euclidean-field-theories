module

public import Phi44.Proofs.S1011.Cov.AliasSymbol

/-! The covariance eigenvector of a level law, used at paper lines 3314
and 3330. The moment matrix is first expressed on the split fine torus. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex

private theorem cast_moments {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    (mass g : ℝ) :
    let B := smoothing L
    let B' := smoothing L'
    let C := B * covariance_secondMoments (torusGibbs L mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    let C' := B' * covariance_secondMoments (torusGibbs L' mass g) * B'ᵀ + (64 : ℝ)⁻¹ • B'
    C.submatrix (siteCast h.symm) (siteCast h.symm) = C' := by
  subst L'
  rfl

private theorem cast_integrable_products {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    {mass g : ℝ}
    (hI : ∀ x y : TorusSite L, Integrable (fun φ => φ x * φ y) (torusGibbs L mass g)) :
    ∀ x y : TorusSite L', Integrable (fun φ => φ x * φ y) (torusGibbs L' mass g) := by
  subst L'
  exact hI

private theorem split_level_moments (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) :
    let N := levelSide Q b M m
    let s := b ^ m
    let B := smoothing (s * N)
    let S := B * covariance_secondMoments (torusGibbs (s * N) mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    let A := blockAvg s N
    covariance_secondMoments (levelLaw b Q M mass g m) = A * S * Aᵀ + tau b m • 1 := by
  intro N s B S A
  obtain ⟨hl, hspin⟩ := covariance_subGaussian_L2 hmom
  have hh := covariance_chain_moments h hg ho hl hspin m hm
  dsimp only at hh
  rw [covariance_blockProduct_eq b Q M ho m hm] at hh
  let e := siteCast (covariance_levelSide_split b Q M m hm)
  let B₀ := smoothing (levelSide Q b M 0)
  let S₀ := B₀ * covariance_secondMoments (torusGibbs (levelSide Q b M 0) mass g) * B₀ᵀ +
    (64 : ℝ)⁻¹ • B₀
  change covariance_secondMoments (levelLaw b Q M mass g m) =
    A.submatrix id e * S₀ * (A.submatrix id e)ᵀ + tau b m • 1 at hh
  rw [hh]
  congr 1
  have hS : S₀.submatrix e.symm e.symm = S :=
    cast_moments (covariance_levelSide_split b Q M m hm) mass g
  rw [Matrix.transpose_submatrix]
  have hleft : A.submatrix id e * S₀ = (A * S).submatrix id e := by
    rw [← hS, ← Matrix.submatrix_mul_equiv A _ id e e, Matrix.submatrix_submatrix]
    have hcom : (e.symm : TorusSite (s * N) → TorusSite (levelSide Q b M 0)) ∘ e = id :=
      funext e.symm_apply_apply
    rw [hcom]
    rfl
  rw [hleft, Matrix.submatrix_mul_equiv _ _ id e id]
  rfl

/-- Each coarse plane wave is an eigenvector of the actual level
second-moment matrix, with eigenvalue equal to its wave variance. -/
public theorem coupling_level_wave_eigenvector (h : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) (j : TorusSite (levelSide Q b M m)) :
    covariance_complexMatrix (covariance_secondMoments (levelLaw b Q M mass g m)) *ᵥ
      covariance_planeWave j =
      ((∫ φ, ‖wave j φ‖ ^ 2 ∂levelLaw b Q M mass g m : ℝ) : ℂ) • covariance_planeWave j := by
  let N := levelSide Q b M m
  let s := b ^ m
  let B := smoothing (s * N)
  let S := B * covariance_secondMoments (torusGibbs (s * N) mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
  let eig (l : TorusSite (s * N)) :=
    let u := 1 - omegaSymbol (torusMomentum l) / 64
    u ^ 2 * (∫ φ, ‖wave l φ‖ ^ 2 ∂torusGibbs (s * N) mass g) + u / 64
  obtain ⟨hl, hspin⟩ := covariance_subGaussian_L2 hmom
  have hI : ∀ x y : TorusSite (s * N),
      Integrable (fun φ => φ x * φ y) (torusGibbs (s * N) mass g) :=
    cast_integrable_products (covariance_levelSide_split b Q M m hm)
      (fun x y => (hspin x).integrable_mul (hspin y))
  have heig (l : TorusSite (s * N)) : covariance_complexMatrix S *ᵥ covariance_planeWave l =
      (eig l : ℂ) • covariance_planeWave l := covariance_first_symbol mass g hI l
  let V : ℝ := ((s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → Fin s,
    aliasF s (torusMomentum j) k ^ 2 * eig (covariance_aliasIndex j k)) + tau b m
  have hV : covariance_complexMatrix (covariance_secondMoments (levelLaw b Q M mass g m)) *ᵥ
      covariance_planeWave j = (V : ℂ) • covariance_planeWave j := by
    have hc := split_level_moments h hg ho hmom m hm
    change covariance_secondMoments (levelLaw b Q M mass g m) =
      blockAvg s N * S * (blockAvg s N)ᵀ + tau b m • 1 at hc
    rw [hc]
    have hcast : covariance_complexMatrix (blockAvg s N * S * (blockAvg s N)ᵀ + tau b m • 1) =
        covariance_complexMatrix (blockAvg s N * S * (blockAvg s N)ᵀ) + (tau b m : ℂ) • 1 := by
      have hOne : covariance_complexMatrix (1 : Matrix (TorusSite N) (TorusSite N) ℝ) =
          (1 : Matrix (TorusSite N) (TorusSite N) ℂ) :=
        Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
      ext x y
      have hh := congrFun (congrFun (congrArg Matrix.of.symm hOne) x) y
      change ((1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y : ℂ) =
        (1 : Matrix (TorusSite N) (TorusSite N) ℂ) x y at hh
      simp only [covariance_complexMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, show ∀ a : ℝ, Complex.ofRealHom a = (a : ℂ) from fun _ => rfl,
        ofReal_add, ofReal_mul, hh]
    rw [hcast, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      covariance_block_symbol hp ho.pow j S eig heig, ← add_smul]
    congr 1
    simp only [V, ofReal_add, ofReal_mul, ofReal_pow, ofReal_inv, ofReal_natCast, ofReal_sum]
    rfl
  have hv := covariance_wave_variance_of_eigenvalue (fun x y => (hl m hm x).integrable_mul (hl m hm y)) hV
  rw [hv]
  exact hV

end Phi44.Proofs
