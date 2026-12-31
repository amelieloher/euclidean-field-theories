module

public import Phi44.Proofs.P1.Couple.CarryWaveMatrix
public import Phi44.Proofs.P1.Couple.LevelCarryBound
import Phi44.Proofs.P1.Couple.LevelEigenvector
import Phi44.Proofs.P1.Couple.LevelPositive
import Phi44.Proofs.P1.Couple.TorusScale

/-! The norm bounds on the wave transported by `e.carry`, paper lines
3328–3336, with the coarse level written on its split fine torus. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex

private theorem waveCoeff_sq_sum {N : ℕ} [NeZero N] (j : TorusSite N) :
    ∑ y, ‖waveCoeff j y‖ ^ 2 = 1 := by
  simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_exp_ofReal_mul_I, mul_one, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, TorusSite, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin,
    Nat.cast_pow]
  field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne N)]

/-- On a normalized spin wave, the actual covariance transport in line 3306
has norm (O(s)) for small momentum and (O((s\omega)^{-1})) otherwise. -/
public theorem coupling_level_carry_wave_bounds (hChain : LevelLawChain.Stmt)
    (hPlane : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) (hEven : Even (b ^ m * levelSide Q b M m))
    (j : TorusSite (levelSide Q b M m)) (k : Fin 4 → Fin (b ^ m)) :
    let N := levelSide Q b M m
    let s := b ^ m
    let l := covariance_aliasIndex (s := s) j k
    let D := covariance_secondMoments (levelLaw b Q M mass g m)
    let B := smoothing (s * N)
    let C₀ := covariance_secondMoments (torusGibbs (s * N) mass g)
    let v := covariance_complexMatrix D⁻¹ *ᵥ (covariance_complexMatrix (blockAvg s N) *ᵥ
      (covariance_complexMatrix B *ᵥ (covariance_complexMatrix C₀ *ᵥ waveCoeff l)))
    let L := Real.sqrt (∑ y, ‖v y‖ ^ 2)
    (m = 0 ∨ (s : ℝ) * momNorm l ≤ 2 → L ≤ (64 / 3) * s) ∧
      (l ≠ 0 → L ≤ (256 / 3) / (s * omegaSymbol (torusMomentum l))) := by
  intro N s l D B C₀ v L
  let V := ∫ φ, ‖wave j φ‖ ^ 2 ∂levelLaw b Q M mass g m
  let G := ∫ φ, ‖wave l φ‖ ^ 2 ∂torusGibbs (s * N) mass g
  let Bhat := 1 - omegaSymbol (torusMomentum l) / 64
  let f := aliasF s (torusMomentum j) k
  obtain ⟨hV, hlo, hhi⟩ :=
    coupling_level_carry_coefficient_bounds hChain hPlane hIR hg ho hmom m hm hEven j k
  have hVp : 0 < V := (by norm_num : (0 : ℝ) < 3 / 256).trans_le hV
  obtain ⟨_, hspin⟩ := covariance_subGaussian_L2 hmom
  have hI : ∀ x y : TorusSite (s * N), Integrable (fun φ => φ x * φ y) (torusGibbs (s * N) mass g) := by
    have aux (n : ℕ) [NeZero n] (h : levelSide Q b M 0 = n) :
        ∀ x y : TorusSite n, Integrable (fun φ => φ x * φ y) (torusGibbs n mass g) := by
      subst n
      exact fun x y => (hspin x).integrable_mul (hspin y)
    exact aux _ (covariance_levelSide_split b Q M m hm)
  have hD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (coupling_level_secondMoments_posDef hChain hg hmom m hm).isUnit
  have hEig := coupling_level_wave_eigenvector hChain hPlane hg ho hmom m hm j
  have hv : v = ((Bhat * G * f / ((s : ℝ) * V) : ℝ) : ℂ) • waveCoeff j :=
    coupling_covariance_carry_wave hPlane ho.pow mass g hI j k D hD hVp.ne' hEig
  have hB : 0 ≤ Bhat := by
    dsimp only [Bhat]
    linarith only [(coupling_torus_dispersion l).2.2]
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hL : L = Bhat * G * |f| / ((s : ℝ) * V) := by
    dsimp only [L]
    rw [hv]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← Finset.mul_sum, waveCoeff_sq_sum, mul_one, Real.sqrt_sq_eq_abs, abs_abs,
      abs_div, abs_mul, abs_of_nonneg hB, abs_of_nonneg hG, abs_of_nonneg hs, abs_of_pos hVp]
  rw [hL]
  exact ⟨hlo, hhi⟩

end Phi44.Proofs
