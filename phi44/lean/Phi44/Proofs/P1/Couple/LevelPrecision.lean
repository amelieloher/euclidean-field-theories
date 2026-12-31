module

public import Phi44.Proofs.P1.Couple.PrecisionSymbol
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.P1.Couple.LevelEigenvector
public import Phi44.Statements.S7.GaussianReference
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Phi44.Proofs.P1.Couple.LevelPositive
import Phi44.Proofs.S7.Ref.Form

/-! The inverse-variance part of (S4) gives the finite-volume precision
perturbation in paper line 3320. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped ENNReal

private theorem sqNorm_toReal_of_memLp {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) :
    (sqNorm μ F).toReal = ∫ z, ‖F z‖ ^ 2 ∂μ := by
  have hi := hF.norm.integrable_sq
  rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hi.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- At each tuned level, the reference precision minus the error allowed
by (S4) is a lower bound for the actual covariance precision. -/
public theorem coupling_level_precision_comparison
    (hChain : LevelLawChain.Stmt) (hPlane : GaussianReference.planeWave.Stmt)
    (hAlias : GaussianReference.alias.Stmt) (hRef : GaussianReference.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (hb : 3 ≤ b) (ho : Odd b)
    (hQ : Even Q) (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) {ν t E : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hS4 : ∀ j : TorusSite (levelSide Q b M m),
      MemLp (wave j) 2 (levelLaw b Q M mass g m) ∧
      ‖(((sqNorm (levelLaw b Q M mass g m) (wave j)).toReal)⁻¹ : ℂ) -
        (convSymbol (refCov b m (levelSide Q b M m) ν t) j)⁻¹‖ ≤ E) :
    let N := levelSide Q b M m
    let C₀ := covariance_secondMoments (levelLaw b Q M mass g m)
    FormLE ((refCov b m N ν t)⁻¹ - E • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) C₀⁻¹ := by
  intro N C₀
  let R := refCov b m N ν t
  let G (j : TorusSite N) := ∫ φ, ‖wave j φ‖ ^ 2 ∂levelLaw b Q M mass g m
  let a (j : TorusSite N) := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have hN : Even N := hQ.mul_right _
  obtain ⟨_, _, _, _, hR⟩ := hRef
  have hRpos : R.PosDef := ((hR b hb ho).1 N hN m ν hν t ht).1
  have hCpos : C₀.PosDef := coupling_level_secondMoments_posDef hChain hg hmom m hm
  have hr (j : TorusSite N) : covariance_complexMatrix R *ᵥ covariance_planeWave j =
      (a j : ℂ) • covariance_planeWave j := funext (hAlias b hb ho N hN m ν hν t ht.1 j)
  have hc (j : TorusSite N) : covariance_complexMatrix C₀ *ᵥ covariance_planeWave j =
      (G j : ℂ) • covariance_planeWave j :=
    coupling_level_wave_eigenvector hChain hPlane hg ho hmom m hm j
  have hzero (j : TorusSite N) : covariance_planeWave j 0 = 1 := by
    simp [covariance_planeWave, wavePhase, ZMod.val_zero]
  have hne (A : Matrix (TorusSite N) (TorusSite N) ℝ)
      (hA : A.PosDef) (j : TorusSite N) {r : ℝ}
      (he : covariance_complexMatrix A *ᵥ covariance_planeWave j = (r : ℂ) • covariance_planeWave j) :
      r ≠ 0 := by
    intro hz
    rw [hz, Complex.ofReal_zero, zero_smul] at he
    have hmA : covariance_complexMatrix A⁻¹ * covariance_complexMatrix A = 1 := by
      change A⁻¹.map Complex.ofRealHom * A.map Complex.ofRealHom = _
      rw [← Matrix.map_mul (f := Complex.ofRealHom), Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    have h := congrArg (fun u : TorusSite N → ℂ => covariance_complexMatrix A⁻¹ *ᵥ u) he
    rw [Matrix.mulVec_mulVec, hmA, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    have hh := congrFun h 0
    rw [hzero] at hh
    exact one_ne_zero hh
  have hi (A : Matrix (TorusSite N) (TorusSite N) ℝ)
      (hA : A.PosDef) (j : TorusSite N) {r : ℝ}
      (he : covariance_complexMatrix A *ᵥ covariance_planeWave j = (r : ℂ) • covariance_planeWave j) :
      covariance_complexMatrix A⁻¹ *ᵥ covariance_planeWave j = ((r⁻¹ : ℝ) : ℂ) • covariance_planeWave j := by
    funext y
    exact inv_formWave A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit) _ r (hne A hA j he)
      (fun x => congrFun he x) y
  have hp (j : TorusSite N) : convSymbol R j = (a j : ℂ) := by
    have hh := congrFun (hr j) 0
    change convSymbol R j = (a j : ℂ) * covariance_planeWave j 0 at hh
    rwa [hzero, mul_one] at hh
  apply coupling_precision_form_of_symbol_error C₀⁻¹ R⁻¹ (fun j => (G j)⁻¹) (fun j => (a j)⁻¹)
    (fun j => hi C₀ hCpos j (hc j))
    (fun j => hi R hRpos j (hr j))
  intro j
  have h := (hS4 j).2
  rw [sqNorm_toReal_of_memLp (hS4 j).1, hp] at h
  change ‖((↑(G j) : ℂ)⁻¹) - ((↑(a j) : ℂ)⁻¹)‖ ≤ E at h
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Phi44.Proofs
