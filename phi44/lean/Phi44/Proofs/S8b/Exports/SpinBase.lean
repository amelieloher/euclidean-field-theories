module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S1011.Cov.AliasSymbol
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A uniform inverse variance bound for the bare wave

The coarse lower bound at paper line 2658 can also be obtained from
the level-zero inverse covariance and the exact first noise variance.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ENNReal

private theorem exports_sqNorm_wave_toReal_integral {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} (j : TorusSite N)
    (hsite : ∀ i : TorusSite N, MemLp (fun φ => φ i) 2 μ) :
    (sqNorm μ (wave j)).toReal = ∫ φ, ‖wave j φ‖ ^ 2 ∂μ := by
  have h : MemLp (wave j) 2 μ := by
    unfold wave
    exact memLp_finsetSum _ fun i _ => ((hsite i).ofReal).const_mul _
  rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (h.aestronglyMeasurable.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- At the first observation the signal wave is scaled by the smoothing
symbol and the independent variance is precisely that symbol divided by 64. -/
public theorem exports_first_variance (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (hs : ∀ i : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ i) 2 (spinLaw b Q M mass g))
    (hl : ∀ i : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g 0))
    (j : TorusSite (levelSide Q b M 0)) :
    let d := 1 - omegaSymbol (torusMomentum j) / 64
    (sqNorm (levelLaw b Q M mass g 0) (wave j)).toReal =
      d ^ 2 * (sqNorm (spinLaw b Q M mass g) (wave j)).toReal + d / 64 := by
  intro d
  rw [exports_sqNorm_wave_toReal_integral j hl, exports_sqNorm_wave_toReal_integral j hs]
  apply covariance_wave_variance_of_eigenvalue (fun i k => (hl i).integrable_mul (hl k))
  rw [covariance_level_zero_moments hChain hg hs]
  exact covariance_first_symbol mass g (fun i k => (hs i).integrable_mul (hs k)) j

/-- The level-zero reference precision is bounded by 44 in the full
momentum box when the stiffness lies in the coordinate window. -/
public theorem exports_reference_zero_inverse_le {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hn : Even N)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N) :
    let d := 1 - omegaSymbol (torusMomentum j) / 64
    let a := ν * omegaSymbol (torusMomentum j) / d + t
    (convSymbol (refCov b 0 N ν t) j)⁻¹ = (a : ℂ) ∧ a ≤ 44 := by
  intro d a
  let k : Fin 4 → Fin (b ^ 0) := fun _ => ⟨0, by simp⟩
  have hsub : Subsingleton (Fin 4 → Fin (b ^ 0)) := by simp; infer_instance
  let := hsub
  have hmoment : aliasMomentum (b ^ 0) (torusMomentum j) k = torusMomentum j := by
    funext c
    simp [aliasMomentum, k]
  have hF : aliasF (b ^ 0) (torusMomentum j) k = 1 := by
    simp only [aliasF, hmoment, pow_zero]
    refine Finset.prod_eq_one fun c _ => ?_
    unfold aliasFactor
    rw [Nat.cast_one, one_mul, one_mul]
    split_ifs with h
    · have hcos : Real.cos (torusMomentum j c / 2) ≠ 0 := by
        intro hh
        have hsq := Real.sin_sq_add_cos_sq (torusMomentum j c / 2)
        rw [h, hh] at hsq
        norm_num at hsq
      exact div_self hcos
    · exact div_self h
  have hA : aliasA (b ^ 0) ν t (torusMomentum j) k = a := by
    simp only [aliasA, hmoment, pow_zero, Nat.cast_one, one_pow, mul_one, a, d]
  have h0 := ha b hb ho N hn 0 ν hν t ht.1 j 0
  have hsum : (∑ k' : Fin 4 → Fin (b ^ 0),
      aliasF (b ^ 0) (torusMomentum j) k' ^ 2 / aliasA (b ^ 0) ν t (torusMomentum j) k') = a⁻¹ := by
    rw [Finset.sum_eq_single k (fun j _ hj => (hj (Subsingleton.elim _ _)).elim)
      (fun hh => (hh (Finset.mem_univ _)).elim), hF, hA, one_pow, one_div]
  have hs : convSymbol (refCov b 0 N ν t) j = ((a⁻¹ : ℝ) : ℂ) := by
    simpa only [convSymbol, hsum, tau, Finset.range_zero, Finset.sum_empty, zero_add, wavePhase,
      Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.cast_zero, Finset.sum_const_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, zero_mul, mul_one] using h0
  have hω := exports_omega_bounds j
  have hω₀ : 0 ≤ omegaSymbol (torusMomentum j) :=
    (by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm j ^ 2).trans hω.1
  have hd : (3 / 4 : ℝ) ≤ d := by dsimp only [d]; linarith only [hω.2.2]
  have hd₀ : 0 < d := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd
  refine ⟨by rw [hs, Complex.ofReal_inv, inv_inv], ?_⟩
  have hdiv : ν * omegaSymbol (torusMomentum j) / d ≤ 128 / 3 := by
    refine (div_le_iff₀ hd₀).mpr ?_
    have h := mul_le_mul hν.2 hω.2.2 hω₀ (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h, hd]
  dsimp only [a]
  linarith only [hdiv, ht.2]

/-- The first observation noise is too small to account for the entire
level-zero wave variance once the inverse comparison is accurate to one. -/
public theorem exports_spin_uniform_inverse {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ}
    (hChain : LevelLawChain.Stmt) (hg : 0 < g)
    (hs : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g))
    (hl : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g 0))
    (j : TorusSite (levelSide Q b M 0))
    (hpos : 0 < (sqNorm (levelLaw b Q M mass g 0) (wave j)).toReal)
    (hInv : ((sqNorm (levelLaw b Q M mass g 0) (wave j)).toReal)⁻¹ ≤ 45) :
    ((sqNorm (spinLaw b Q M mass g) (wave j)).toReal)⁻¹ ≤ 200 := by
  let V := (sqNorm (spinLaw b Q M mass g) (wave j)).toReal
  let W := (sqNorm (levelLaw b Q M mass g 0) (wave j)).toReal
  let d := 1 - omegaSymbol (torusMomentum j) / 64
  have hEq : W = d ^ 2 * V + d / 64 := exports_first_variance hChain hg hs hl j
  have hω := exports_omega_bounds j
  have hω₀ : 0 ≤ omegaSymbol (torusMomentum j) :=
    (by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm j ^ 2).trans hω.1
  have hd₀ : 0 ≤ d := by dsimp only [d]; linarith only [hω.2.2]
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith only [hω₀]
  have hW : (1 / 45 : ℝ) ≤ W := by
    have hh := (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 45)).mp hInv
    simpa only [one_div] using hh
  have hV : (1 / 200 : ℝ) ≤ V := by
    have hprod := mul_le_mul_of_nonneg_right (pow_le_one₀ hd₀ hd₁ (n := 2)) (show 0 ≤ V from ENNReal.toReal_nonneg)
    linarith only [hEq, hW, hprod, hd₁]
  exact (inv_le_comm₀ ((by norm_num : (0 : ℝ) < 1 / 200).trans_le hV) (by norm_num : (0 : ℝ) < 200)).mpr
    (by norm_num; exact hV)

end Phi44.Proofs
