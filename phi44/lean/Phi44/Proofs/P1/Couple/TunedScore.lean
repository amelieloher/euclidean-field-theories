module

public import Phi44.Proofs.P1.Couple.TunedExports
public import Phi44.Proofs.P1.Couple.RelativeWave
public import Phi44.Proofs.P1.Couple.LevelPositive
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.P1.Couple.LevelEigenvector
import Phi44.Proofs.S7.Coercive.Forms
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The actual tuned level forces satisfy the link moment and curvature
hypotheses of paper lines 3318–3322. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Filter
open scoped ENNReal ContDiff

private theorem memLp_six_of_subGaussian {X : Type*} {μ : Measure (X → ℝ)}
    (i : X) (C : ℝ)
    (h : (∫⁻ φ, ‖φ i‖ₑ ^ (6 : ℝ) ∂μ) ^ (1 / (6 : ℝ)) ≤ ENNReal.ofReal C) :
    MemLp (fun φ => φ i) 6 μ := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  · exact h.trans_lt ENNReal.ofReal_lt_top
  · exact (measurable_pi_apply i).aestronglyMeasurable

/-- Sixth site moments follow from (S3), for both the spins and the levels. -/
public theorem coupling_subGaussian_L6 {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ}
    (h : SubGaussianMoments b Q M C mass g M) :
    (∀ m ≤ M, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 6 (levelLaw b Q M mass g m)) ∧
    ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 6 (spinLaw b Q M mass g) := by
  obtain ⟨hl, hs⟩ := h 6 (by norm_num)
  exact ⟨fun m hm x => memLp_six_of_subGaussian x _ (hl m hm x), fun x =>
    memLp_six_of_subGaussian x _ (hs x)⟩

private theorem wick_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)} [IsFiniteMeasure μ]
    {b : ℕ} [NeZero b] (hfield : ∀ i, MemLp (fun x => x i) 6 μ)
    (j : ℕ) (ν t : ℝ) (p : TorusSite N) :
    MemLp (wickCube b j N ν t p) 2 μ := by
  let J := condMean b 0 j N ν t
  let a := fun x (φ : TorusField N) => (J *ᵥ φ) x
  have ha (x) : MemLp (a x) 6 μ := by
    change MemLp (fun φ => ∑ y, J x y * φ y) 6 μ
    exact memLp_finsetSum _ fun y _ => (hfield y).const_mul _
  have ha3 (x) : MemLp (fun φ => a x φ ^ 3) 2 μ := by
    have h := (ha x).norm_rpow_div (3 : ℝ≥0∞)
    have hdiv : (6 : ℝ≥0∞) / 3 = 2 := by
      rw [← show (2 : ℝ≥0∞) * 3 = 6 by norm_num]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
    rw [hdiv, ENNReal.toReal_ofNat] at h
    refine h.congr_norm ((ha x).aestronglyMeasurable.pow 3) (Eventually.of_forall fun φ => ?_)
    change ‖‖a x φ‖ ^ (3 : ℝ)‖ = ‖a x φ ^ 3‖
    simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
      Real.norm_of_nonneg (norm_nonneg _)]
  unfold wickCube
  exact memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun y _ =>
    ((ha3 x).sub (((ha x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)).const_mul _)).ofReal.const_mul _

private theorem hessian_partial {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField N) (i j : TorusSite N) :
    hessian H z i j = sitePartial j (sitePartial i H) z := by
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- The lower form in (S1) gives a finite lower bound on the Hessian
of the energy before the covariance quadratic is subtracted. -/
public theorem coupling_level_hessian_lower {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) {c t E : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hLow : ∀ φ, FormLE
      (c • (-laplacian N + t • (1 : Matrix (TorusSite N) _ ℝ)) -
        E • (1 : Matrix (TorusSite N) _ ℝ)) (hessian H φ)) :
    HessianGE (-E) H := by
  intro φ f
  have h := hLow φ f
  have hR : 0 ≤ c * (f ⬝ᵥ (-laplacian N *ᵥ f)) + c * t * (f ⬝ᵥ f) :=
    add_nonneg (mul_nonneg hc (coercive_laplacian_nonneg f))
      (mul_nonneg (mul_nonneg hc ht) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, mul_add] at h
  have hh : -(E * (f ⬝ᵥ f)) ≤ f ⬝ᵥ (hessian H φ *ᵥ f) := by
    linarith only [h, hR]
  unfold Matrix.mulVec dotProduct at hh
  simp only [Finset.mul_sum, ← mul_assoc, hessian_partial hH, ← pow_two] at hh
  rw [Finset.sum_comm] at hh
  have he : (∑ x, ∑ y, f y * sitePartial x (sitePartial y H) φ * f x) =
      ∑ x, ∑ y, f x * sitePartial x (sitePartial y H) φ * f y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [← Finset.mul_sum] at hh
  simpa only [he, neg_mul] using hh

/-- On each actual tuned level, (S4) gives the directional relative-force
bound with the same constant before choosing the depth. -/
public theorem coupling_tuned_level_score (hChain : LevelLawChain.Stmt)
    (hPlane : GaussianReference.planeWave.Stmt)
    {D : TunedSetup} (ho : Odd D.b) {g : ℝ} (hg : 0 < g) (T : TunedFlow D g)
    {M : ℕ} {C : ℝ} (hC : 0 ≤ C) (hExp : CouplingTunedExports T M C)
    (m : ℕ) (hm : m ≤ M) :
    let H := flowEnergy D.b D.Q M (T.lam M) g m
    let μ := levelLaw D.b D.Q M (T.lam M) g m
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ ((covariance_secondMoments μ)⁻¹ *ᵥ φ))
    let γ := T.coup M m
    IsRegularEnergy H → T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 → γ ∈ Set.Icc 0 1 →
    ContDiff ℝ ∞ V ∧ (∀ i, MemLp (sitePartial i V) 2 μ) ∧
      ∀ u : TorusField (D.levSide M m), ∑ x, u x ^ 2 = 1 →
        (∫⁻ φ, ENNReal.ofReal ((∑ x, u x * sitePartial x V φ) ^ 2) ∂μ) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (5 * C * γ) := by
  intro H μ V γ hH hν hγ
  have hD : HasGibbsDensity H := (hChain D.b D.Q M (T.lam M) g hg).2.1.1 m hm
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hTwo := (covariance_subGaussian_L2 hExp.moments).1 m hm
  have hSix := (coupling_subGaussian_L6 hExp.moments).1 m hm
  obtain ⟨K, hK⟩ := hH.2.2.2 2 le_rfl
  have hForce i := coupling_sitePartial_memLp μ (hH.1.of_le (by simp)) hK hTwo i
  have hP := coupling_level_secondMoments_posDef hChain hg hExp.moments m hm
  have hPs : ((covariance_secondMoments μ)⁻¹)ᵀ = (covariance_secondMoments μ)⁻¹ :=
    hP.inv.isHermitian.isSymm.eq
  have hReg := (coupling_relative_regular _ hPs hH.1 μ hTwo hForce).1
  refine ⟨hReg, coupling_relative_score_from_generator hH.1 hD hH.2.2.1.1 hTwo hForce
    hP (coupling_level_wave_eigenvector hChain hPlane hg ho hExp.moments m hm)
    (fun j => ⟨(hExp.levelWave m hm j).1, (hExp.levelWave m hm j).2.1⟩)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hC) hγ.1) fun j => ?_⟩
  obtain ⟨hY, _, hMix, _, hW⟩ := hExp.levelWave m hm j
  exact coupling_level_projected_generator j hY hForce
    (wick_memLp hSix m (T.nu M m) (schedAt D.b M D.θ m) j) hC hγ.1 hγ.2 hν hMix hW

end Phi44.Proofs
