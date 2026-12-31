module

public import SigmaModel.Proofs.Drift.OneStep.ScalarDiagonal
public import SigmaModel.Proofs.Drift.OneStep.AffineDerivative
import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The sharp Schur diagonal and affine moment on a local path

L2390 and L2412. The derivative of the scalar Schur kernel
is taken along a zero-affine direction. Its affine moment is zero,
and its strip norm inherits the sharp difference estimate.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- Sharp derivative and affine moment of a scalar covariance path
when the scalar neighborhood estimates hold. -/
theorem sharp_schur_path {h c A ε : ℝ} {φ : ℝ → ℝ} {L : ℕ} {F : FormClass}
    (hh : 0 < h) (hc : 4*h < c) (hA : 0 ≤ A)
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    (hExist : ∀ k, IsDriftScalar F h ε k →
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        driftAffine ((ordinaryGrid φ L).nextForm C) = driftAffine k ∧
        Summable (fun x => |(ordinaryGrid φ L).nextForm C x| * Real.exp (2*c*euclNorm x)) ∧
        (∀ x, (ordinaryGrid φ L).nextForm C (quarterTurn x) =
          (ordinaryGrid φ L).nextForm C x ∧ (ordinaryGrid φ L).nextForm C (swapAxes x) =
          (ordinaryGrid φ L).nextForm C x))
    (hDiff : ∀ k k' C C', IsDriftScalar F h ε k → IsDriftScalar F h ε k' →
      (ordinaryGrid φ L).IsCovariance k C → (ordinaryGrid φ L).IsCovariance k' C' →
      driftAffine k = driftAffine k' →
      driftStripNorm ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') c ≤
        ENNReal.ofReal A * driftStripNorm (k-k') h)
    (k v : Lattice → ℝ) (hv : Summable (fun x => |v x| * Real.exp (h * latticeSize x)))
    (hve : ∀ x, v (-x) = v x)
    (C : ℝ → Lattice → Lattice → ℝ) (D : Lattice → ℝ)
    (hpath : ∀ᶠ t in 𝓝 0,
      IsDriftScalar F h ε (k+t • v) ∧ (ordinaryGrid φ L).IsCovariance (k+t • v) (C t) ∧
      driftAffine (k+t • v) = driftAffine k)
    (hDeriv : ∀ x, HasDerivAt (fun t => (ordinaryGrid φ L).nextForm (C t) x) (D x) 0) :
    driftStripNorm D h ≤ ENNReal.ofReal A * driftStripNorm v h ∧ driftAffine D = 0 ∧
      ∀ x, D (-x) = D x := by
  let g := ordinaryGrid φ L
  have hprops : ∀ᶠ t in 𝓝 0, driftAffine (g.nextForm (C t)) = driftAffine k ∧
      Summable (fun x => |g.nextForm (C t) x| * Real.exp (c * latticeSize x)) ∧
      ∀ x, g.nextForm (C t) (-x) = g.nextForm (C t) x := by
    filter_upwards [hpath] with t ht
    obtain ⟨C', hC', hAff, hS, hSym⟩ := hExist _ ht.1
    have hs : Summable (fun x => |(k+t • v) x|) :=
      ht.1.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    have he : C t = C' :=
      DriftSchur.covariance_unique (DriftSchur.precision_abs_of_summable hg hs) ht.2.1 hC'
    rw [he]
    refine ⟨hAff.trans ht.2.2, ?_, even_of_turn fun x => (hSym x).1⟩
    refine hS.of_nonneg_of_le (fun _ => by positivity) fun x => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x)
      (show 0 ≤ c by linarith)]
  have hCombined := hpath.and hprops
  have hpath' : ∀ᶠ t in 𝓝 0, IsDriftScalar F h ε (k+t • v) ∧
      g.IsCovariance (k+t • v) (C t) ∧ driftAffine (k+t • v) = driftAffine k ∧
      Summable (fun x => |g.nextForm (C t) x| * Real.exp (c * latticeSize x)) ∧
      ∀ x, g.nextForm (C t) (-x) = g.nextForm (C t) x :=
    hCombined.mono fun _ ht => ⟨ht.1.1, ht.1.2.1, ht.1.2.2, ht.2.2.1, ht.2.2.2⟩
  have hSharp := sharp_scalar_derivative hh hc hA hDiff hv hve C D hpath' hDeriv
  have hprops₀ := mem_of_mem_nhds hprops
  change driftAffine (g.nextForm (C 0)) = driftAffine k ∧
    Summable (fun x => |g.nextForm (C 0) x| * Real.exp (c * latticeSize x)) ∧
    (∀ x, g.nextForm (C 0) (-x) = g.nextForm (C 0) x) at hprops₀
  have hpath₀ := mem_of_mem_nhds hpath
  simp only [Set.mem_ofPred_eq, zero_smul, add_zero] at hpath₀
  have hN : driftStripNorm v h ≠ ∞ := DriftSchur.stripNorm_finite hh hv hve
  have hBound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      driftStripNorm (t⁻¹ • (g.nextForm (C t) - g.nextForm (C 0))) c ≤
        ENNReal.ofReal (A * (driftStripNorm v h).toReal) := by
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hpath, hne] with t ht hne'
    have hd := hDiff _ _ (C t) (C 0) ht.1 hpath₀.1 ht.2.1 hpath₀.2.1 ht.2.2
    rw [show k+t • v-k = t • v by abel] at hd
    refine (stripNorm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_left (stripNorm_smul_le v t) zero_le)) zero_le).trans_eq ?_)
    rw [abs_inv, show ENNReal.ofReal |t|⁻¹ * (ENNReal.ofReal A *
      (ENNReal.ofReal |t| * driftStripNorm v h)) =
      (ENNReal.ofReal |t|⁻¹ * ENNReal.ofReal |t|) *
        (ENNReal.ofReal A * driftStripNorm v h) by ac_rfl,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg t)), inv_mul_cancel₀ (abs_ne_zero.mpr hne'),
      ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hN]
  refine ⟨hSharp, ?_, ?_⟩
  · exact affine_derivative_zero (by linarith : 0 < c) (by positivity)
      (fun t => g.nextForm (C t)) D
      (hprops.mono fun _ ht => ⟨ht.1.trans hprops₀.1.symm, ht.2.1, ht.2.2⟩) hDeriv hBound
  · intro x
    have he : (fun t => g.nextForm (C t) (-x)) =ᶠ[𝓝 (0 : ℝ)] fun t => g.nextForm (C t) x :=
      hprops.mono fun _ ht => ht.2.2 x
    exact (hDeriv (-x)).deriv.symm.trans (he.deriv_eq.trans (hDeriv x).deriv)

end SigmaModel.DriftMapOneStepBounds
