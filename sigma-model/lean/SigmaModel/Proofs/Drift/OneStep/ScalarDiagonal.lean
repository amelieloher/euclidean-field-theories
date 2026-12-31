module

public import SigmaModel.Proofs.Drift.OneStep.StripLimit
public import SigmaModel.Proofs.Drift.OneStep.ScalarPath
public import SigmaModel.Statements.Drift.Map
import Mathlib.Analysis.Calculus.Deriv.Slope
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Differentiating the sharp scalar estimate

L2412 and L2418. An affine-preserving scalar path has the same
contraction factor for its first derivative as the Schur estimate.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem sharp_scalar_derivative {h c ε A : ℝ} {L : ℕ} {φ : ℝ → ℝ} {F : FormClass}
    (hh : 0 < h) (hc : 4 * h < c) (hA : 0 ≤ A)
    (hDiff : ∀ κ κ' C C', IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
      (ordinaryGrid φ L).IsCovariance κ C → (ordinaryGrid φ L).IsCovariance κ' C' →
      driftAffine κ = driftAffine κ' →
      driftStripNorm ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') c ≤
        ENNReal.ofReal A * driftStripNorm (κ - κ') h)
    {k v : Lattice → ℝ}
    (hv : Summable (fun x => |v x| * Real.exp (h * latticeSize x)))
    (hve : ∀ x, v (-x) = v x)
    (C : ℝ → Lattice → Lattice → ℝ) (S : Lattice → ℝ)
    (hpath : ∀ᶠ t in 𝓝 0,
      IsDriftScalar F h ε (k + t • v) ∧
      (ordinaryGrid φ L).IsCovariance (k + t • v) (C t) ∧
      driftAffine (k + t • v) = driftAffine k ∧
      Summable (fun x => |(ordinaryGrid φ L).nextForm (C t) x| *
        Real.exp (c * latticeSize x)) ∧
      ∀ x, (ordinaryGrid φ L).nextForm (C t) (-x) = (ordinaryGrid φ L).nextForm (C t) x)
    (hDeriv : ∀ x, HasDerivAt (fun t => (ordinaryGrid φ L).nextForm (C t) x) (S x) 0) :
    driftStripNorm S h ≤ ENNReal.ofReal A * driftStripNorm v h := by
  let g := ordinaryGrid φ L
  have hvf := DriftSchur.stripNorm_finite hh hv hve
  have hpath₀ := mem_of_mem_nhds hpath
  simp only [Set.mem_ofPred_eq, zero_smul, add_zero] at hpath₀
  let hS (t : ℝ) : Lattice → ℝ := t⁻¹ • (g.nextForm (C t) - g.nextForm (C 0))
  have hlim (x : Lattice) : Tendsto (fun t => hS t x) (𝓝[≠] (0 : ℝ)) (𝓝 (S x)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (hDeriv x)
    convert hd using 1
    funext t
    simp [hS, slope_def_field, div_eq_inv_mul, g]
  rw [← ENNReal.ofReal_toReal hvf, ← ENNReal.ofReal_mul hA]
  refine stripNorm_le_of_entrywise_limit hh hc (by positivity) hlim ?_
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hpath, hne] with t ht htne
  have hweighted := DriftSchur.weighted_sub ht.2.2.2.1 hpath₀.2.2.2.1
  have hEven : ∀ x, hS t (-x) = hS t x := by
    intro x
    simp only [hS, Pi.smul_apply, Pi.sub_apply, g, ht.2.2.2.2 x, hpath₀.2.2.2.2 x]
  refine ⟨scalar_weighted_smul hweighted t⁻¹, hEven, ?_⟩
  have hd := hDiff _ _ (C t) (C 0) ht.1 hpath₀.1 ht.2.1 hpath₀.2.1 ht.2.2.1
  rw [show k + t • v - k = t • v by abel] at hd
  have hh' := (stripNorm_smul_le (g.nextForm (C t) - g.nextForm (C 0)) t⁻¹).trans
    (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
      (stripNorm_smul_le v t) zero_le)) zero_le)
  refine hh'.trans_eq ?_
  rw [abs_inv, show ENNReal.ofReal |t|⁻¹ * (ENNReal.ofReal A *
      (ENNReal.ofReal |t| * driftStripNorm v h)) =
      (ENNReal.ofReal |t|⁻¹ * ENNReal.ofReal |t|) *
        (ENNReal.ofReal A * driftStripNorm v h) by ac_rfl,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg t)),
    inv_mul_cancel₀ (abs_ne_zero.mpr htne), ENNReal.ofReal_one, one_mul,
    ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hvf]

end SigmaModel.DriftMapOneStepBounds
