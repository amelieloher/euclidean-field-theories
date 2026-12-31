module

public import SigmaModel.Proofs.Reflection.Moments.Spin
public import SigmaModel.Proofs.Reflection.Limits.Symmetry
public import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower

/-!
# Correlation at longitudinal separation (L6606–L6609, L6612–L6615)

Use spatial stationarity, transverse domination, and antitonicity of the axial
correlations. Adapted from this repository's
`SigmaModel/Proofs/Reflection/Rayleigh/Polynomial.lean`.
-/

public section

open MeasureTheory

namespace SigmaModel.ReflectionComparison

/-- A pair of sites separated longitudinally by at least `t` has correlation
at most the axial correlation at `t`. -/
theorem correlation_of_separation {n : ℕ} (hn : 3 ≤ n) {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)}
    (hβ : 0 < β) (hμ : IsDyadicPlaneLimit (by omega : 0 < n) β μ)
    {t : ℕ} {x y : Site 0 0} (ht : 1 ≤ t) (hxy : (t : ℤ) ≤ coordInt y.1 - coordInt x.1) :
    (∫ q, inner ℝ (q x : Amb n) (q y) ∂μ.1) ≤ axialCorr μ.1 t := by
  let d : ℤ := coordInt y.1 - coordInt x.1
  let k : ℕ := d.toNat
  have hk : (k : ℤ) = d := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg t) hxy)
  have htk : t ≤ k := by
    exact_mod_cast (show (t : ℤ) ≤ (k : ℤ) by rw [hk]; exact hxy)
  let s : ℤ := coordInt (y.2 - x.2)
  have hpres := DyadicPlaneSpatialSymmetry.proof n (by omega) β μ hμ x (false, false, false)
  let f (q : Config (Site 0 0) n) := inner ℝ (q (0, 0) : Amb n) (q ((k : ZMod 0), (s : ZMod 0)))
  have hf : Continuous f := by unfold f; fun_prop
  have htrans := ReflectionRayleigh.integral_preserving hpres hf.measurable
  have heq : (fun q => f (fun z => q (x + sqMap (false, false, false) z))) =
      fun q : Config (Site 0 0) n => inner ℝ (q x : Amb n) (q y) := by
    funext q
    have hsite (z : Site 0 0) : sqMap (false, false, false) z = z := by
      rcases z with ⟨a, b⟩
      simp [sqMap]
    have hsum : x + (((k : ZMod 0), (s : ZMod 0)) : Site 0 0) = y := by
      apply Prod.ext
      · change coordInt x.1 + (k : ℤ) = coordInt y.1
        rw [hk, add_sub_cancel]
      · change x.2 + (y.2 - x.2) = y.2
        exact add_sub_cancel _ _
    simp only [f, hsite, ← Prod.zero_eq_mk, add_zero, hsum]
  change (∫ q, (fun q => f (fun z => q (x + sqMap (false, false, false) z))) q ∂μ.1) = _
    at htrans
  rw [heq] at htrans
  rw [htrans]
  exact (le_abs_self _).trans ((PlaneTransverseCorrelation.proof n hn β hβ μ hμ
    k (ht.trans htk) s).trans ((PlaneSpinMoments.proof n hn β hβ μ hμ).2.1 htk))

end SigmaModel.ReflectionComparison
