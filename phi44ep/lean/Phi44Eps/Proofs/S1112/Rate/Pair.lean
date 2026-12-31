module

public import Phi44Eps.Proofs.S1112.Rate.Smooth
public import Phi44Eps.Proofs.S1112.Rate.Influence
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparing the conditional Laplace transforms at two lengths

Paper lines 4060–4070. Both observations are coupled to a single smooth
source. The mean-value theorem bounds the difference of the logarithms by
the differences of the means along the shifted sources.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

variable {ε R S a : ℝ} {g : ℝ≥0∞}

/-- Conditional logarithm of the Laplace transform for a lattice source. -/
@[expose] noncomputable def conditionalLog (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (f : Space → ℝ) (k : Field) : ℝ :=
  Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε g R k)

/-- The normalized source difference in the coupling. -/
@[expose] noncomputable def sourceDiscrepancy (ε R : ℝ) (k : Field) (h : Space → ℝ) (z : Site) : ℝ :=
  R ^ ((3 + alphaExp ε) / 2) * k z - h (scaledSite R z)

@[expose] noncomputable def observationError (ε : ℝ) (g : ℝ≥0∞) (R a : ℝ) (f : Space → ℝ) (k : Field) (h : Space → ℝ) : ℝ≥0∞ :=
  ∑' z, influenceWeight ε g R a f z * ENNReal.ofReal |sourceDiscrepancy ε R k h z|

theorem sourceDiscrepancy_eq (hR : 0 < R) (k : Field) (h : Space → ℝ) (z : Site) :
    R ^ ((3 + alphaExp ε) / 2) * (k z - unitSource ε R h z) = sourceDiscrepancy ε R k h z := by
  have he : R ^ ((3 + alphaExp ε) / 2) * R ^ (-((3 + alphaExp ε) / 2)) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  rw [sourceDiscrepancy, unitSource, mul_sub, ← mul_assoc, he, one_mul]

theorem mean_shift_error (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R)
    (hw : CriticalObjectsWellDefined ε g)
    {f h : Space → ℝ} (hf : IsC2Test a f) (hh : IsC2Source h)
    {k : Field} (hk : IsSource k) (t : ℝ) :
    ENNReal.ofReal |(∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (k + t • unitSource ε R f)) -
      ∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (unitSource ε R (h + t • f))| ≤
      observationError ε g R a f k h := by
  have hR0 := one_pos.trans_le hR
  have hfin := Transfer.finite_unitSource (ε := ε) hR0 hf.isC2c.2
  have hs := Transfer.isSource_unitSource (ε := ε) hR hh
  have he : unitSource ε R (h + t • f) = unitSource ε R h + t • unitSource ε R f := by
    funext z
    simp only [unitSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  refine (mean_influence hε hgb hR hw (cube_of_test hf)
    (Derivatives.isSource_line hk hfin t) (Derivatives.isSource_line hs hfin t)).trans_eq ?_
  unfold observationError
  refine tsum_congr fun z => ?_
  simp only [Pi.add_apply, add_sub_add_right_eq_sub, sourceDiscrepancy_eq hR0]

/-- Comparison of conditional logarithms from the bound on smooth-source means. -/
theorem conditional_log_pair_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hw : CriticalObjectsWellDefined ε g)
    {f h : Space → ℝ} (hf : IsC2Test a f) (hh : IsC2Source h)
    {k k' : Field} (hk : IsSource k) (hk' : IsSource k') {B : ℝ≥0∞}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal |(∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (unitSource ε R (h + t • f))) -
        ∫ φ, rescaledField ε S f φ ∂criticalCutLaw ε g S (unitSource ε S (h + t • f))| ≤ B) :
    ENNReal.ofReal |conditionalLog ε g R f k - conditionalLog ε g S f k'| ≤
      observationError ε g R a f k h + observationError ε g S a f k' h + B := by
  let L (r : ℝ) (u : Field) (t : ℝ) := Real.log (∫ φ, Real.exp (t * rescaledField ε r f φ) ∂criticalCutLaw ε g r u)
  let m (r : ℝ) (u : Field) (t : ℝ) := ∫ φ, rescaledField ε r f φ ∂criticalCutLaw ε g r (u + t • unitSource ε r f)
  let v (r : ℝ) (t : ℝ) := ∫ φ, rescaledField ε r f φ ∂criticalCutLaw ε g r (unitSource ε r (h + t • f))
  have hd (t : ℝ) : HasDerivAt (fun t => L R k t - L S k' t) (m R k t - m S k' t) t :=
    (hasDerivAt_condLog hε hgb hR hw hk hf t).sub (hasDerivAt_condLog hε hgb hS hw hk' hf t)
  have hzero (r : ℝ) (hr : 1 ≤ r) (u : Field) (hu : IsSource u) : L r u 0 = 0 := by
    have hr0 := one_pos.trans_le hr
    have hP := (LogZ.cutLaw_exists hε hgb hr0 (hw.cutSusceptibility_lt_top r hr0) hu).2.1
    change Real.log (∫ φ, Real.exp (0 * rescaledField ε r f φ) ∂cutLaw ε g (criticalMass ε g) r u) = _
    simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => L R k t - L S k' t) (fun t => m R k t - m S k' t)
    zero_lt_one (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [hzero R hR k hk, hzero S hS k' hk', sub_self, sub_zero, sub_zero, div_one] at he
  have eR : L R k 1 = conditionalLog ε g R f k := by simp [L, conditionalLog]
  have eS : L S k' 1 = conditionalLog ε g S f k' := by simp [L, conditionalLog]
  rw [eR, eS] at he
  rw [← he]
  have h1 := mean_shift_error hε hgb hR hw hf hh hk t
  have h2 := mean_shift_error hε hgb hS hw hf hh hk' t
  have h3 := hB t ⟨ht.1.le, ht.2.le⟩
  change ENNReal.ofReal |m R k t - v R t| ≤ _ at h1
  change ENNReal.ofReal |m S k' t - v S t| ≤ _ at h2
  change ENNReal.ofReal |v R t - v S t| ≤ _ at h3
  generalize m R k t = x at *
  generalize m S k' t = y at *
  generalize v R t = X at *
  generalize v S t = Y at *
  have hab : |x - y| ≤ |x - X| + |y - Y| + |X - Y| := by
    calc _ = |((x - X) - (y - Y)) + (X - Y)| := by congr 1; ring
      _ ≤ |(x - X) - (y - Y)| + |X - Y| := abs_add_le ((x - X) - (y - Y)) (X - Y)
      _ ≤ _ := add_le_add (abs_sub (x - X) (y - Y)) le_rfl
  refine (ENNReal.ofReal_le_ofReal hab).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (add_le_add h1 h2) h3

end Phi44Eps.Proofs.AverageRates
