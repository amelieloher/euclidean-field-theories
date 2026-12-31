module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.S8a.Z4Totals.Covariance
import Phi44.Proofs.S8a.Z4Totals.KernelSums
import Phi44.Proofs.S8a.Z4Totals.MassContour
import Phi44.Proofs.S8a.Z4Totals.MassMoment
import Phi44.Proofs.S8a.Z4Totals.Profile
import Phi44.Proofs.S8a.Z4Totals.StiffnessMoment
import Phi44.Proofs.S8a.Z4Totals.ZeroMode

/-!
# Lemma 8.3 on the infinite lattice

The four reference totals and the second-moment estimates of paper line
1740, with the differentiability assertions at mass zero and at both
stiffness endpoints.
-/

namespace Phi44.Proofs

open Z4Totals

/-- Lemma 8.3 on the infinite lattice, including zero mass. -/
public theorem referenceTotalsOnZ4_of (h1 : Phi44.ReferenceSymbols.Stmt)
    (h2 : Phi44.GaussianReference.onZ4.Stmt) (h3 : Phi44.ReferenceZ4.limit.Stmt)
    (h4 : Phi44.ReferenceKernels.fourierSeries.Stmt) : Phi44.ReferenceTotals.onZ4.Stmt := by
  obtain ⟨B, hB, hstiff⟩ := stiffness_moment_bound h1 h2 h4
  obtain ⟨D, hD, hmass⟩ := mass_moment_within h2
  have h2data := h2
  obtain ⟨c, hc, A, hA, hg⟩ := h2data
  refine ⟨16 * A + B + D, by positivity, ?_⟩
  intro b _ hb ho m ν hν t ht
  have H (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := hg b hb ho m u hu t ht
  obtain ⟨_, hνInv, _, _, hdec, hprof, _, _, hrow, hcon, _⟩ := H ν hν
  have hinteg := (h3 b hb ho m ν hν).1 t ht
  have htInv := (h4 b hb ho m ν hν t ht).2.1
  obtain ⟨hInvTot, hMassTot⟩ := inverse_mass_totals h4 hb ho m hν ht
  have hνDec (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
      |refInvDerivNuZ4 b m u t x| ≤ A * Real.exp (-c * siteNorm x) := by
    have hh := (H u hu).2.2.2.2.1 x
    unfold refInvDerivNuZ4
    linarith only [hh, abs_nonneg (refInvZ4 b m u t x),
      abs_nonneg (derivWithin (fun t' => refInvZ4 b m u t' x) (Set.Ici 0) t)]
  have htDec (x : Site) : |refInvDerivTZ4 b m ν t x| ≤ A * Real.exp (-c * siteNorm x) := by
    unfold refInvDerivTZ4
    linarith only [hdec x, abs_nonneg (refInvZ4 b m ν t x),
      abs_nonneg (deriv (fun u => refInvZ4 b m u t x) ν)]
  have hNuTot := stiffness_total h4 hb ho m hν ht hc (fun u hu => (H u hu).2.1) hνDec
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hden : 0 < 1 + t * tau b m := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.1 hτ)
  have hJ (x y : Site) :
      |condMeanZ4 b 0 m ν t x y| ≤ (A * ((b ^ m : ℕ) : ℝ)⁻¹) *
        Real.exp (-c * (siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / ((b ^ m : ℕ) : ℝ))) := by
    have hh := hprof 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero] at hh
    rw [Nat.cast_pow]
    rw [show -c * (siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / (b : ℝ) ^ m) =
      -c * siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / (b : ℝ) ^ m by ring]
    have h₀ := abs_nonneg (deriv (fun ν' => condMeanZ4 b 0 m ν' t x y) ν)
    have h₁ : 0 ≤ (b : ℝ) ^ m *
        ∑ k, |condMeanZ4 b 0 m ν t (x + unitVec k) y - condMeanZ4 b 0 m ν t x y| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith only [hh, h₀, h₁]
  have hcol (y : Site) :
      refInvDerivTZ4 b m ν t y = ((((b ^ m : ℕ) : ℝ)) ^ 2)⁻¹ *
        ∑' x, condMeanZ4 b 0 m ν t x 0 * condMeanZ4 b 0 m ν t x y := by
    simpa only [refInvDerivTZ4, sub_zero, Nat.cast_pow, mul_comm (condMeanZ4 b 0 m ν t _ y)] using
      (hcon y 0).2.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hrow' (x : Site) :
      HasSum (condMeanZ4 b 0 m ν t x) (((b ^ m : ℕ) : ℝ)⁻¹ * (1 + t * tau b m)⁻¹) := by
    simpa only [Nat.cast_pow, mul_comm t (tau b m)] using hrow x
  obtain ⟨hprofS, hprofT⟩ :=
    profile_total (s := b ^ m) (by positivity) hc (inv_ne_zero hden.ne') hJ hrow' hMassTot hcol
  have hν₁ : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have ht₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdiag : |refCovKernelZ4 b m 1 0 0| ≤ A := by
    have H₀ := (hg b hb ho m 1 hν₁ 0 ht₀).2.2.2.2.2.2.2.1 0
    simpa only [siteNorm, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero, add_zero, one_pow, div_one] using H₀
  have hCov (x : Site) := covariance_derivative m hν ht.1 hinteg.1
    ((h3 b hb ho m 1 hν₁).1 0 ht₀).1 hdiag x
  have hM := mass_moment_differentiable h2 hb ho m hν ht
  obtain ⟨d, hd, hMd⟩ := hmass b hb ho m ν hν t ht
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (1 / 2 : ℝ) 2) ν := uniqueDiffOn_Icc (by norm_num) ν hν
  have he := (hM.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)
  refine ⟨hinteg, fun x => ⟨htInv x, hνInv x⟩, hInvTot, hMassTot, hNuTot, hprofS, hprofT,
    fun x => ⟨(hCov x).1, (hCov x).2.trans (by linarith only [hB, hD])⟩,
    weighted_summable hA.le hc (hνDec ν hν),
    (hstiff b hb ho m ν hν t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hA, hD]) (sq_nonneg _)),
    weighted_summable hA.le hc htDec, hM, ?_⟩
  rw [he]
  exact hMd.trans (by linarith only [hA, hB])

end Phi44.Proofs
