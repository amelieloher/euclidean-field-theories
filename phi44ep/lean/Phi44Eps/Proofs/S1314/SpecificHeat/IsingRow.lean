module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.Sources.Main

/-!
# Covariances of a spin and a pair in the Ising model

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5404–5418). In the Ising model the spins have the square `b = -λ`, also in a source (`ising_sq`). So a product of two spins is a Lipschitz function of them, and part (iii) of Lemma 5.5
gives `|cov_h(φ(v), φ(x)φ(y))| ≤ √b (G(v,x) + G(v,y))` (`abs_cov_pair_ising`), without the size of the source.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {ε lam R : ℝ} {k : Field}

private theorem top_eq (hR : 0 < R) (h : Field) : cutLawTop ε ⊤ lam (ENNReal.ofReal R) h = cutLaw ε ⊤ lam R h := by simp [cutLawTop, cutLaw, cutKernelTop, ENNReal.toReal_ofReal hR.le]

/-- The spins of the Ising model have the square `b`, also in a source. -/
theorem ising_sq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 0 < R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) (hk : IsSource k) : ∀ᵐ φ ∂cutLaw ε ⊤ lam R k, ∀ x, φ x ^ 2 = -lam := by
  have hg : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hχ' : chiTop ε ⊤ lam (ENNReal.ofReal R) < ⊤ := by rwa [chiTop_ofReal ε ⊤ lam hR]
  obtain ⟨a, ha⟩ := hk
  have ha0 : 0 ≤ a := by
    have h1 := (abs_nonneg _).trans (ha 0)
    have h2 : 0 ≤ siteNorm 0 := norm_nonneg _
    rw [pow_one] at h1
    exact nonneg_of_mul_nonneg_left h1 (by linarith)
  -- the sources with finite support
  let q (n : ℕ) : Field := fun x => open Classical in if siteNorm x ≤ n then k x else 0
  have hq (n : ℕ) : HasGrowth a 1 (q n) := fun x => by
    simp only [q]
    split_ifs
    · exact ha x
    · rw [abs_zero]; exact (abs_nonneg _).trans (ha x)
  have hqf (n : ℕ) : (q n).support.Finite := by
    refine (Transfer.finite_sites n).subset fun x hx => ?_
    by_contra h
    exact hx (by simp only [q]; exact ite_eq_right h)
  have h0 := ((secondMomentBound ε hε ⊤ lam (ENNReal.ofReal R) hg hR').1 rfl).2
  have h1 (n : ℕ) : ∀ᵐ φ ∂cutLawTop ε ⊤ lam (ENNReal.ofReal R) (q n), ∀ x, φ x ^ 2 = -lam := by
    have h := (sourceWeight.2 ε hε ⊤ lam (ENNReal.ofReal R) 0 (q n) hg hR' (.inl (by simp)) (hqf n)).2.2
    rw [zero_add] at h
    rw [h]
    exact (tilted_absolutelyContinuous _ _).ae_le h0
  have hlim := (sourceContinuous ε hε ⊤ lam (ENNReal.ofReal R) hg hR' ENNReal.ofReal_lt_top hχ' ℕ atTop q k a 1 (.of_forall hq) ha fun x => ?_).2
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (siteNorm x)] with n hn
    simp only [q]
    rw [ite_eq_left hn]
  rw [← top_eq hR, ae_all_iff]
  intro x
  let F : (({x} : Finset Site) → ℝ) → ℝ := fun z => (z ⟨x, mem_singleton_self x⟩ ^ 2 + lam) ^ 2
  obtain ⟨i1, -, i2⟩ := hlim {x} F (by fun_prop) (OneSite.expBounded_pow (OneSite.expBounded_add (OneSite.expBounded_pow (OneSite.expBounded_apply _) 2) (expBounded_const lam)) 2)
  · have i3 : ∫ φ, F (restrictTo {x} φ) ∂cutLawTop ε ⊤ lam (ENNReal.ofReal R) k = 0 := by
      refine tendsto_nhds_unique i2 (tendsto_const_nhds.congr fun n => ?_)
      rw [integral_congr_ae (g := fun _ => 0), integral_zero]
      filter_upwards [h1 n] with φ hφ
      simp [F, restrictTo, hφ x]
    have i4 := (integral_eq_zero_iff_of_nonneg (fun φ => sq_nonneg _) i1).1 i3
    filter_upwards [i4] with φ hφ
    have : φ x ^ 2 + lam = 0 := pow_eq_zero_iff two_ne_zero |>.1 hφ
    linarith

/-- The covariance of a spin and a product of two spins. -/
theorem abs_cov_pair_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 0 < R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) (hk : IsSource k) (v x y : Site) :
    |cov[fun φ => φ v, fun φ => φ x * φ y; cutLaw ε ⊤ lam R k]| ≤ √(-lam) * (pairMoment (cutLaw ε ⊤ lam R 0) v x + pairMoment (cutLaw ε ⊤ lam R 0) v y) := by
  classical
  have hg : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hχ' : chiTop ε ⊤ lam (ENNReal.ofReal R) < ⊤ := by rwa [chiTop_ofReal ε ⊤ lam hR]
  have hsq := ising_sq hε hlam hR hχ hk
  obtain ⟨a, ha⟩ := hk
  obtain ⟨-, -, -, -, hdom, hlip, -⟩ := arbitraryFieldLattice ε hε ⊤ lam (ENNReal.ofReal R) k hg hR' (.inr ⟨ENNReal.ofReal_lt_top, hχ', a, 1, ha⟩)
  rw [top_eq hR, top_eq hR] at hdom
  rw [top_eq hR] at hlip
  set β := √(-lam) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  let c (t : ℝ) : ℝ := max (-β) (min β t)
  have hc1 (t : ℝ) : |c t| ≤ β := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc2 (s t : ℝ) : |c s - c t| ≤ |s - t| := (abs_max_sub_max_le_max (-β) (min β s) (-β) (min β t)).trans ((max_le (by simp) le_rfl : max |(-β) - -β| |min β s - min β t| ≤ |min β s - min β t|).trans ((abs_min_sub_min_le_max β s β t).trans (by simp)))
  have hc3 {t : ℝ} (ht : t ^ 2 = -lam) : c t = t := by
    have h : |t| ≤ β := by rw [hβ, ← ht, Real.sqrt_sq_eq_abs]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    simp only [c]
    rw [min_eq_right h2, max_eq_right h1]
  have h := (hlip {v, x, y} (fun φ => φ v) (fun φ => c (φ x) * c (φ y)) (fun z => if z = v then 1 else 0) (fun z => β * ((if z = x then 1 else 0) + if z = y then 1 else 0)) (fun φ φ' => ?_) fun φ φ' => ?_).2.2
  · have e : (fun φ : Field => φ x * φ y) =ᵐ[cutLaw ε ⊤ lam R k] fun φ => c (φ x) * c (φ y) := by
      filter_upwards [hsq] with φ hφ
      rw [hc3 (hφ x), hc3 (hφ y)]
    have e2 : cov[fun φ => φ v, fun φ => φ x * φ y; cutLaw ε ⊤ lam R k] = cov[fun φ => φ v, fun φ => c (φ x) * c (φ y); cutLaw ε ⊤ lam R k] := by
      rw [covariance, covariance, integral_congr_ae e]
      refine integral_congr_ae ?_
      filter_upwards [e] with φ hφ
      rw [hφ]
    rw [e2]
    refine h.trans ?_
    simp only [ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero]
    rw [Finset.sum_ite_eq' _ v, ite_eq_left (by simp)]
    simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    rw [Finset.sum_ite_eq' _ x, Finset.sum_ite_eq' _ y, ite_eq_left (by simp), ite_eq_left (by simp)]
    have h1 := mul_le_mul_of_nonneg_left (hdom v x).2 hβ0
    have h2 := mul_le_mul_of_nonneg_left (hdom v y).2 hβ0
    linarith
  · simp
  · have e : c (φ x) * c (φ y) - c (φ' x) * c (φ' y) = (c (φ x) - c (φ' x)) * c (φ y) + c (φ' x) * (c (φ y) - c (φ' y)) := by ring
    have h1 : ∑ z ∈ {v, x, y}, β * ((if z = x then 1 else 0) + if z = y then 1 else 0) * |φ z - φ' z| = β * |φ x - φ' x| + β * |φ y - φ' y| := by
      simp only [mul_add, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_add_distrib]
      rw [Finset.sum_ite_eq' _ x, Finset.sum_ite_eq' _ y, ite_eq_left (by simp), ite_eq_left (by simp)]
    rw [h1, e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul (hc1 _) (hc2 _ _) (abs_nonneg _) hβ0
    · rw [abs_mul]
      exact mul_le_mul (hc1 _) (hc2 _ _) (abs_nonneg _) hβ0

end Phi44Eps.Proofs.SpecificHeat
