module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S1314.SpecificHeat.Energy
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingRow
import Phi44Eps.Proofs.S1314.SpecificHeat.StartTorus
import Phi44Eps.Proofs.S1314.SpecificHeat.TorusData
import Phi44Eps.Proofs.S15.Poincare.Scales
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S7.Mass.Proof
import Phi44Eps.Proofs.S7.Start.Parameters
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The conditional variance per volume at the length `R_*`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 5 (line 5405): `I(R_*) ≤ C` on large tori, with a constant that depends on `g` and `R_*` only (`exists_start`). The susceptibility at `R_*` and the mass are bounded there by e.flow.mass.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- The row sum of the kernel of the energy of the Ising model. -/
private theorem exists_slope_sum : ∃ S : ℝ, 0 ≤ S ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∑' w, |PressureSecond.slopeKernel ε ⊤ w| ≤ S := by
  obtain ⟨c, hc, C, h⟩ := kineticKernelBounds
  refine ⟨2 * |C|, by positivity, fun ε hε => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := h ε hε |>.2
  have h3 := (kernelRowSums ε hε).1
  have h4 := (hasSum_ite_eq (0 : Site) (2 * kineticKernel ε 0)).sub h3
  rw [sub_zero] at h4
  have e : (fun w => |PressureSecond.slopeKernel ε ⊤ w|) = fun w : Site => (if w = 0 then 2 * kineticKernel ε 0 else 0) - kineticKernel ε w := by
    funext w
    have e1 : PressureSecond.slopeKernel ε ⊤ w = -kineticKernel ε w := by
      rw [PressureSecond.slopeKernel, ite_eq_left rfl]
      simp [cutInteraction, interactionKernel, cutKernelTop]
    rw [e1, abs_neg]
    by_cases hw : w = 0
    · subst hw
      rw [ite_eq_left rfl, abs_of_pos (hc.trans_le h1)]
      ring
    · have h5 := ((h ε hε).1 w hw).1
      have h6 : 0 ≤ c * siteNorm w ^ (-3 - alphaExp ε) := mul_nonneg hc.le (Real.rpow_nonneg (FiniteSet.siteNorm_nonneg w) _)
      rw [ite_eq_right hw, abs_of_nonpos (by linarith), zero_sub]
  rw [e, h4.tsum_eq]
  linarith [le_abs_self C]

/-- **The start**: the mean conditional variance of the energy per volume at the length `R₀`. -/
theorem exists_start {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {g : ℝ≥0∞} (hg : 0 < g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε lam : ℝ), 0 < ε → IsFlowParam ε g lam → cutSusceptibility ε g lam R₀ < ⊤ →
    |runningMass ε g lam R₀ - 1| ≤ 1 / 10 → ∀ᶠ n : ℕ in atTop, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * meanCondCov (n + 1) ε g lam R₀ ⊤ 0 (energy (n + 1) ε g lam) (energy (n + 1) ε g lam) ≤ B := by
  have hR : 0 < R₀ := by linarith
  obtain ⟨L, hL, hχb⟩ := FixedLength.exists_chi_bounds hR
  have hL0 : 0 < L := by linarith
  have hchi {ε lam : ℝ} (hp : IsFlowParam ε g lam) (hχ : cutSusceptibility ε g lam R₀ < ⊤) (hy : |runningMass ε g lam R₀ - 1| ≤ 1 / 10) :
      ∀ᶠ n : ℕ in atTop, ∑ x, twoPoint (torusCutLaw (n + 1) ε g lam R₀ 0) x ≤ L + 1 := by
    have h1 := eventually_chi_le (ε := ε) ⟨hp.1, by linarith [hp.2.1]⟩ hp.2.2 (ENNReal.ofReal_pos.2 hR) (by rwa [chiTop_ofReal ε g lam hR])
    filter_upwards [h1] with n hn
    rw [chiTop_ofReal ε g lam hR] at hn
    simp only [ObsLaws.cutLawTop_ofReal hR] at hn
    exact hn.trans (by simpa only [cutChi, add_le_add_iff_right] using (hχb ε g lam hp hy).2)
  have hmean {ε lam : ℝ} (hp : IsFlowParam ε g lam) (hχ : cutSusceptibility ε g lam R₀ < ⊤) (hy : |runningMass ε g lam R₀ - 1| ≤ 1 / 10) :
      0 ≤ twoPoint (cutLaw ε g lam R₀ 0) 0 ∧ twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ L := by
    obtain ⟨h1, h2⟩ := FixedLength.twoPoint_cut hp hR hχ
    exact ⟨h1 0, (le_hasSum h2 0 fun z _ => h1 z).trans (hχb ε g lam hp hy).2⟩
  have hdiv (n : ℕ) {E V : ℝ} (h : V ≤ E * ((n + 1 : ℕ) : ℝ) ^ 3) : (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * V ≤ E := by
    have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
    rwa [inv_mul_le_iff₀ h0, mul_comm]
  rcases eq_or_ne g ⊤ with rfl | hgt
  · obtain ⟨S, hS, hsum⟩ := exists_slope_sum
    set ℓ := ToIsing.shortLength L with hℓ
    have hℓ0 : 0 < ℓ := ToIsing.shortLength_pos hL0
    have hℓ1 : ℓ < 1 := ToIsing.shortLength_lt_one hL0
    refine ⟨Real.exp ((L + 1) * ℓ ^ (-2 : ℝ)) * (2 * (2 * S) ^ 2), by positivity, fun ε lam hε hp hχ hy => ?_⟩
    have hε' : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨hε, by linarith [hp.2.1]⟩
    have hε'' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.le, hε'.2⟩
    have hlam : lam < 0 := neg_pos.1 (hp.2.2.2 rfl)
    have hb : -lam ≤ L := by
      have hP : IsProbabilityMeasure (cutLaw ε ⊤ lam R₀ 0) := (LogZ.cutLaw_exists hε'' hp.2.2 hR hχ (h := 0) ⟨0, fun x => by simp⟩).2.1
      refine le_trans (le_of_eq ?_) (hmean hp hχ hy).2
      have h1 : (fun φ : Field => φ 0 * φ 0) =ᵐ[cutLaw ε ⊤ lam R₀ 0] fun _ => -lam := by
        filter_upwards [ising_sq hε'' hlam hR hχ ⟨0, fun y => by simp⟩] with φ hφ
        rw [← hφ 0, pow_two]
      rw [twoPoint, integral_congr_ae h1]
      simp
    have hd : cutMass ε ℓ ≤ ℓ ^ (-2 : ℝ) := (ToIsing.cutMass_le hε'' hℓ0).trans (Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1.le (by rw [alphaExp]; linarith [hε'.2]))
    have hd0 := (Poincare.cutMass_pos hε'.2 hℓ0).le
    filter_upwards [hchi hp hχ hy] with n hn
    refine hdiv n ((meanCondCov_energy_ising hε' hL0 hlam hb hR₀).trans ?_)
    have hK : ∑ u, |energyKernel (n + 1) ε ⊤ u| ≤ S := (sum_abs_energyKernel_le hε'').trans (hsum ε hε'')
    have hK0 : 0 ≤ ∑ u, |energyKernel (n + 1) ε ⊤ u| := sum_nonneg fun _ _ => abs_nonneg _
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul hn hd hd0 (by linarith))) ?_ (by positivity) (Real.exp_pos _).le
    gcongr
  · have hG : 0 < g.toReal := ENNReal.toReal_pos hg.ne' hgt
    set A := L + 1 + 3 * g.toReal * L with hA
    refine ⟨Real.exp ((L + 1) * (1 + A)) * (A / g.toReal + 1 / √g.toReal), by positivity, fun ε lam hε hp hχ hy => ?_⟩
    have hε' : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨hε, by linarith [hp.2.1]⟩
    obtain ⟨-, h1, h2, h3⟩ := massComparison ε g lam R₀ hp hgt.lt_top hR hχ
    obtain ⟨m1, m2⟩ := hmean hp hχ hy
    have hχ1 : 1 / cutChi ε g lam R₀ ≤ L := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hL0 (hχb ε g lam hp hy).1
    have hd0 := (Poincare.cutMass_pos hε'.2 hR).le
    have hd1 : cutMass ε R₀ ≤ 1 := (ToIsing.cutMass_le ⟨hε.le, hε'.2⟩ hR).trans (Real.rpow_le_one_of_one_le_of_nonpos hR₀ (by rw [alphaExp]; linarith))
    have h4 : 0 < 1 / cutChi ε g lam R₀ := by positivity
    have h5 : g.toReal * twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ g.toReal * L := mul_le_mul_of_nonneg_left m2 hG.le
    have h6 : 0 ≤ g.toReal * twoPoint (cutLaw ε g lam R₀ 0) 0 := mul_nonneg hG.le m1
    have hlam : |lam| ≤ A := by
      rw [abs_le]
      constructor <;> nlinarith
    filter_upwards [hchi hp hχ hy] with n hn
    refine hdiv n ((meanCondCov_energy_finite hε' hg hgt.lt_top hR).trans ?_)
    have h7 : Real.exp ((∑ x, twoPoint (torusCutLaw (n + 1) ε g lam R₀ 0) x) * (1 + |lam|)) ≤ Real.exp ((L + 1) * (1 + A)) :=
      Real.exp_le_exp.2 (mul_le_mul hn (by linarith) (by positivity) (by linarith))
    have h8 : max (-lam) 0 / g.toReal ≤ A / g.toReal := div_le_div_of_nonneg_right (max_le ((neg_le_abs lam).trans hlam) (by positivity)) hG.le
    rw [mul_comm (((n + 1 : ℕ) : ℝ) ^ 3), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul h7 (by linarith) ?_ (Real.exp_pos _).le) (by positivity)
    positivity

end Phi44Eps.Proofs.SpecificHeat
