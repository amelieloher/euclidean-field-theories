module

public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
public import Phi44Eps.Proofs.S1112.Coupling.LatticeDrift
public import Phi44Eps.Proofs.S1112.Innovation.Paths
import Phi44Eps.Proofs.S1112.Innovation.Main
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The observations of the critical field in the units of the length

Paper `paper/phi44eps.tex`, lines 3912–3920 and 3975–3980. The scaled observations `X_ℓ = (ℓR)^β h_{ℓR}` solve `X_ℓ = N_ℓ + ∫ ϱ(ℓ,s) B_s(X_s) ds`, where `N_ℓ = (ℓR)^β ζ̃_{ℓR}` is the scaled innovation (`ae_scaled_eq`), and
`E|X_ℓ(x)|` has a bound that does not depend on `ℓ` and `x` (`exists_nm_scaled_le`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation

variable {ε lam R : ℝ} {g : ℝ≥0∞}

/-- The path in the units of the length. -/
@[expose] noncomputable def scaleP (ε R : ℝ) (h : ℝ → Field) (l : ℝ) : Field := fun x => (l * R) ^ bexp ε * h (l * R) x

/-- The change of variables `u = sR` in the drift. -/
theorem drift_scale (hR : 0 < R) {l : ℝ} (hl : 0 < l) (h : ℝ → Field) (x : Site) :
    (l * R) ^ bexp ε * ∫ u in Ioi (l * R), driftAt ε g lam x (u, h u) = ∫ s, wt (bexp ε) l s * latB ε g lam R s (scaleP ε R h s) x := by
  have h1 := integral_comp_mul_right_Ioi (fun u => driftAt ε g lam x (u, h u)) l hR
  rw [smul_eq_mul] at h1
  have h2 (s : ℝ) : wt (bexp ε) l s * latB ε g lam R s (scaleP ε R h s) x = (Ioi l).indicator (fun s => (l * R) ^ bexp ε * R * driftAt ε g lam x (s * R, h (s * R))) s := by
    by_cases hs : l < s
    · have hs0 : 0 < s := hl.trans hs
      have hu : 0 < s * R := by positivity
      have e1 : (s * R) ^ (-bexp ε) • scaleP ε R h s = h (s * R) := by
        funext y
        rw [Pi.smul_apply, smul_eq_mul, scaleP, ← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [indicator_of_mem (mem_Ioi.2 hs), latB, e1, driftAt, rate, wt, ite_eq_left hs]
      have e2 : l ^ bexp ε * s ^ (-bexp ε - 1) * (s * R) ^ bexp ε = (l * R) ^ bexp ε * R / (s * R) := by
        rw [Real.mul_rpow hs0.le hR.le, Real.mul_rpow hl.le hR.le, Real.rpow_sub hs0, Real.rpow_neg hs0.le, Real.rpow_one]
        have : s ^ bexp ε ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp
      dsimp only
      linear_combination alphaExp ε * cutMass ε (s * R) * (∑' y, smoothingKernel (s * R) (x - y) * meanAt ε g lam y (s * R, h (s * R))) * e2
    · rw [indicator_of_notMem (show s ∉ Ioi l from hs), wt, ite_eq_right hs, zero_mul]
  simp only [h2]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, h1]
  field_simp

section Chain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}

private theorem iUnion_lengths : (⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1))) = Ioi 0 := by
  ext u
  simp only [mem_iUnion, mem_Ioi]
  exact ⟨fun ⟨n, hn⟩ => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hn, exists_nat_one_div_lt⟩

private theorem driftAt_obs {u : ℝ} (hu : 0 < u) {k : Field} (hk : k ∈ linearSources) (x : Site) : observationDrift ε g u k x = driftAt ε g (criticalMass ε g) x (u, k) := by
  simp only [driftAt, observationDrift, meanAt_eq hu hk, rate]
  ring

/-- The equation of the observations at almost every sample point. -/
private theorem ae_eq_innovation (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g)) (ch : IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x, H r ω x = innovation ε g H r ω x + ∫ u in Ioi r, driftAt ε g (criticalMass ε g) x (u, H u ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (1 / ((n : ℝ) + 1))), H u ω ∈ linearSources := ae_all_iff.2 fun n =>
    (ae_paths hε hgb le_rfl ch (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) 0).mono fun ω hω => hω.1.mono fun u hu => hu.1
  filter_upwards [h1] with ω hω r hr x
  have h2 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), H u ω ∈ linearSources := by
    rw [← iUnion_lengths, ae_restrict_iUnion_iff]
    exact hω
  have h3 : ∫ u in Ioi r, observationDrift ε g u (H u ω) x = ∫ u in Ioi r, driftAt ε g (criticalMass ε g) x (u, H u ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hr.le) h2, ae_restrict_mem measurableSet_Ioi] with u hu hur
    exact driftAt_obs (hr.trans hur) hu x
  rw [innovation, h3, sub_add_cancel]

/-- **The equation of the scaled observations.** -/
theorem ae_scaled_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g)) (ch : IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P) (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∀ l : ℝ, 1 ≤ l → ∀ x, scaleP ε R (fun r => H r ω) l x =
      scaleP ε R (fun r => innovation ε g H r ω) l x + ∫ s, wt (bexp ε) l s * latB ε g (criticalMass ε g) R s (scaleP ε R (fun r => H r ω) s) x := by
  filter_upwards [ae_eq_innovation hε hgb ch] with ω hω l hl x
  have hl0 : 0 < l := by linarith
  rw [← drift_scale hR hl0, scaleP, scaleP, ← mul_add, ← hω (l * R) (by positivity) x]

end Chain

/-- **The first moments of the scaled observations.** -/
theorem exists_nm_scaled_le : ∃ (A ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}, IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P →
    ∀ R : ℝ, 1 ≤ R → ∀ l : ℝ, 1 ≤ l → ∀ x, nm P 1 (fun ω => ‖scaleP ε R (fun r => H r ω) l x‖ₑ) ≤ ENNReal.ofReal A := by
  obtain ⟨C, ε₀, hε₀, h⟩ := criticalObservationMoments
  refine ⟨2 * Real.exp C, ε₀, hε₀, fun ε h0 h1 g hg Ω _ P φ H ch R hR l hl x => ?_⟩
  set r := l * R with hr
  have hr1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hl hR
  have hr0 : 0 < r := by linarith
  have e (s : ℝ) (hs : s ^ 2 = (r ^ bexp ε) ^ 2) : C * s ^ 2 * r ^ (-3 - alphaExp ε) = C := by
    have h2 : (r ^ bexp ε) ^ 2 * r ^ (-3 - alphaExp ε) = 1 := by
      rw [sq, ← Real.rpow_add hr0, ← Real.rpow_add hr0, bexp]
      convert Real.rpow_zero r using 2
      ring
    rw [hs, mul_assoc, h2, mul_one]
  obtain ⟨i1, b1⟩ := h ε h0 h1 g hg Ω P φ H ch (r ^ bexp ε) x r hr1
  obtain ⟨i2, b2⟩ := h ε h0 h1 g hg Ω P φ H ch (-r ^ bexp ε) x r hr1
  rw [e _ rfl] at b1
  rw [e _ (neg_sq _)] at b2
  refine nm_le_of_lintegral one_pos ?_
  simp only [ENNReal.rpow_one]
  have h3 (ω : Ω) : ‖scaleP ε R (fun r => H r ω) l x‖ₑ ≤ ENNReal.ofReal (Real.exp (r ^ bexp ε * H r ω x) + Real.exp (-r ^ bexp ε * H r ω x)) := by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    change |r ^ bexp ε * H r ω x| ≤ _
    rw [neg_mul]
    have p1 := Real.exp_pos (r ^ bexp ε * H r ω x)
    have p2 := Real.exp_pos (-(r ^ bexp ε * H r ω x))
    have q1 := Real.add_one_le_exp (r ^ bexp ε * H r ω x)
    have q2 := Real.add_one_le_exp (-(r ^ bexp ε * H r ω x))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (lintegral_mono h3).trans ?_
  have i3 : Integrable (fun ω => Real.exp (r ^ bexp ε * H r ω x) + Real.exp (-r ^ bexp ε * H r ω x)) P := i1.add i2
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun ω => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := integral_add i1 i2
  refine h4.trans_le ?_
  linarith

end Phi44Eps.Proofs.ObsCoupling
