module

public import Phi44Eps.Statements.S15.ResponseStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Phi44Eps.Proofs.S15.CorrelationLimit.Main
import Phi44Eps.Proofs.S15.Rate.Torus
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility

/-!
# The length `L(κ)` of the critical dynamics

Paper `paper/phi44eps.tex`, Step 3 of the proof of Lemma 15.10 (lines 5922–5929). The two inequalities `L(κ')^{-α} - L(κ)^{-α} ≥ κ' - κ` and `κ L(κ)^α ≤ κ' L(κ')^α` for `κ ≤ κ'` pass from the tori to the critical limit (`length_facts`), and they
imply that `L(κ)^α` is strictly decreasing and continuous.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.RateDependence

/-- The first inequality gives strict monotonicity. -/
private theorem strictAnti_of_gap {S : ℝ → ℝ} (hS : ∀ κ, 0 < κ → 0 < S κ) (hgap : ∀ κ κ', 0 < κ → κ ≤ κ' → S κ' * (1 + (κ' - κ) * S κ) ≤ S κ) : StrictAntiOn S (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
  refine lt_of_lt_of_le ?_ (hgap κ κ' hκ h.le)
  exact lt_mul_of_one_lt_right (hS κ' hκ') (lt_add_of_pos_right _ (mul_pos (sub_pos.2 h) (hS κ hκ)))

/-- With the second one the function is continuous. -/
private theorem continuousOn_of_monotone {S : ℝ → ℝ} (hS : AntitoneOn S (Set.Ioi 0)) (hm : MonotoneOn (fun κ => κ * S κ) (Set.Ioi 0)) : ContinuousOn S (Set.Ioi 0) := fun κ₀ hκ₀ => by
  have h0 : 0 < κ₀ := hκ₀
  have h1 : Tendsto (fun κ : ℝ => κ₀ * S κ₀ / κ) (𝓝 κ₀) (𝓝 (S κ₀)) := by
    have h2 : Tendsto (fun κ : ℝ => κ₀ * S κ₀ / κ) (𝓝 κ₀) (𝓝 (κ₀ * S κ₀ / κ₀)) := tendsto_const_nhds.div tendsto_id h0.ne'
    rwa [mul_div_cancel_left₀ _ h0.ne'] at h2
  have hlo := (tendsto_const_nhds (x := S κ₀)).min h1
  have hhi := (tendsto_const_nhds (x := S κ₀)).max h1
  rw [min_self] at hlo
  rw [max_self] at hhi
  refine ContinuousAt.continuousWithinAt (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_)
  · filter_upwards [Ioi_mem_nhds h0] with κ hκ
    rcases le_total κ₀ κ with h | h
    · refine (min_le_right _ _).trans ((div_le_iff₀ hκ).2 ?_)
      rw [mul_comm (S κ)]
      exact hm hκ₀ hκ h
    · exact (min_le_left _ _).trans (hS hκ hκ₀ h)
  · filter_upwards [Ioi_mem_nhds h0] with κ hκ
    rcases le_total κ₀ κ with h | h
    · exact (hS hκ₀ hκ h).trans (le_max_left _ _)
    · refine le_trans ((le_div_iff₀ hκ).2 ?_) (le_max_right _ _)
      rw [mul_comm (S κ)]
      exact hm hκ hκ₀ h

variable {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}

/-- `L(κ)` is a power of the sum of the response kernel. -/
theorem relaxLength_eq (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsCriticalDynamics ε g W φ P) {κ : ℝ} (hκ : 0 < κ) :
    0 < ∑' x, responseKernel φ P κ 0 x ∧ relaxLength ε φ P κ = (∑' x, responseKernel φ P κ 0 x) ^ (1 / alphaExp ε) := by
  have h := (responseKernelCritical ε hε g hg hg' Ω P W φ hφ κ hκ).2
  obtain ⟨-, h2, h3⟩ := mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ
  refine ⟨h.sum_pos, ?_⟩
  have hL0 : 0 ≤ relaxLength ε φ P κ := by
    rw [relaxLength, invMobility, h2]
    exact Real.rpow_nonneg (mul_nonneg hκ.le (inv_nonneg.2 (mul_pos hκ h.sum_pos).le)) _
  rw [← h3, ← Real.rpow_mul hL0, mul_one_div_cancel (alphaExp_pos hε).ne', Real.rpow_one]

/-- The function `L(κ)` of the critical dynamics is continuous and strictly decreasing, and `κ L(κ)^α` is nondecreasing. -/
theorem length_facts (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsCriticalDynamics ε g W φ P) :
    ContinuousOn (relaxLength ε φ P) (Set.Ioi 0) ∧ StrictAntiOn (relaxLength ε φ P) (Set.Ioi 0) ∧ MonotoneOn (fun κ => κ * relaxLength ε φ P κ ^ alphaExp ε) (Set.Ioi 0) := by
  let S : ℝ → ℝ := fun κ => ∑' x, responseKernel φ P κ 0 x
  have hL (κ : ℝ) (hκ : 0 < κ) := relaxLength_eq hε hg hg' hφ hκ
  have hlim (κ : ℝ) (hκ : 0 < κ) := (responseLimits ε hε g hg hg' Ω P W φ hφ κ hκ).1
  have hα : 0 < 1 / alphaExp ε := one_div_pos.2 (alphaExp_pos hε)
  have hgap (κ κ' : ℝ) (hκ : 0 < κ) (h : κ ≤ κ') : S κ' * (1 + (κ' - κ) * S κ) ≤ S κ := by
    refine le_of_tendsto_of_tendsto' ((hlim κ' (hκ.trans_le h)).mul (((hlim κ hκ).const_mul (κ' - κ)).const_add 1)) (hlim κ hκ) fun q => ?_
    exact torus_gap hε hg hg' q.1 hκ h
  have hanti := strictAnti_of_gap (fun κ hκ => (hL κ hκ).1) hgap
  have hmono : MonotoneOn (fun κ => κ * S κ) (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
    refine le_of_tendsto_of_tendsto' ((hlim κ hκ).const_mul κ) ((hlim κ' hκ').const_mul κ') fun q => ?_
    have h1 := (responseRateDependenceTorus ε hε g hg hg' q.1 q.2).2.2 hκ hκ' h
    have h2 (κ : ℝ) (hκ : 0 < κ) : (torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2) ^ (1 / alphaExp ε)) ^ alphaExp ε = torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2) := by
      rw [← Real.rpow_mul (torusSpinResponse_nonneg hε hg hg' q.1 (zeroWave q.2) hκ), one_div_mul_cancel (alphaExp_pos hε).ne', Real.rpow_one]
    simp only [responseLength] at h1
    rwa [h2 κ hκ, h2 κ' hκ'] at h1
  refine ⟨?_, fun κ hκ κ' hκ' h => ?_, fun κ hκ κ' hκ' h => ?_⟩
  · exact ((continuousOn_of_monotone hanti.antitoneOn hmono).rpow_const fun κ _ => .inr hα.le).congr fun κ hκ => (hL κ hκ).2
  · rw [(hL κ hκ).2, (hL κ' hκ').2]
    exact Real.rpow_lt_rpow (hL κ' hκ').1.le (hanti hκ hκ' h) hα
  · have h2 (κ : ℝ) (hκ : 0 < κ) := (mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ).2.2
    simp only [h2 κ hκ, h2 κ' hκ']
    exact hmono hκ hκ' h

end Phi44Eps.Proofs.RateDependence
