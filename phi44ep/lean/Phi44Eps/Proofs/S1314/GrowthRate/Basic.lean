module

public import Phi44Eps.Statements.S1314.GrowthRate
public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Main

/-!
# The response in the weak region, and multiples of functions of the source

Paper `paper/phi44eps.tex`, lines 5050–5055 and 5158–5169. The first theorem collects what Lemma 8.1 and line 2322 say about `θ_{r,R}` for a law that is weak on `[r,R]`. The others say that a multiple of a
solution of e.therm.linear is a solution, and that a solution from the length `r₀` on is one from every later length on.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace GrowthRate

/-- The response of a law that is weak on `[r,R]` (Lemma 8.1 and line 2322). -/
theorem exists_response : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Icc r R) →
      0 < response ε g lam R r ∧ 0 < runningCoupling ε g lam R ∧ 0 < cutChi ε g lam R ∧ (c ≤ response ε g lam r r ∧ response ε g lam r r ≤ C) ∧
      ContinuousAt (fun S => Real.log (response ε g lam S r)) R ∧
      c * (R / r) ≤ response ε g lam R r ∧ response ε g lam R r ≤ C * (R / r) ^ (7 / 4 : ℝ) := by
  filter_upwards [insertionGrowth, responseLowerBound] with Cw h1 h2
  obtain ⟨c₁, hc₁, C₁, h1⟩ := h1
  obtain ⟨c₂, hc₂, C₂, h2⟩ := h2
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_⟩
  rintro K - ⟨⟨⟨e₁, he₁, h1⟩, e₂, he₂, h2⟩, -, -, hK⟩
  refine ⟨min (min e₁ e₂) (1 / 10), lt_min (lt_min he₁ he₂) (by norm_num), fun ε h0 hε g lam hgb r R hr hrR hw => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le (hK.trans hr)
  have hR0 : 0 < R := hr0.trans_le hrR
  obtain ⟨⟨a1, a2⟩, h1⟩ := h1 ε h0.le (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))) g lam hgb r R hr hrR hw
  obtain ⟨b1, b2, b3, -⟩ := h1 R ⟨hrR, le_rfl⟩
  obtain ⟨-, -, -, d1, d2⟩ := h2 ε h0.le (hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))) g lam hgb r R hr hrR hw
  have hs := shapeSeries ε g lam R ⟨h0.le, (hε.trans_le (min_le_right _ _)).le, hgb⟩ hR0 (hw R ⟨hrR, le_rfl⟩).chi_lt_top
  refine ⟨div_pos b2 b1.chi_pos, hs.coupling_pos, b1.chi_pos, ⟨(min_le_left _ _).trans a1, a2.trans (le_max_left _ _)⟩, b3.continuousAt, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans d1
  · exact d2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The norm of a multiple. -/
theorem jetNorm_mul (R a : ℝ) (T : SourceJet) (l : ℕ) : jetNorm ε R (fun l h q => a * T l h q) l = ENNReal.ofReal |a| * jetNorm ε R T l := by
  have h1 : ∀ v : Fin l → Space, formSup (jetForm ε R (fun l h q => a * T l h q) l) v = ENNReal.ofReal |a| * formSup (jetForm ε R T l) v := by
    intro v
    simp only [formSup, ENNReal.mul_iSup]
    refine iSup_congr fun x => iSup_congr fun h => iSup_congr fun _ => iSup_congr fun q => iSup_congr fun _ => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg a), jetForm, abs_mul, mul_div_assoc]
    rfl
  simp only [jetNorm, formNorm, h1]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun v => mul_left_comm _ _ _

/-- A multiple of a solution of e.therm.linear, from a later length on. -/
theorem isSourceSolution_mul {T : ℝ → SourceJet} {r₀ r R₁ : ℝ} (h : IsSourceSolution ε g lam T r₀ R₁) (hr : r₀ ≤ r) (a : ℝ) :
    IsSourceSolution ε g lam (fun R l h q => a * T R l h q) r R₁ := by
  have hI : Ico r R₁ ⊆ Ico r₀ R₁ := Ico_subset_Ico_left hr
  refine ⟨fun R hR => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl f hf q hq σ
    rw [(h.jet R (hI hR)).symm l hl f hf q hq σ]
  · intro l hl f hf q hq i u v b c hu hv
    rw [(h.jet R (hI hR)).linear l hl f hf q hq i u v b c hu hv]
    ring
  · intro l hl f hf q hq q' hq'
    exact ((h.jet R (hI hR)).deriv l hl f hf q hq q' hq').const_mul a
  · intro R hR l hl f hf q hq
    change a * _ = _ * (a * _)
    rw [h.even R (hI hR) l hl f hf q hq]
    ring
  · intro R hR b l hl f hf q hq
    change a * _ = a * _
    rw [h.invariant R (hI hR) b l hl f hf q hq]
  · intro R hR ψ hψ l hl f hf q hq
    exact (h.isLocal R (hI hR) ψ hψ l hl f hf q hq).const_mul a
  · intro l hl f hf q hq
    exact ((h.continuous l hl f hf q hq).mono hI).const_mul a
  · intro R hR l hl f hf q hq
    have h1 := (h.solves R (Ioo_subset_Ioo_left hr hR) l hl f hf q hq).const_mul a
    convert h1 using 1
    have e1 : jetTrace (flowKernel ε R) (fun l h q => a * T R l h q) l f q = a * jetTrace (flowKernel ε R) (T R) l f q := by
      rw [jetTrace, jetTrace, ← tsum_mul_left]
      exact tsum_congr fun p => mul_left_comm _ _ _
    have e2 : jetDrift (flowKernel ε R) (logZJet ε g lam R) (fun l h q => a * T R l h q) l f q = a * jetDrift (flowKernel ε R) (logZJet ε g lam R) (T R) l f q := by
      rw [jetDrift, jetDrift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun p => mul_left_comm _ _ _
    rw [e1, e2]
    ring
  · intro l hl R₂ hR₂
    obtain ⟨M, hM, h1⟩ := h.norm_bdd l hl R₂ hR₂
    refine ⟨ENNReal.ofReal |a| * M, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM, fun R hR => ?_⟩
    rw [jetNorm_mul]
    exact mul_le_mul_right (h1 R ⟨hr.trans hR.1, hR.2⟩) _

/-- `θ_R[·]` of a multiple. -/
theorem jetResponse_mul (R a : ℝ) (T : SourceJet) : jetResponse ε g lam R (fun l h q => a * T l h q) = a * jetResponse ε g lam R T := by
  rw [jetResponse, jetResponse, tsum_mul_left]
  ring

end GrowthRate

end Phi44Eps.Proofs
