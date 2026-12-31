module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.S5.Infrared.Threshold
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Threshold.Finite
import Phi44Eps.Proofs.S5.UniformLimit.Susceptibility

/-!
# The susceptibility at the critical mass (Proposition 5.10(ii))

Paper `paper/phi44eps.tex`, lines 1105 and 1119. The set of masses with `χ < ∞` is open, so it does not contain its infimum `λ_c`, and `χ(λ)` increases to `χ(λ_c) = ∞` as `λ ↓ λ_c`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Threshold

variable {ε : ℝ} {g : ℝ≥0∞}

/-- `λ_c` is a mass of the model: `b_c > 0` if `g = ∞`. -/
theorem isFerroParam_criticalMass (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : IsFerroParam g (-criticalMass ε g) :=
  ⟨hg, fun ht => ((susceptibilityThresholdFinite ε hε g hg).2.2.2 ht).1⟩

/-- Masses near a mass of the model are masses of the model. -/
theorem eventually_isFerroParam {lam : ℝ} (h : IsFerroParam g (-lam)) : ∀ᶠ l in 𝓝 lam, IsFerroParam g (-l) := by
  by_cases ht : g = ⊤
  · filter_upwards [eventually_lt_nhds (neg_pos.1 (h.2 ht))] with l hl
    exact ⟨h.1, fun _ => neg_pos.2 hl⟩
  · exact .of_forall fun l => ⟨h.1, fun h' => absurd h' ht⟩

/-- `χ(λ_c) = ∞`. -/
theorem susceptibility_criticalMass (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : susceptibility ε g (criticalMass ε g) 0 = ⊤ := by
  by_contra hne
  have hgb := isFerroParam_criticalMass hε hg
  have hev := eventually_isFerroParam hgb
  have hcont : Tendsto (fun lam : ℝ => chiTop ε g lam ⊤) (𝓝 (criticalMass ε g)) (𝓝 (chiTop ε g (criticalMass ε g) ⊤)) := by
    refine (susceptibilityContinuous.2 ε hε g (criticalMass ε g, ⊤) ⟨hgb, ENNReal.zero_lt_top⟩).tendsto.comp (f := fun lam : ℝ => (lam, (⊤ : ℝ≥0∞))) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left (⊤ : ℝ≥0∞)).tendsto _, hev.mono fun l hl => ⟨hl, ENNReal.zero_lt_top⟩⟩
  simp only [chiTop_top] at hcont
  obtain ⟨l, hl, hlt⟩ := (((hcont.eventually_lt_const (lt_top_iff_ne_top.2 hne)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Iio (criticalMass ε g) ∈ 𝓝[<] criticalMass ε g)).exists
  exact absurd hlt (csInf_le (susceptibilityThresholdFinite ε hε g hg).2.1 hl).not_gt

end Threshold

open Threshold

/-- **Proposition 5.10(ii)** (`p.ferro.crit`, line 1105). -/
theorem susceptibilityThresholdDivergence : Phi44Eps.SusceptibilityThreshold.partDivergence.Stmt := by
  intro ε hε g hg
  have hgb := isFerroParam_criticalMass hε hg
  have htop := susceptibility_criticalMass hε hg
  refine ⟨hgb, fun lam h hlt => Infrared.susceptibility_lt_top_of_criticalMass_lt hε h hlt, fun a ha a' ha' hle => ?_, ?_, htop⟩
  · have h := ((freeLawLimitsMonotone ε hε g a ⊤ ha ENNReal.zero_lt_top).2.2.2.2 ⊤ a' ENNReal.zero_lt_top le_rfl hle ha').1
    rwa [chiTop_top, chiTop_top] at h
  · have h := (freeLawLimitsMonotone ε hε g (criticalMass ε g) ⊤ hgb ENNReal.zero_lt_top).2.2.2.1
    have hR : Tendsto (fun _ : ℝ => (⊤ : ℝ≥0∞)) (𝓝[>] criticalMass ε g) (𝓝[≤] ⊤) := tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ => Set.self_mem_Iic⟩
    have hl : Tendsto (fun lam : ℝ => lam) (𝓝[>] criticalMass ε g) (𝓝[≥] criticalMass ε g) := nhdsWithin_mono _ Set.Ioi_subset_Ici_self
    have hin : Tendsto (fun lam : ℝ => ((⊤ : ℝ≥0∞), lam)) (𝓝[>] criticalMass ε g) (𝓝[≤] ⊤ ×ˢ 𝓝[≥] criticalMass ε g) := hR.prodMk hl
    have h1 := h.comp hin
    rw [chiTop_top, htop] at h1
    refine h1.congr fun lam => ?_
    exact chiTop_top ε g lam

end Phi44Eps.Proofs
