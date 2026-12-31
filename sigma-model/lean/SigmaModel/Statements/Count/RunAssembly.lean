module

public import SigmaModel.Statements.Count.Runs
public import SigmaModel.Statements.Count.Rule

/-! # Assemble the actual Count runs (L7060, L7094–L7108) -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

theorem countRuns (hg : CountRunGeometry.Stmt) (hr : CountRunRecursion.Stmt)
    (hm : CountRunMassIdentity.Stmt) (hd : CountRunDistance.Stmt) : CountRuns.Stmt := by
  intro n hn φ hφ Cl hCl L hL he T V hT hV σ C hC hcoef all e v h hA
    H P Dlog W Kc C₀ hH hC₀ hRestore
  obtain ⟨w, hw, hg⟩ := hg n L hn hL φ hφ H (max C₀ C) hH (hC₀.trans (le_max_left ..))
  refine ⟨w, hw, fun D hD hl => ⟨(hg D hD hl).mono (le_max_left ..), ?_⟩⟩
  intro β hβ N s hN b b' Y Y' hb hb' hrange hprefix
  have hR := hr n hn φ hφ Cl hCl L hL he T V hT hV σ C hC hcoef all e v h hA
    H P Dlog W Kc C₀ hH hC₀ hRestore D hD w hw hl (hg D hD hl) β hβ hN b b' Y Y'
    hb hb' hrange hprefix
  obtain ⟨p, q, hp, hq, hpObs, hqObs⟩ := hR
  refine ⟨p, q, hp, hq, fun i hi => ⟨(hrange i hi).1, (hrange i hi).2.1⟩, ?_, ?_⟩
  · intro j hj
    have hpj := hp.admitted j hj
    have hqj := hq.admitted j hj
    have hTs : T.formal.sym = turnCodes := hT.2.2.1
    have hVs : V.formal.sym = turnCodes := hV.2.2.1
    rw [hTs] at hpj
    rw [hVs] at hqj
    have hγ : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg (by linarith)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega)))) (by positivity)
    have hsH : 1 < stepH n L H (s.N - (s.N - j)) := by
      unfold stepH
      linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (s.N - (s.N - j)))]
    have hδ : 0 < s.δ (s.N - j) := by
      unfold StepScales.δ stepDelta
      change 0 < Real.log (stepH n L H (s.N - (s.N - j))) ^ Dlog /
        stepH n L H (s.N - (s.N - j)) ^ 3
      have := Real.log_pos hsH
      positivity
    have hω : 0 < s.ω (s.N - j) := Real.exp_pos _
    have hh := hd _ _ _ hδ hω _ _ _ hpj hqj
    have hj' : j ≤ s.N := hj.le
    simp only [CountRemainder.atLevel, StepScales.M, StepScales.u, StepScales.δ, StepScales.ω,
      Nat.sub_sub_self hj'] at hh
    exact hh
  · exact hm n hn φ hφ Cl hCl L hL he T V hT hV σ C hC hcoef all e v h hA
      H P Dlog W Kc C₀ hH hC₀ hRestore D hD w hw hl (hg D hD hl) β hβ hN b b' Y Y'
      hb hb' hrange hprefix p q hpObs hqObs

end SigmaModel
