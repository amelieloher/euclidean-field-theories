module

public import SigmaModel.Proofs.Moves.RemainderTrace.Ward
public import SigmaModel.Proofs.Moves.RemainderTrace.PathSum
import SigmaModel.Proofs.Compact.Quartic.Taylor

/-! CompactRemainderTrace, P2:L1555–1574.
Combine the Ward cancellation, the quartic jets, and uniform path routing. -/

public section

namespace SigmaModel

open Compact CompactQuartic MovesRemainderTrace

theorem CompactRemainderTrace.proof : CompactRemainderTrace.Stmt := by
  intro n hn C c Cstar csp hC hc hCs hcsp
  obtain ⟨A, a, τ₀, hA, ha, hτ₀, hτ₀', hquartic⟩ :=
    CompactQuarticJets.proof n hn C c Cstar csp hC hc hCs hcsp
  obtain ⟨M, hM, hpath⟩ := cutoff_path_sum ha
  refine ⟨(n + 1) * A * M, τ₀, by positivity, hτ₀, hτ₀', ?_⟩
  intro R _ hR τ hτ hτ' U K hU hK hKbound q hq η hη
  have hs : ContDiffAt ℝ 2 (normalizedExtension (remainder K U))
      (fun x => (q x : Amb n)) :=
    (smooth_at_config (remainder_smooth hU K) hq).of_le (by simp)
  have hjet (x y : Site R R) (v w : Amb n) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |jet (remainder K U) q ![x,y] ![v,w]| ≤
        (A * τ ^ 2) * Real.exp (-a * siteDist x y) := by
    have hj := (hquartic R hR τ hτ hτ' U K hU hK hKbound).1 q hq τ hτ.le le_rfl
      (fun e => (hq e).le) 2 (by decide) (by decide) ![x,y] ![v,w] (by
        intro i
        fin_cases i <;> assumption)
    have hd : siteDist x y ≤ diameter (![x,y] : Fin 2 → Site R R) := by
      exact dist_le_diameter (![x,y] : Fin 2 → Site R R) 0 1
    refine hj.trans ?_
    norm_num
    gcongr
  have htrace := trace_ward_bound (remainder_invariant hU K) hq hs
    (show 0 ≤ A * τ ^ 2 by positivity) hjet η
  have hsum := hpath R n η q (fun x => (hη x).1)
  calc
    _ ≤ (n + 1) * (A * τ ^ 2) *
        (M * (cutoffPower η q + dirichlet η)) := htrace.trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

end SigmaModel
