module

public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Bounds
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Trace
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.JetTrace

/-!
# Moments and the initial trace of the KPZ flow

For the flow of (2.2) from a continuous periodic height `h`, the moments of `sup_x |H_t(x)|`
are bounded down to time zero, and `sup_x |H_t - h|` tends to zero in every finite moment as
`t ↓ 0`. For smooth `h` the same holds for every spatial derivative. These estimates are used
in (2.4) and (2.5) (Proposition 5.1).
-/

namespace KPZ.Foundations

/-- Uniform moments and convergence at time zero for the flow of (2.2). -/
public theorem smoothStart : SmoothStart.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh p
  refine ⟨?_, SmoothStart.height_moments (η := η) hd hv hdl hlt hξ hh p, ?_⟩
  · intro hs j
    exact ⟨SmoothStart.jet_moments (η := η) hd hv hdl hlt hξ hh hs j p,
      fun hp => SmoothStart.jet_trace (η := η) hd hv hdl hlt hξ hh hs p hp j⟩
  · intro hp
    exact SmoothStart.height_trace (η := η) hd hv hdl hlt hξ hh p (Nat.ne_of_gt hp)

end KPZ.Foundations
