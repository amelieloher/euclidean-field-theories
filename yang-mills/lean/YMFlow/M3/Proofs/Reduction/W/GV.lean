module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import YMFlow.Lib.Ward.RP1

/-!
(Copied from `YMFlow.M3.Proofs.Ward.GV` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`.)
# l.ward, helper: the vector fields of the gauge transformations, link by link

A space of fields with the links `Ix` and the gauge labels `GLab N`: for every link `k` and gauge label `φ` a vector field
`v k φ t` on the Lie algebra (`𝒟(A)φ` at `k`, a function of `A_k`), and `h k t = -log` of the Haar density at `k`. The
commutators of the fields and the divergence identity, for one lattice.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

/-! ## One lattice -/

theorem gaugeV_one (H : HaarChart N) (X : Lie N) : Lib.Ward.GaugeV_Reduction (Lib.Misc.sL) (Lib.Ward.vL X) (Lib.Ward.hL H X) := by
  have T : ∀ k t, Tendsto (Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))) (𝓝 0) (𝓝 (0 : Lie N)) := fun k t => Lib.Ward.tendsto_matActL _
  have cP : ∀ k t (n : WithTop ℕ∞), ContDiff ℝ n (Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) : Lie N → Lie N) :=
    fun k t n => (Lib.SUChart.matActLin _).contDiff
  have hsm : ∀ k t (n : ℕ), ContDiffAt ℝ n (Lib.Ward.hL H X k t) 0 := fun k t n => by
    refine ContDiffAt.comp (0 : Lie N) ?_ (cP k t n).contDiffAt
    rw [map_zero]; exact Lib.Ward.contDiffAt_logUps H n
  refine ⟨fun k φ t hk => Lib.Ward.vL_off X k φ t hk, fun k φ t n => Lib.Ward.vL_sm X k φ t n, fun k φ ψ t => Lib.Ward.vL_comm X k φ ψ t, hsm,
    fun k t => ?_⟩
  refine Lib.Ward.fderiv_eq_zero_of_even ?_
  filter_upwards [(T k t).eventually (Metric.ball_mem_nhds (0 : Lie N) H.r_pos)] with Y hY
  unfold Lib.Ward.hL
  rw [map_neg, Lib.Ward.logUpsilonNeg_neg H hY]

end YMFlow.M3.Proofs.Reduction
