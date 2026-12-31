import YMFlowBridge.Statements.Local
import YM.Pressure.Cost

/-!
# Proof of T4.0

Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7). The proof follows the private `reads_at` of
`YM/Next/FLUCTUATIONS/Prediction.lean:77`: the second frame of the connector is read at `y + e_i`, and
`YM.Pressure.levels` turns that read into the translate of the read at `y` by `b e_i`.
-/

noncomputable section

namespace Bridge.T4_0

open YM YM.Lattice YM.RG YM.Wilson

theorem connector_eq {G : Gauge} {c f : Lattice.Side} (S : StepData c f) (U : Config G f)
    (t : S.SitesChoice) (y : Site c) (i : Axis) :
    S.connector U t (y, i) =
      coverConnector S.kernel S.patch i (expandAt (S.ratio.embed y) U) (t y) (t (y + step i)) := by
  have he := YM.Pressure.levels S y U (step i)
  rw [YM.Pressure.plank, wrap_step, add_comm] at he
  unfold StepData.connector StepData.frames coverConnector bondShift alongBond
  rw [he]
  rfl

theorem proof : T4_0.Stmt := fun S U k y i =>
  ⟨connector_eq S U k.1 y i, by
    unfold StepData.prediction coverPred
    rw [connector_eq]⟩

end Bridge.T4_0
