module

public import SigmaModel.Proofs.Step.DiskSums.ValueMajorants
public import SigmaModel.Proofs.Step.DiskSums.ExpInput
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Statements.Step.RestoredDisk
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.FoldSums.Proof
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput

/-! RestoredDiskSums (L2116–L2127, L7012–L7019, L7030). -/

public section

namespace SigmaModel

open Classical

namespace DiskSums

/-- Take the raw jet bounds at exponent zero on the plane, independently of the torus. -/
theorem raw_uniform (hExp : ExpLogDisk.Stmt) {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X =>
      ∀ (D : BulkPart ℂ n) (r : ℕ) (δ κ : ℝ), X.Admits r δ κ D true →
        (X.onPlane D).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ)) := by
  refine Uniformly.mono (by omega : 2 ≤ n) (hExp n Cl 0 hn hCl le_rfl) ?_
  intro m K X _ _ h D r δ κ hD
  have hp := StepData.isOver_plane hD (K := K) (w := K * X.M') le_rfl
  exact (h ℂ Lattice Lattice (X.onPlane D) r δ κ rfl hp.regular).1

private theorem raw_mono {n : ℕ} :
    IsMonotoneBound fun _ _ X =>
      ∀ (D : BulkPart ℂ n) (r : ℕ) (δ κ : ℝ), X.Admits r δ κ D true →
        (X.onPlane D).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ)) :=
  fun _ _ _ _ _ _ _ _ _ h => h

theorem raw_with_fold (hExp : ExpLogDisk.Stmt) (hF : RestoreFoldSums.Stmt)
    {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X =>
      (∀ (D : BulkPart ℂ n) (r : ℕ) (δ κ : ℝ), X.Admits r δ κ D true →
        (X.onPlane D).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ))) ∧
      (∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : BulkPart ℂ n)
        (Y : StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ), Y.IsOver X D r K δ κ w true →
        ∀ (e v : Amb n) (h : IsFrame e v),
        let R := X.restoration D h
        R.RawTestsSummable → ‖R.strength - (X.b : ℂ)‖ ≤ X.b / 4 →
        ∀ (o : G') (P : Finset G') (V : Config G' n) (E : Finset (EdgeOf G')),
          Summable fun p : {p : Key // p.1.image Y.T'.proj = P ∧
              p.2.image Y.T'.projEdge = E} =>
            ‖R.counter (Y.T'.lift o) p.val.1 p.val.2 (fun x => V (Y.T'.proj x))‖) := by
  have hn' : 2 ≤ n := by omega
  have hh := Uniformly.and hn' (raw_uniform hExp hn hCl) (hF n Cl hn hCl) raw_mono (by
    intro m m' K K' X hX hm hK hKK h 𝕜 _ G G' _ _ D Y r δ κ w hY
    exact h 𝕜 G G' D Y r δ κ w (hY.mono hKK))
  refine Uniformly.mono hn' hh ?_
  intro m K X hK hX h
  exact ⟨h.1, fun G G' _ _ D Y r δ κ w hY e v hf hs hb o P V E =>
    (h.2 ℂ G G' D Y r δ κ w hY e v hf hs hb o P V).1 E⟩

end DiskSums

private theorem restoredDiskSums_inputs (hExp : ExpLogDisk.Stmt) (hF : RestoreFoldSums.Stmt)
    (hS : LargeStep.Stmt) : RestoredDiskSums.Stmt := by
  intro n Cl hn hCl
  refine Uniformly.step hS hn (DiskSums.raw_with_fold hExp hF hn hCl)
    (fun _ => 0) id (fun _ _ => 1) (fun _ K => K) (fun _ _ h => h) ?_
  intro m K X hK hL h G G' _ _ D Y r δ κ w U hU hO hT hJ e v hf a ha hguard
  have hu := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hInput (z : ℂ) (hz : z ∈ U) : X.Admits r δ κ (D z) true := by
    obtain ⟨_, hData, _, _, _, _⟩ := hO z hz
    exact hData
  have hr : 2 ≤ r := by
    rcases (hInput a ha).order with h | h <;> omega
  have hraw := fun z hz => h.1 (D z) r δ κ (hInput z hz)
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  have hclosed : Metric.closedBall a (d / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨hv, hs⟩ := DiskSums.raw_test_majorants hf hr hu hJ hraw
    (by linarith : 0 < d / 2) hclosed
  have hsmall : Metric.ball a (d / 2 / 2) ⊆ U :=
    (Metric.ball_subset_ball (by linarith : d / 2 / 2 ≤ d / 2)).trans
      (Metric.ball_subset_closedBall.trans hclosed)
  refine ⟨d / 2 / 2, by positivity, hsmall, hv, hs, ?_⟩
  intro o P E V
  apply DiskSums.counter_majorized hf ((Y 0).T'.lift o) (fun x => V ((Y 0).T'.proj x))
    Subtype.val hL.normal.strength
  · exact fun z hz => (hguard z (hsmall hz)).2
  · exact (hv ((Y 0).T'.lift o)).subtype _
  · intro μ
    exact (hs ((Y 0).T'.lift o) μ).subtype _
  · intro z hz
    have hzU := hsmall hz
    have hh := h.2 G G' (D z) (Y z) r δ κ w (hO z hzU) e v hf
      (hguard z hzU).1 (hguard z hzU).2 o P V E
    rw [hT z] at hh
    exact hh

theorem RestoredDiskSums.proof : RestoredDiskSums.Stmt :=
  restoredDiskSums_inputs DiskSums.expLogInput (RestoreFoldSums.proof_of EnergyTerms.proof)
    NominalFold.largeStepInput

end SigmaModel

