module

public import SigmaModel.Statements.JoinCont.Collar
import SigmaModel.Statements.JoinCont.PathAssembly
import SigmaModel.Proofs.JoinCont.DiskBounds.DiskCover
import SigmaModel.Proofs.JoinCont.DiskBounds.IntegralCover

/-! # Disk and annulus energy bounds for C1–C2, P2:L4158–4219. -/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContDiskBound

private theorem energy_le_of_disk_bounds {R b G : ℝ} {v : JoinContField} {S : Set E2}
    (hb : 1 ≤ b) (hbR : b ≤ R) (hG : 0 ≤ G) (hv : JoinContRegular R v)
    (hS : S ⊆ joinContDisk b)
    (hlocal : ∀ z ∈ S, joinContEnergy v (Metric.closedBall z 1) ≤ G) :
    joinContEnergy v S ≤ 9 * G * b ^ 2 := by
  obtain ⟨T, hT, hcover, hcard⟩ := exists_disk_cover (r := 1) (by norm_num) hS
  have hint (z : E2) (hz : z ∈ T) :
      IntegrableOn (insertionEnergyDensity v) (Metric.closedBall z 1) := by
    apply joinCont_density_int (ρ := R + 1) (by linarith) hv
    apply Metric.closedBall_subset_closedBall'
    have hz' := Metric.mem_closedBall.mp (hS (hT hz))
    linarith
  have hcount : (T.card : ℝ) ≤ 9 * b ^ 2 := by
    refine hcard.trans ?_
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 5 * b + 1 by linarith)]
  calc
    joinContEnergy v S ≤ ∑ z ∈ T, joinContEnergy v (Metric.closedBall z 1) :=
      setIntegral_le_sum_of_subset_biUnion hcover
        (fun _ _ => ae_of_all _ (joinCont_density_nonneg v)) hint
    _ ≤ ∑ _z ∈ T, G := Finset.sum_le_sum (fun z hz => hlocal z (hT hz))
    _ = (T.card : ℝ) * G := by simp
    _ ≤ 9 * G * b ^ 2 := by
      calc
        (T.card : ℝ) * G ≤ (9 * b ^ 2) * G := mul_le_mul_of_nonneg_right hcount hG
        _ = 9 * G * b ^ 2 := by ring

end JoinContDiskBound

theorem JoinContDiskBound.proof : JoinContDiskBound.Stmt := by
  refine ⟨9, by norm_num, ?_⟩
  intro R G _ hG v hv hlocal b hb hbR
  exact JoinContDiskBound.energy_le_of_disk_bounds hb hbR (by linarith) hv Subset.rfl
    (fun z hz => hlocal z (Metric.closedBall_subset_closedBall hbR hz))

theorem JoinContAnnulusBound.proof : JoinContAnnulusBound.Stmt := by
  refine ⟨9, by norm_num, ?_⟩
  intro R a b G ha hab hbR hG v hv hlocal
  refine JoinContDiskBound.energy_le_of_disk_bounds (ha.trans hab.le) hbR.le (by linarith)
    hv ?_ hlocal
  intro x hx
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2.le)

end SigmaModel
