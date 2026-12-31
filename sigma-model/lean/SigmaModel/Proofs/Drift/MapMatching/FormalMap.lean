module

public import SigmaModel.Statements.Drift.MapMatching
public import SigmaModel.Statements.Drift.FormalJets
import SigmaModel.Proofs.Drift.MapMatching.RawScalar
import all SigmaModel.Proofs.Drift.MapMatching.FormalTrajectory

/-!
# DriftFormalMap, L2181–L2192, L2283–L2308, L2410–L2416
-/

public section

namespace SigmaModel

open DriftMapMatching

private theorem common_rate {σ : ℕ → ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : ∀ p ∈ polyOrders, 0 < σ p.1 p.2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ h ∧ ∀ p ∈ polyOrders, 6*r ≤ σ p.1 p.2 := by
  let s := min (σ 1 2 / 6) (min (σ 1 1 / 6)
    (min (σ 2 3 / 6) (min (σ 2 2 / 6) (σ 2 1 / 6))))
  have hs' : 0 < s := by
    dsimp only [s]
    exact lt_min (by linarith [hs (1,2) (by decide)])
      (lt_min (by linarith [hs (1,1) (by decide)])
        (lt_min (by linarith [hs (2,3) (by decide)])
          (lt_min (by linarith [hs (2,2) (by decide)])
            (by linarith [hs (2,1) (by decide)]))))
  refine ⟨min h s, lt_min hh hs', min_le_left _ _, ?_⟩
  intro p hp
  have hr := min_le_right h s
  have hbound : s ≤ σ p.1 p.2 / 6 := by
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  linarith

theorem DriftFormalMap.proof_of (hFold : DriftFormalFoldedJets.Stmt)
    (hTorus : DriftFormalTorusMatch.Stmt) : DriftFormalMap.Stmt := by
  intro d hd φ hφ 𝒞
  obtain ⟨b,hb,H⟩ := formal_trajectory_of_local_energies hFold hTorus d hd φ hφ 𝒞
  refine ⟨min b (𝒞.F.rate/4), lt_min hb (div_pos 𝒞.F.rate_pos (by norm_num)), ?_⟩
  intro h hh hsmall
  have hhF : 3*h ≤ 𝒞.F.rate := by linarith [hsmall.trans (min_le_right _ _)]
  obtain ⟨L₀,H⟩ := H h hh (hsmall.trans (min_le_left _ _))
  refine ⟨L₀,?_⟩
  intro L _ hL hDy 𝒯 κ C ε σ K hn hg hsym hreg hcoef
  let T (i : ℕ) := rawSeries d (by omega : 0 < d) (κ i) (𝒯.poly i)
  obtain ⟨r,hr,hrh,hrs⟩ := common_rate hh (fun p hp => (hcoef 0 p hp).1)
  have hData (i : ℕ) : IsDriftJetLocal r (T i) ∧
      DriftMapMatching.EnergyData (κ i) (𝒯.poly i) (T i) :=
    rawEnergy_data _ (hreg.adapted i).regular.form (tower_axis hreg hsym i)
      (hcoef i) hr (by linarith) hrs
  have hzero : CoefBound (𝒯.poly 0) (fun _ _ => 6*h) 0 := by
    intro p hp
    refine ⟨by positivity, fun S => ?_⟩
    simp [FormalTower.poly_zero]
  have hInit : IsDriftJetLocal h (T 0) :=
    (rawEnergy_data _ (hreg.adapted 0).regular.form (tower_axis hreg hsym 0)
      hzero hh hhF (fun p hp => by rfl)).1
  obtain ⟨M,hLocal,hTraj⟩ := H L hL hDy 𝒯 κ C ε σ K hn hg hsym hreg hcoef T
    (fun i => (hData i).2) hInit
    ⟨r,hr,hrh,fun p hp => (by linarith : 2*r ≤ 6*r).trans (hrs p hp),
      fun i => (hData i).1⟩
  exact ⟨T,M,hLocal,fun i => ⟨(hData i).2.isoF,(hData i).2.isoG⟩,hTraj⟩

end SigmaModel
