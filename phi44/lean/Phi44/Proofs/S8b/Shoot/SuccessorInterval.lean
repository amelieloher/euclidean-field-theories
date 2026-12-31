module

public import Phi44.Proofs.S8b.Shoot.Allowance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S8b.Shoot.Intervals
import Phi44.Proofs.S8b.Shoot.Walls
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Cutting the interval after one step of the shooting argument
(paper lines 2299–2308). -/

namespace Phi44.Proofs

open Set

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- If the next fitted coordinate increases on the old interval and the
mass recursion is controlled there, its next wall set is an interior
closed subinterval. -/
public theorem shooting_successor_interval {θ g θ' A Cbar K' E : ℝ} {n i j : ℕ}
    (hb : 1 < b) (hg : 0 < g) (hA : 0 ≤ A) (hK : 0 < K')
    (hji : j + 1 ≤ i) (hmargin : E < ((b : ℝ) ^ 2 - 1) * K')
    {α β : ℝ} (hαβ : α < β) {S : Set ℝ}
    (hsub : Icc α β ⊆ S)
    (hwall : WallSet b Q M θ g n θ' i A Cbar K' j = Icc α β)
    {ν r gm : ℕ → ℝ → ℝ}
    (hU : UniqueFlowCoords b Q M θ g (schedAt b n θ') (j + 1) S)
    (hco : IsFlowCoords b Q M θ g (schedAt b n θ') (j + 1) S ν r gm)
    (hreg : ContDiffOn ℝ 1 (r (j + 1)) S)
    (hder : ∀ l ∈ Icc α β, 0 < deriv (r (j + 1)) l)
    (hα : r j α = -shootAllowance b g A i j - K' * couplingScale g j ^ 2)
    (hβ : r j β = K' * couplingScale g j ^ 2)
    (hstep : ∀ l ∈ Icc α β, |r (j + 1) l - (b : ℝ) ^ 2 * r j l| ≤ E * couplingScale g j ^ 2) :
    ∃ α' β', α < α' ∧ α' < β' ∧ β' < β ∧
      WallSet b Q M θ g n θ' i A Cbar K' (j + 1) = Icc α' β' ∧
      StrictMonoOn (r (j + 1)) (Icc α' β') ∧
      r (j + 1) '' Icc α' β' =
        Icc (-shootAllowance b g A i (j + 1) - K' * couplingScale g (j + 1) ^ 2)
          (K' * couplingScale g (j + 1) ^ 2) := by
  have hc' : ContinuousOn (r (j + 1)) (Icc α β) := hreg.continuousOn.mono hsub
  have hm : StrictMonoOn (r (j + 1)) (Icc α β) :=
    strictMonoOn_of_deriv_pos (convex_Icc α β) hc' fun l hl => hder l (interior_subset hl)
  have hlo := hstep α (left_mem_Icc.mpr hαβ.le)
  have hhi := hstep β (right_mem_Icc.mpr hαβ.le)
  rw [hα] at hlo
  rw [hβ] at hhi
  have hu := shooting_couplingScale_pos hg j
  have hv := shooting_couplingScale_pos hg (j + 1)
  have huv := shooting_couplingScale_antitone hg (Nat.le_succ j)
  obtain ⟨hl, hh⟩ := shooting_endpoint_crossing hu hv.le huv hK.le hmargin hlo hhi
  rw [← shooting_allowance_succ (by omega : b ≠ 0)] at hl
  have ha := (shooting_allowance_bounds hb hji hg hA).1
  have hw : -shootAllowance b g A i (j + 1) - K' * couplingScale g (j + 1) ^ 2 <
      K' * couplingScale g (j + 1) ^ 2 := by
    have hh := mul_pos hK (sq_pos_of_pos hv)
    linarith only [hh, ha]
  obtain ⟨α', β', ha', hab', hb', he, hmono, him⟩ :=
    shooting_interval_cut hαβ hw hc' hm hl hh
  refine ⟨α', β', ha', hab', hb', ?_, hmono, him⟩
  have hs : WallSet b Q M θ g n θ' i A Cbar K' j ⊆ S := hwall ▸ hsub
  rw [shooting_wallSet_succ hs hU hco, hwall]
  exact he

end Phi44.Proofs
