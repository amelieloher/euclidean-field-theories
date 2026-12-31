module

public import Phi44.Proofs.S8b.Fixed.ShootingWindow
import Phi44.Proofs.S8b.Fixed.Comparison

/-! The neighborhood of a tuned point used for the fixed-level comparison. -/

open Filter Set
open scoped Topology ContDiff

namespace Phi44.Proofs.Fixed

/-- A shooting branch restricted to the initial bare-mass range. -/
public structure ShootingBranch (b Q M : ℕ) [NeZero b] [NeZero Q] {θ : ℝ} (s : Stop b θ M)
    (i : ℕ) (g l : ℝ) (cst : AdmConstants) (K W radius zmax : ℝ) where
  left : ℝ
  right : ℝ
  stiffness : ℕ → ℝ → ℝ
  remainder : ℕ → ℝ → ℝ
  coupling : ℕ → ℝ → ℝ
  within : Ioo left right ⊆ Ioo (-1 : ℝ) 1
  near : ∀ a, |l - a| ≤ radius → a ∈ Ioo left right
  unique : UniqueFlowCoords b Q M θ g s.sched i (Ioo left right)
  coords : IsFlowCoords b Q M θ g s.sched i (Ioo left right) stiffness remainder coupling
  stiffDiff : DifferentiableAt ℝ (stiffness i) l
  remDiff : DifferentiableAt ℝ (remainder i) l
  window : ∀ m ≤ i, ∀ a ∈ Ioo left right,
    InWindow b m (levelSide Q b M m) cst (s.sched m) K W g 0 (flowEnergy b Q M a g m)
      (stiffness m a) (remainder m a) (coupling m a)
  zBound : |zCoord b i (stiffness i) (remainder i) l| ≤ zmax

/-- Clip the open shooting interval to the initial bare-mass range.
The entire closed wall interval stays inside the clipped domain. -/
public theorem shooting_branch_of {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g l Cbar K K' W C : ℝ} {s : Stop b θ M} {i : ℕ} {cst : AdmConstants}
    (hC : 0 < C) (hθ : θ ≤ 1 / 2) (hband : Cbar * g ≤ 1 / 4) (hi : i ≤ s.n)
    (hstop : IsStopMass b Q M θ g s.n s.θ' Cbar K' l)
    {α β α' β' : ℝ} (hα' : α' < α) (hβ' : β < β')
    (hWall : WallSet b Q M θ g s.n s.θ' i 0 Cbar K' i = Icc α β)
    (hU : UniqueFlowCoords b Q M θ g s.sched i (Ioo α' β'))
    {ν r gm : ℕ → ℝ → ℝ} (hcoord : IsFlowCoords b Q M θ g s.sched i (Ioo α' β') ν r gm)
    (hreg : ContDiffOn ℝ 1 (ν i) (Ioo α' β') ∧ ContDiffOn ℝ 1 (r i) (Ioo α' β'))
    (hwindow : ∀ m ≤ i, ∀ a ∈ Ioo α' β',
      InWindow b m (levelSide Q b M m) cst (s.sched m) K W g 0 (flowEnergy b Q M a g m)
        (ν m a) (r m a) (gm m a))
    (hmono : StrictMonoOn (r i) (Icc α β))
    (himage : r i '' Icc α β = Icc (-(K' * couplingScale g i ^ 2)) (K' * couplingScale g i ^ 2))
    (hmargin : |r i l| ≤ K' * couplingScale g i ^ 2 / 2)
    (hder : ∀ a ∈ Icc α β, 0 ≤ deriv (r i) a ∧ deriv (r i) a ≤ 2 * ((b : ℝ) ^ i) ^ 2 * C)
    (hz : 0 ≤ zCoord b i (ν i) (r i) l ∧ zCoord b i (ν i) (r i) l ≤ C) :
    Nonempty (ShootingBranch b Q M s i g l cst K W
      (K' * couplingScale g i ^ 2 / (2 * (2 * ((b : ℝ) ^ i) ^ 2 * C))) C) := by
  let A := max α' (-1)
  let Z := min β' 1
  have hin (a : ℝ) (ha : a ∈ Ioo A Z) : a ∈ Ioo α' β' :=
    ⟨(le_max_left _ _).trans_lt ha.1, ha.2.trans_le (min_le_left _ _)⟩
  have hout (a : ℝ) (ha : a ∈ Icc α β) : a ∈ Ioo α' β' :=
    ⟨hα'.trans_le ha.1, ha.2.trans_lt hβ'⟩
  have hl : l ∈ Icc α β := hWall ▸ wall_at_earlier_level hi hstop
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : 0 < 2 * ((b : ℝ) ^ i) ^ 2 * C := by positivity
  have hd (a : ℝ) (ha : a ∈ Icc α β) : DifferentiableAt ℝ (r i) a :=
    ((hreg.2 a (hout a ha)).contDiffAt (isOpen_Ioo.mem_nhds (hout a ha))).differentiableAt (by simp)
  have hnear (a : ℝ) (ha : |l - a| ≤ K' * couplingScale g i ^ 2 / (2 * (2 * ((b : ℝ) ^ i) ^ 2 * C))) :
      a ∈ Ioo A Z := by
    have hc' := mem_shooting_interval_of_margin hl hc hmono himage hd
      (fun a ha => (abs_of_nonneg (hder a ha).1).trans_le (hder a ha).2) hmargin ha
    have hw := (hWall.symm ▸ hc' : a ∈ WallSet b Q M θ g s.n s.θ' i 0 Cbar K' i)
    have hmass := wall_mass_range s hθ hband hw
    exact ⟨max_lt (hout a hc').1 hmass.1, lt_min (hout a hc').2 hmass.2⟩
  refine ⟨⟨A, Z, ν, r, gm, ?_, hnear,
    fun m hm a ha => hU m hm a (hin a ha), fun m hm a ha => hcoord m hm a (hin a ha),
    ((hreg.1 l (hout l hl)).contDiffAt (isOpen_Ioo.mem_nhds (hout l hl))).differentiableAt (by simp),
    hd l hl, fun m hm a ha => hwindow m hm a (hin a ha), ?_⟩⟩
  · intro a ha
    exact ⟨(le_max_right _ _).trans_lt ha.1, ha.2.trans_le (min_le_right _ _)⟩
  · rw [abs_of_nonneg hz.1]
    exact hz.2

end Phi44.Proofs.Fixed
