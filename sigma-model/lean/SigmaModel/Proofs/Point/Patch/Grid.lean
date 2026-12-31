module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Proofs.Obs.Grid.Differences
public import SigmaModel.Proofs.Obs.Grid.Paths

/-! Ordinary-grid sampled mass at L7615.
The positive-mass regularity argument adapts
`SigmaModel/Proofs/Drift/FiniteSide/Grid.lean` in this repository.
The literal zero-mass case also covers the side-four convention. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointPatch

/-- An ordinary grid with positive sampled mass admits finite regularity constants. -/
theorem ordinary_regular_of_mass {L : ℕ} (hL : 0 < L) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hm : 0 < ∑ x ∈ (ordinaryGrid φ L).block, (ordinaryGrid φ L).rawWeight x) :
    ∃ A, (ordinaryGrid φ L).IsRegular A := by
  let g := ordinaryGrid φ L
  have hg : g.IsLawful := ordinaryGrid_isLawful φ hL
  let c := (∑ x ∈ g.block, g.rawWeight x) / (L : ℝ) ^ 2
  have hc : 0 < c := div_pos hm (by positivity)
  have hmass : c * (g.side : ℝ) ^ 2 ≤ ∑ x ∈ g.block, g.rawWeight x :=
    (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨B, _, hB⟩ := GridInstances.uniform_differences hφ hc
  obtain ⟨hw, hd⟩ := hB g hg rfl hmass
  refine ⟨fun i => max 8 (B i), ⟨hg, hφ, hm, ?_, ?_, ?_⟩⟩
  · intro x
    exact (hw x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro ds S
    exact (hd ds S).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro x hx y hy
    obtain ⟨k, v, hk, h0, h1, hmem, hstep⟩ := GridInstances.ordinary_paths φ hL x hx y hy
    exact ⟨k, v, hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h0, h1, hmem, hstep⟩

/-- Zero sampled mass makes the literal block kernel vanish. -/
theorem kernel_zero {n : ℕ} (g : StepGrid)
    (hm : ∑ x ∈ g.block, g.rawWeight x = 0) (c : ℝ) (q : Lattice → Amb n) (v : Amb n) :
    g.blockKernel c q v = 0 := by
  have hw (k : Lattice) : g.weight k = 0 := by simp [StepGrid.weight, hm]
  have hmean : g.mean q = 0 := by simp [StepGrid.mean, hw]
  have hs : selector 0 = 0 := by norm_num [selector]
  simp [StepGrid.blockKernel, hw, hmean, hs]

/-- If the first observation has zero mass, every positive-depth forward average vanishes. -/
theorem hat_zero {n J : ℕ} (X : TorusChain) (g : StepGrid)
    (b : ℕ → ℝ) (hJ : 0 < J) (hm : ∑ x ∈ g.block, g.rawWeight x = 0)
    (q : Config (X.Grp 0) n)
    (F : X.LocHistory J n → ℝ) :
    X.liftHat (J := J) (fun _ => g) b F q = 0 := by
  classical
  have ht (i : ℕ) (q : Config (X.Grp i) n) (v : Config (X.Grp (i+1)) n) :
      X.locTransition (fun _ => g) b i q v = 0 := by
    let : Nonempty (X.Grp (i+1)) := ⟨0⟩
    simp [TorusChain.locTransition, kernel_zero g hm]
  have hprod (V : ∀ k : Fin J, Config (X.Grp (k.val+1)) n) :
      (∏ k : Fin J, X.locTransition (fun _ => g) b k
        ((Fin.cases q V : X.LocHistory J n) k.castSucc)
        ((Fin.cases q V : X.LocHistory J n) k.succ)) = 0 := by
    let : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
    simp [ht, Nat.ne_of_gt hJ]
  unfold TorusChain.liftHat TorusChain.liftFutureLaw
  simp only [hprod, ENNReal.ofReal_zero]
  rw [← Pi.zero_def, withDensity_zero, integral_zero_measure]

end SigmaModel.PointPatch
