module

public import SigmaModel.Statements.Spin.Rows
public import SigmaModel.Proofs.Spin.SameAncestor.RowCalculus
public import SigmaModel.Proofs.Obs.Trace.Rows
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! Common-ancestor row contraction, L891–L897 and L3740–L3743. -/

public section

namespace SigmaModel

open ObsTrace ObsFold SpinCommonRows

theorem SpinCommonRows.proof : SpinCommonRows.Stmt := by
  intro φ _ A F
  obtain ⟨c, B, L₁, hc, hB, hstep, hrow⟩ := TraceRows.proof A F
  obtain ⟨a, R, L₂, ha, _, hpred⟩ := Prediction.proof A F
  let K := B + B
  refine ⟨c, K, max L₁ L₂, hc, by dsimp [K]; positivity, ?_⟩
  intro L hL hKL g κ C hg ht k j i x y hji hxy
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL₂ : L₂ ≤ L := (le_max_right _ _).trans hL
  have hside (i : ℕ) : (g i).side = L := rfl
  have hp (i : ℕ) := hpred (g i) (hg i).1 (by rw [hside i]; exact hL₂)
    (κ i) (C i) (hg i).2 (ht.cov i)
  have hP (i : ℕ) : AbsBound ((g i).pred (C i)) := by
    apply AbsBound.of_weighted ha.le (d := fun x Y => (g i).centreDist x Y / (g i).side)
    · intro x Y
      unfold StepGrid.centreDist
      positivity
    · simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using (hp i).1 [] (by simp)
  have hMass (i : ℕ) := (hp i).2.1
  have hr := hrow g κ C (fun i => ⟨(hg i).1, by rw [hside i]; exact hL₁, (hg i).2⟩) ht
  have hs (i : ℕ) (z : Lattice) (f : Lattice → ℝ) (t : ℝ)
      (hf : StarLe c z f t) (hm : HasSum f 0) :=
    hstep (g i) (hg i).1 (by rw [hside i]; exact hL₁) (κ i) (C i) (hg i).2 (ht.cov i)
      z f t hf hm
  have hiter := contract_iterate hP hMass hr (ρ := B / L)
    (fun i z f t hf hm => by simpa only [hside i] using hs i z f t hf hm)
    k j x y hxy (i - j)
  rw [Nat.add_sub_of_le hji] at hiter
  refine ⟨?_, star_mono hiter.2 ?_⟩
  · simpa only [sub_self] using (chain_mass hP hMass k i x).sub (chain_mass hP hMass k i y)
  · have hK : 0 ≤ K := by dsimp [K]; positivity
    have hBK : B ≤ K := by dsimp [K]; linarith
    have hρ : B / (L : ℝ) ≤ K / L := div_le_div_of_nonneg_right hBK (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hρ _) hK

end SigmaModel


