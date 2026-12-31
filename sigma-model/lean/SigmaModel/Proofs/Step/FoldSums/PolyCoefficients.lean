module

public import SigmaModel.Proofs.Step.FormalContraction.OutputBounds
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.Symmetry.Bounds
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Finite weighted coefficient budgets for RestoreFoldSums (L1943, L2086–L2089). -/

public section

namespace SigmaModel.FoldSums

open FormalContraction

/-- A regular step has output polynomial coefficients with finite positive-rate budgets. -/
theorem output_coefBound {n L k : ℕ} {X : StepData} {Cl : StepClass}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ}
    (hCl : Cl.IsValid) (hX : X.IsRegular Cl n L σ a W Kc P H k) :
    ∃ (τ : ℕ → ℕ → ℝ) (N : ℝ), CoefBound (X.formalOut n).poly τ N := by
  classical
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  have hAd : X.O.IsAdapted Cl X.g turnCodes κ C (ε X.lvl) (ε (X.lvl + 1)) :=
    ⟨hCl, hO, Or.inl rfl⟩
  obtain ⟨c, B, hc, hSmall⟩ := StepSymmetry.regular_small hAd
  let B' := max B a
  have hSmall' : X.O.SmallOn X.g Periods.plane Periods.plane c B' := by
    cases hSmall
    constructor <;> exact ObsEnergy.kernel_mono (by assumption)
      (le_max_left _ _) (le_max_left _ _)
  let τ : ℕ × ℕ → ℝ := fun p => if 0 < σ p.1 p.2 then σ p.1 p.2 else 1
  have hτ (p : ℕ × ℕ) : 0 < τ p := by
    unfold τ
    split_ifs <;> positivity
  have hbox : InBox τ (fun _ => B') X.poly := by
    intro p hp S
    have h := hX.coef p hp
    simpa only [τ, ite_eq_left h.1, pairWeight] using (h.2 S).trans (le_max_right B a)
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with h | h
    · rw [h]
      exact Finset.univ_nonempty
    · rw [h, turnCodes]
      simp
  obtain ⟨ρ, K, hρ, hK, hBound⟩ :=
    FormalBounds.proof n X.g.side Cl.c₀ c B' τ hc hτ
  let I : FormalInput Lattice Lattice :=
    ⟨n, X.g, Periods.plane, Periods.plane, X.O, Cl.c₀, X.sym, X.poly⟩
  have hI : X.formalIn n = I := by
    simp [StepData.formalIn, formalInput, StepOps.fold_plane, hS, StepGeometry.ofRoots, I]
  have hb := (hBound X.g X.sym hO.grid.lawful rfl hsym Lattice Lattice
    Periods.plane Periods.plane (StepSymmetry.plane_coarse X.g) X.O X.poly hSmall' hbox).2.1 0
  have hs : StepSeriesBounds I (anchorWeight I.grid Periods.plane Periods.plane ρ 0) K :=
    ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1 2 (by decide), hb.2.2.2.2.1 4 (by decide)⟩
  have hz : StepSeriesDifference I I (anchorWeight I.grid Periods.plane Periods.plane ρ 0)
      (K * 0) := by
    have h0 := norm_zero hs.second.1
    constructor <;> simpa only [sub_self, mul_zero] using h0
  have ho := output_of_series hρ (show 0 ≤ ρ / 2 by positivity) le_rfl hK
    (show (0 : ℝ) ≤ 0 by rfl) rfl hs hs hz
  let A := 1 + 2*K + 2*collectionConstant (ρ / 2) ρ*K +
    collectionConstant (ρ / 2) ρ*(K+4*collectionConstant (ρ / 2) ρ*K^2)
  refine ⟨fun _ _ => ρ / 2, A, ?_⟩
  rw [StepData.formalOut, hI]
  intro p hp
  refine ⟨by positivity, ?_⟩
  simpa only [FamilyLe, pairWeight, A] using ho.1 p hp

end SigmaModel.FoldSums
