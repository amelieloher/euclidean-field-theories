module

public import SigmaModel.Statements.Step.NominalFoldAssembly
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! The aligned scalar coefficients of the formal step (L1964–L1968, L2090). -/

public section

namespace SigmaModel.NominalFold

open FormalContraction
open scoped Classical

private theorem constant_coeff_le {F : Gram Lattice Lattice}
    {ω : Leg Lattice Lattice → ℝ} {K : ℝ} (h : F.NormLe ω K) :
    |MvPowerSeries.coeff 0 F| ≤ K := by
  simpa using h.2 {0}

private theorem scalar_fixed_side (hBounds : FormalBounds.Stmt) (Cl : StepClass)
    (hCl : Cl.IsValid) (n ℓ : ℕ) (hℓ : 0 < ℓ)
    (σ : ℕ → ℕ → ℝ) (a cP BP : ℝ) (hcP : 0 < cP) (hBP : 0 < BP)
    (hPred : ∀ (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
      g.IsRegular Cl.A → g.side = ℓ → IsForm Cl.F κ → g.IsCovariance κ C →
      KernelLe (fun x Y => g.centreDist x Y / g.side) cP (g.pred C)
        BP (BP * (g.side : ℝ)^2)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : StepData) (L : ℕ) (W Kc P H : ℝ) (k : ℕ),
      X.IsRegular Cl n L σ a W Kc P H k → X.g.side = ℓ →
      |(X.formalOut n).d₂| + |(X.formalOut n).d₄| ≤ K := by
  obtain ⟨c, B, hc, _, hB, hSmall⟩ :=
    class_smallOn Covariance.proof Cl hCl cP BP hcP hBP ℓ hℓ 1 one_pos
  let B' := max B a
  let σ' : ℕ × ℕ → ℝ := fun p => if 0 < σ p.1 p.2 then σ p.1 p.2 else 1
  have hσ' (p : ℕ × ℕ) : 0 < σ' p := by
    dsimp [σ']
    split_ifs with hp
    · exact hp
    · exact one_pos
  obtain ⟨ρ, K, _, hK, hBound⟩ :=
    hBounds n ℓ Cl.c₀ c B' σ' hc hσ'
  refine ⟨max 1 (2 * K), le_max_left _ _, ?_⟩
  intro X L W Kc P H k hX hside
  obtain ⟨ε, κ, C, hgeom, hO, _⟩ := hX.kernels
  have hP := hPred X.g κ C hO.grid hside hO.form hO.cov
  rw [← hO.step.2.1] at hP
  have hOsmall := smallOn_bound_mono (hSmall X.g hside X.O κ C
    (ε X.lvl) (ε (X.lvl + 1)) hO hP) (le_max_left B a)
  have hbox : InBox σ' (fun _ => B') X.poly := by
    intro p hp S
    have hh := hX.coef p hp
    simpa only [σ', ite_eq_left hh.1, pairWeight] using
      (hh.2 S).trans (le_max_right B a)
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with h | h
    · rw [h]
      exact Finset.univ_nonempty
    · rw [h, turnCodes]
      simp
  let I : FormalInput Lattice Lattice :=
    ⟨n, X.g, Periods.plane, Periods.plane, X.O, Cl.c₀, X.sym, X.poly⟩
  have hI : X.formalIn n = I := by
    simp [StepData.formalIn, formalInput, StepOps.fold_plane, hgeom, StepGeometry.ofRoots, I]
  have hb := (hBound X.g X.sym hO.grid.lawful hside hsym Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) X.O X.poly hOsmall hbox).2.1 0
  have h₂ := constant_coeff_le hb.2.2.1
  have h₄ := constant_coeff_le hb.2.2.2.1
  rw [StepData.formalOut, hI]
  change |MvPowerSeries.coeff 0 (I.second 0)| + |MvPowerSeries.coeff 0 (I.fourth 0)| ≤ _
  exact (add_le_add h₂ h₄).trans (by linarith [le_max_right 1 (2 * K)])

/-- Uniform bounds of the two aligned formal coefficients for a regular step. -/
theorem scalar_coefficients (hBounds : FormalBounds.Stmt) (hPrediction : Prediction.Stmt)
    (n : ℕ) (Cl : StepClass) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => |(X.formalOut n).d₂| + |(X.formalOut n).d₄| ≤ K := by
  obtain ⟨cP, BP, ℓ₀, hcP, hBP, hPred⟩ := hPrediction Cl.A Cl.F
  refine ⟨0, max 1 ℓ₀, 0, ?_⟩
  intro L hL σ a
  have hL₁ : 0 < L := by omega
  have getBound (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓ₀ : ℓ₀ ≤ ℓ) :=
    scalar_fixed_side hBounds Cl hCl n ℓ hℓ σ a cP BP hcP hBP
      (by
        intro g κ C hg hs hk hC
        have hp := (hPred g hg (hs ▸ hℓ₀) κ C hk hC).1 [] (by simp)
        simpa [latticeDiff] using hp)
  obtain ⟨K₁, hK₁, h₁⟩ := getBound L hL₁ (by omega)
  obtain ⟨K₂, _, h₂⟩ := getBound (5 * L) (by omega) (by omega)
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ =>
    ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun P _ =>
      ⟨0, fun H _ k _ X hX => ?_⟩⟩⟩⟩
  rcases hX.side with hs | hs
  · exact (h₁ X L W Kc P H k hX hs).trans (le_max_left _ _)
  · exact (h₂ X L W Kc P H k hX hs).trans (le_max_right _ _)

end SigmaModel.NominalFold
