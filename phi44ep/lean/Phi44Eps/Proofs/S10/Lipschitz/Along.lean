module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# Critical sequences for the fixed point

Paper lines 3345–3360 and 3544. Arbitrary sequences of lengths tending to infinity
in a critical law satisfy the late-sequence hypotheses.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLipschitz

private theorem isLate {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞}
    (hK : 1 ≤ K.Rstar) (hg : IsFerroParam g (-criticalMass ε g))
    (hw : WeakOn K ε g (criticalMass ε g) (Set.Ici K.Rstar))
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    IsLateSequence K ε (fun _ => g) (fun _ => criticalMass ε g) (fun _ => ⊤) N where
  param _ := hg
  weak _ := hw.mono fun _ hR => hR.1
  late := hN.atTop_div_const (mul_pos (one_pos.trans_le hK) (Real.exp_pos _))
  before := by
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds

theorem exists_along
    {P : ℝ → (ℕ → ℝ≥0∞) → (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K =>
      ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
      ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ),
        IsLateSequence K ε g lam S N → P ε g lam N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ g : ℝ≥0∞, 0 < g → CriticalObjectsWellDefined ε g ∧
        IsFerroParam g (-criticalMass ε g) ∧
        ∀ N : ℕ → ℝ, Tendsto N atTop atTop → P ε (fun _ => g) (fun _ => criticalMass ε g) N := by
  obtain ⟨Cw, h1, C, h2⟩ := (h.and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos
      (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt g hg => ?_⟩
  have hc := h2 ε h0.le (hlt.trans_le (min_le_right _ _)) g hg
  exact ⟨hc.1, hc.2.1, fun N hN =>
    h1 ε h0 (hlt.trans_le (min_le_left _ _)) _ _ _ N (isLate hK hc.2.1 hc.2.2.1 hN)⟩

end Phi44Eps.Proofs.FixedLipschitz
