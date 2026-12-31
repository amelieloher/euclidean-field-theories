module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# Proposition 10.1 for the critical field with `g = 1`

Paper `paper/phi44eps.tex`, line 3358: "For critical laws `R_k = ∞`". For small `ε` the critical field with `g = 1`, seen at any lengths `N_k → ∞`, satisfies the hypotheses of Proposition 10.1. So the limits of the
quantities at these lengths are the data of the fixed point.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedData

theorem cutMass_one_pos {ε : ℝ} (h1 : ε < 1) : 0 < cutMass ε 1 :=
  div_pos (Real.rpow_pos_of_pos one_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))

/-- `χ̄_R → χ̄_* = y_*/d₁` if `y_R → y_*`. -/
theorem tendsto_scaledChi {ε y : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ → ℝ} (h1 : ε < 1) (h : Tendsto (fun k => runningMass ε g lam (N k)) atTop (𝓝 y)) :
    Tendsto (fun k => scaledChi ε g lam (N k)) atTop (𝓝 (y / cutMass ε 1)) :=
  (h.div_const (cutMass ε 1)).congr fun k => by rw [runningMass_eq_mul_scaledChi, mul_div_cancel_left₀ _ (cutMass_one_pos h1).ne']

private theorem isLate {K : StaticConstants} {ε : ℝ} (hK : 1 ≤ K.Rstar) (hw : WeakOn K ε 1 (criticalMass ε 1) (Set.Ici K.Rstar)) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) N where
  param _ := ⟨one_pos, fun h => by simp at h⟩
  weak _ := hw.mono fun _ hR => hR.1
  late := hN.atTop_div_const (mul_pos (one_pos.trans_le hK) (Real.exp_pos _))
  before := by
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds

/-- A statement of the form of Proposition 10.1 holds for the critical field with `g = 1`. -/
private theorem exists_critical {P : ℝ → (ℕ → ℝ≥0∞) → (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
      ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N → P ε g lam N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ N : ℕ → ℝ, Tendsto N atTop atTop → P ε (fun _ => 1) (fun _ => criticalMass ε 1) N := by
  obtain ⟨Cw, h1, C, h2⟩ := (h.and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt N hN => ?_⟩
  exact h1 ε h0 (hlt.trans_le (min_le_left _ _)) _ _ _ N (isLate hK (h2 ε h0.le (hlt.trans_le (min_le_right _ _)) 1 one_pos).2.2.1 hN)

theorem exists_limits_functional (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
    (∀ q : Space → ℝ, IsCc q → Tendsto (fun k => runningW ε 1 (criticalMass ε 1) (N k) q) atTop (𝓝 (fixedW ε q))) ∧
    Tendsto (fun k => runningMass ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (fixedMass ε)) ∧
    Tendsto (fun k => runningCoupling ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (fixedCoupling ε)) := by
  obtain ⟨ε₀, h0, H⟩ := exists_critical h
  exact ⟨ε₀, h0, fun ε h1 h2 N hN => (H ε h1 h2 N hN).2⟩

theorem exists_limits_shapes (h : FixedPointUniqueness.partShapes.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
    IsProbabilityMeasure (fixedProfile ε) ∧
    ConvergesPolynomially (fun k => runningProfile ε 1 (criticalMass ε 1) (N k)) (fixedProfile ε) ∧
    ∀ n : ℕ, 1 ≤ n → ConvergesPolynomially (fun k => runningShape ε 1 (criticalMass ε 1) (N k) n) (fixedShape ε n) := by
  obtain ⟨ε₀, h0, H⟩ := exists_critical h
  exact ⟨ε₀, h0, fun ε h1 h2 N hN => H ε h1 h2 N hN⟩

end Phi44Eps.Proofs.FixedData
