module

public import SigmaModel.Statements.Drift.Scales
public import SigmaModel.Statements.Drift.Strength

/-!
# t.stiff/i, t.stiff/ii, t.stiff/iii, t.stiff, t.stiff/light
L346–364 and L2635–2678. The prefixes of every length are a hypothesis of this assembly;
`OrdinaryRun.Stmt` supplies them from t.step.
-/

@[expose] public section

namespace SigmaModel

/-- Assemble the common strength and prefix conclusions. The final full
theorem also uses Step's square-prefix bridge to the fixed concrete density
class. The finite-side conclusion is the additional assertion of the light form. -/
theorem assembleRegularDrift
    (hExit : DriftNoExit.Stmt) (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hFinite : DriftFiniteSide.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt)
    {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 8 ≤ L) (hdyadic : IsDyadic L)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (K : StepRules) (σ : ℕ → ℕ → ℝ)
    (C_L : ℝ) (hC_L : 3 ≤ C_L) (hGrid : K.grid = fun _ => ordinaryGrid φ L)
    (hSym : K.sym = Finset.univ) (hGeom : K.geom.IsValid φ L C_L)
    (hCoef : ∀ i, CoefBound (K.poly i) σ C_L)
    (α ζ : ℕ → ℝ) (C₀ ρ : ℝ) (hRate : HasDriftRate n L α ζ C₀ ρ)
    (P D E : ℝ) (hP : 0 ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hStep : ∃ H₀ : ℝ, ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, D, N⟩
      ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
        b 0 = β ∧ HasStoppedDrift n L N α ζ b E D H ∧
        ((∀ j ≤ N, s.InRange j (b j)) → ∀ j ≤ N, K.HasPrefix s C_L β b Y j)) :
    ∃ H₀ C₁ C₂ C₃ c : ℝ, 1 < H₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c ∧
      ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
        let N := gridTop n L H β
        let s : StepScales n := ⟨L, H, P, D, N⟩
        ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
          IsStrength n φ L β N b ∧ (∀ j ≤ N, K.HasPrefix s C_L β b Y j) ∧
          (∀ i < N, ∀ B, IsRemaining n β ((L : ℝ) ^ i) B →
            |b (i + 1) - b i - (α i + ζ i / b i)| ≤ C₁ * (Real.log B ^ D / B ^ 2)) ∧
          (∀ j ≤ N, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
            |logLength n (b j) - logLength n B -
                2 * Real.pi / ((n : ℝ) - 2) *
                  ∑ i ∈ Finset.range j, (α i + stiffGamma n L)| ≤
                C₂ * (Real.log B ^ D / B) ∧ |b j - B| ≤ C₂) ∧
          ∀ j ≤ N, ∀ (w : ℕ) [NeZero w],
            (∀ i ≤ j, C_L * s.M i ≤ (L : ℝ) ^ (j - i) * w) →
            ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
              C₃ * Real.exp (-(c * w / stepM n L H (N - j))) := by
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨H₁, hH₁, exit⟩ := hExit n L hn hL₂ α ζ C₀ ρ hRate D E hD hE
  obtain ⟨H₂, C₁, _, hC₁, incr⟩ := hInc n L hn hL₂ D E hD hE
  obtain ⟨H₃, C₂, _, hC₂, compare⟩ := hCompare n L hn hL₂ α ζ C₀ ρ hRate D E hD hE
  obtain ⟨c, hc, side⟩ := hFinite n hn φ hφ L hL hdyadic K σ C_L
    hC_L hGrid hSym hGeom hCoef
  obtain ⟨H₄, C₃, _, hC₃, finite⟩ := side P D hP hD
  obtain ⟨H₅, step⟩ := hStep
  let H₀ := max (max H₁ H₂) (max H₃ (max H₄ H₅))
  have h₁ : H₁ ≤ H₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : H₂ ≤ H₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : H₃ ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : H₄ ≤ H₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₅ : H₅ ≤ H₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨H₀, C₁, C₂, C₃, c, hH₁.trans_le h₁, hC₁, hC₂, hC₃, hc, ?_⟩
  intro H β hH hβ
  dsimp only
  obtain ⟨b, Y, hb, stopped, available⟩ := step H β (h₅.trans hH) hβ
  have ranges := exit H β (h₁.trans hH) hβ b hb stopped
  have availablePrefix := available ranges
  have edge := finite H β (h₄.trans hH) hβ b Y availablePrefix ranges
  have gamma_nonneg : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have b_pos : ∀ j ≤ gridTop n L H β, 0 < b j := by
    intro j hj
    apply lt_of_lt_of_le ?_ (ranges j hj).1
    unfold stepH
    have hH' : 1 < H := (hH₁.trans_le h₁).trans_le hH
    positivity
  have intrinsic := hIntrinsic n hn φ hφ L hL C_L c C₃ H β hC_L hc hC₃.le
    ((hH₁.trans_le h₁).trans_le hH) hβ b hb b_pos edge
  exact ⟨b, Y, intrinsic, availablePrefix,
    incr H β (h₂.trans hH) hβ α ζ b stopped ranges,
    compare H β (h₃.trans hH) hβ b hb stopped ranges, edge⟩

end SigmaModel


