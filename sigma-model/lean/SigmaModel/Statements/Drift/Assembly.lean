module

public import SigmaModel.Statements.Drift.InputAssembly
public import SigmaModel.Statements.Drift.Intrinsic
public import SigmaModel.Statements.Main

/-!
# t.stiff and t.stiff/light, L346–364 and L2635–2678

Assemble both forms of Theorem B from the named ordinary-grid inputs and scalar estimates.
-/

@[expose] public section

namespace SigmaModel


theorem drift_square_prefix_side {n L N j w : ℕ} [NeZero L] [NeZero w] (C H : ℝ)
    (h : ∀ i ≤ j, C * stepM n L H (N - i) ≤ (L : ℝ) ^ (j - i) * w) :
    IsPrefixSide n L C H N j (L ^ j * w) := by
  have hL : 0 < L := NeZero.pos L
  have hw : 0 < w := NeZero.pos w
  refine ⟨Nat.mul_pos (Nat.pow_pos hL) hw, dvd_mul_right _ _, fun i hi => ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  have hpow : (L : ℝ) ^ j = L ^ (j - i) * L ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hpow]
  have hp : (L : ℝ) ^ i ≠ 0 := by positivity
  convert h i hi using 1
  field_simp

/-- The common inner assembly for the full and light conclusions. -/
private theorem assembleDriftAtCutoffs
    (hExit : DriftNoExit.Stmt) (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hGrid : DriftGridCalculus.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt)
    {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} (hn : 3 ≤ n) (hL : 8 ≤ L)
    (hφ : IsBump φ) (α ζ : ℕ → ℝ) (C_L ρ c : ℝ) (hC_L : 3 ≤ C_L) (hc : 0 < c)
    (hRate : HasDriftRate n L α ζ C_L ρ) (D E A H₅ : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (Pfx : ℝ → ℝ → (ℕ → ℝ) → Prop)
    (hAvailable : ∀ H β : ℝ, H₅ ≤ H → H ≤ β →
      let N := gridTop n L H β
      ∃ b : ℕ → ℝ, b 0 = β ∧ HasStoppedDrift n L N α ζ b E D H ∧
        ((∀ j ≤ N, stepH n L H (N - j) / 2 ≤ b j ∧
          b j ≤ 2 * stepH n L H (N - j)) →
          Pfx H β b ∧
          ∀ j ≤ N, ∀ (w : ℕ) [NeZero w], IsPrefixSide n L C_L H N j (L ^ j * w) →
            ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
              A * Real.exp (-(c * w / stepM n L H (N - j))))) :
    ∃ H₀ C : ℝ, 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧ Pfx H β b ∧
        ∀ j ≤ gridTop n L H β, ∀ (w : ℕ) [NeZero w],
          IsPrefixSide n L C_L H (gridTop n L H β) j (L ^ j * w) →
          ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
            C * Real.exp (-(c * w / stepM n L H (gridTop n L H β - j))) := by
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨H₁, hH₁, noExit⟩ := hExit n L hn hL₂ α ζ C_L ρ hRate D E hD hE
  obtain ⟨H₂, C₁, _, _, increment⟩ := hInc n L hn hL₂ D E hD hE
  obtain ⟨H₃, C₂, _, _, comparison⟩ := hCompare n L hn hL₂ α ζ C_L ρ hRate D E hD hE
  obtain ⟨_, H₄, _, _, grid⟩ := hGrid n L hn hL₂ D hD
  let H₀ := max (max H₁ H₂) (max H₃ (max H₄ H₅))
  let C := max C₁ (max C₂ A)
  have h₁ : H₁ ≤ H₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : H₂ ≤ H₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : H₃ ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : H₄ ≤ H₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₅ : H₅ ≤ H₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨H₀, C, hH₁.trans_le h₁, ?_⟩
  intro H β hH hβ
  have hH' : 1 < H := (hH₁.trans_le h₁).trans_le hH
  obtain ⟨b, hb, stopped, available⟩ := hAvailable H β (h₅.trans hH) hβ
  have ranges := noExit H β (h₁.trans hH) hβ b hb stopped
  obtain ⟨data, side⟩ := available ranges
  have gamma_nonneg : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have b_pos : ∀ j ≤ gridTop n L H β, 0 < b j := by
    intro j hj
    apply lt_of_lt_of_le ?_ (ranges j hj).1
    unfold stepH
    positivity
  have intrinsic := hIntrinsic n hn φ hφ L hL C_L c A H β hC_L hc hA hH' hβ b hb b_pos
    (fun j hj w _ hw => side j hj w (drift_square_prefix_side C_L H hw))
  have scale_pos j (hj : j ≤ gridTop n L H β) B
      (hB : IsRemaining n β ((L : ℝ) ^ j) B) : 1 < B :=
    hH'.trans_le ((grid H β (h₄.trans hH) hβ).2.1 j hj B hB).1
  refine ⟨b, ⟨intrinsic, ?_, ?_⟩, data, ?_⟩
  · intro i hi B hB
    have hB' := scale_pos i hi.le B hB
    have hlog := Real.log_nonneg hB'.le
    exact (increment H β (h₂.trans hH) hβ α ζ b stopped ranges i hi B hB).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro j hj B hB
    have hB' := scale_pos j hj B hB
    have hlog := Real.log_nonneg hB'.le
    obtain ⟨h₁, h₂⟩ := comparison H β (h₃.trans hH) hβ b hb stopped ranges j hj B hB
    have hC : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC (by positivity)), h₂.trans hC⟩
  · intro j hj w _ hw e v h
    exact (side j hj w hw e v h).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

/-- The exact full and light targets use the same inner assembly.
The light form can fix the cutoff at the lower threshold P₀. -/
private theorem assembleTheoremBFromInput
    (hInput : DriftAssemblyInput)
    (hExit : DriftNoExit.Stmt) (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hGrid : DriftGridCalculus.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt) :
    TheoremB.Stmt ∧ TheoremB.LightStmt := by
  have setup :
      ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∃ (α ζ : ℕ → ℝ) (ρ C_L c : ℝ) (G : StepGeometry) (a : ℕ → PolyCoef)
        (σ : ℕ → ℕ → ℝ),
        3 ≤ C_L ∧ 0 < c ∧ HasDriftRate n L α ζ C_L ρ ∧
        G.IsValid φ L C_L ∧ (∀ i, CoefBound (a i) σ C_L) ∧
        ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ,
          ∀ D : ℝ, D₀ ≤ D → ∃ H₀ C : ℝ, 1 < H₀ ∧
            ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
              let N := gridTop n L H β
              ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧
                (∃ Y : ℕ → BulkData n, ∀ j ≤ N, ∀ R : ℕ,
                  IsPrefixSide n L C_L H N j R →
                    IsRegularPrefix φ L G a H P D β N b Y j R) ∧
                ∀ j ≤ N, ∀ (w : ℕ) [NeZero w], IsPrefixSide n L C_L H N j (L ^ j * w) →
                  ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
                    C * Real.exp (-(c * w / stepM n L H (N - j))) := by
    intro n hn φ hφ
    obtain ⟨L₀, hL₀, data⟩ := hInput n hn φ hφ
    refine ⟨L₀, ?_⟩
    intro L _ hL hdyadic
    obtain ⟨α, ζ, ρ, C_L, c, G, a, σ, hC_L, hc, rate, geom, coef, P₀, params⟩ :=
      data L hL hdyadic
    refine ⟨α, ζ, ρ, C_L, c, G, a, σ, hC_L, hc, rate, geom, coef, P₀, ?_⟩
    intro P hP
    obtain ⟨D₀, hD₀, cuts⟩ := params P hP
    refine ⟨D₀, ?_⟩
    intro D hD
    obtain ⟨H₅, E, A, hE, hA, step⟩ := cuts D hD
    let Pfx := fun H β b => ∃ Y : ℕ → BulkData n, ∀ j ≤ gridTop n L H β, ∀ R : ℕ,
      IsPrefixSide n L C_L H (gridTop n L H β) j R →
        IsRegularPrefix φ L G a H P D β (gridTop n L H β) b Y j R
    have available H β (hH : H₅ ≤ H) (hβ : H ≤ β) := step H β hH hβ
    refine assembleDriftAtCutoffs hExit hInc hCompare hGrid hIntrinsic hn (hL₀.trans hL)
      hφ α ζ C_L ρ c hC_L hc rate D E A H₅ (hD₀.trans hD) hE hA Pfx ?_
    · intro H β hH hβ
      obtain ⟨b, Y, hb, stopped, side⟩ := available H β hH hβ
      exact ⟨b, hb, stopped, fun ranges => ⟨⟨Y, (side ranges).1⟩, (side ranges).2⟩⟩
  constructor
  · intro n hn φ hφ
    obtain ⟨L₀, params⟩ := setup n hn φ hφ
    refine ⟨L₀, ?_⟩
    intro L _ hL hdyadic
    obtain ⟨α, ζ, ρ, C_L, c, G, a, σ, hC_L, hc, rate, geom, coef, P₀, cuts⟩ :=
      params L hL hdyadic
    refine ⟨α, ζ, ρ, C_L, G, a, σ, rate.2.1, rate.2.2.1, hC_L,
      rate.2.2.2, geom, coef, P₀, ?_⟩
    intro P hP
    obtain ⟨D₀, estimates⟩ := cuts P hP
    refine ⟨D₀, ?_⟩
    intro D hD
    obtain ⟨H₀, C, hH₀, family⟩ := estimates D hD
    refine ⟨H₀, C, hH₀, ?_⟩
    intro H β hH hβ
    obtain ⟨b, bounds, prefixData, side⟩ := family H β hH hβ
    exact ⟨b, bounds, prefixData⟩
  · intro n hn φ hφ
    obtain ⟨L₀, params⟩ := setup n hn φ hφ
    refine ⟨L₀, ?_⟩
    intro L _ hL hdyadic
    obtain ⟨α, ζ, ρ, C_L, c, G, a, σ, hC_L, hc, rate, geom, coef, P₀, cuts⟩ :=
      params L hL hdyadic
    obtain ⟨D₀, estimates⟩ := cuts P₀ le_rfl
    refine ⟨α, ζ, ρ, C_L, c, rate.2.1, rate.2.2.1, hC_L, hc, rate.2.2.2, D₀, ?_⟩
    intro D hD
    obtain ⟨H₀, C, hH₀, family⟩ := estimates D hD
    refine ⟨H₀, C, hH₀, ?_⟩
    intro H β hH hβ
    obtain ⟨b, bounds, prefixData, side⟩ := family H β hH hβ
    exact ⟨b, bounds, side⟩

/-- Theorem B and its light form, L346–364 and L2635–2678, from the named statements. -/
theorem assembleTheoremB
    (hTower : OrdinaryTower.Stmt) (hBox : FormalBox.Stmt) (hRate : DriftRate.Stmt)
    (hRun : OrdinaryRun.Stmt) (hBridge : SquarePrefix.Stmt) (hClass : SquareDensityClass.Stmt)
    (hSide : DriftFiniteSide.Stmt) (hExit : DriftNoExit.Stmt) (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hGrid : DriftGridCalculus.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt) : TheoremB.Stmt ∧ TheoremB.LightStmt :=
  assembleTheoremBFromInput (driftAssemblyInput hTower hBox hRate hRun hBridge hClass hSide)
    hExit hInc hCompare hGrid hIntrinsic

end SigmaModel
