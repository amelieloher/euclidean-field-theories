module

public import SigmaModel.Statements.Step.FormalSums

/-! Formal coefficient bound decomposition (u.s67.trees, L1943, L1962–L1963, L2050–L2060). -/

@[expose] public section


namespace SigmaModel


variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The coefficient bounds at each origin, using the primitive sums of FormalSums. -/
def FormalOriginBounds (I : FormalInput G G') (ω : G' → Leg G G' → ℝ) (K : ℝ) : Prop :=
  ∀ Y, (∀ j ≤ 7, (PowerSeries.coeff j (I.exponentAt Y)).NormLe (ω Y) K) ∧
    (∀ m ≤ 5, (I.lowCoef m Y).NormLe (ω Y) K) ∧
    (I.second Y).NormLe (ω Y) K ∧ (I.fourth Y).NormLe (ω Y) K ∧
    ∀ m ≤ 6, (PowerSeries.coeff m (I.energyAt Y)).NormLe (ω Y) K

/-- The connecting Wick edge controls the sum over the second origin. -/
def FormalConnectedBounds (I : FormalInput G G') (ω : G' → Leg G G' → ℝ)
    (c' K : ℝ) : Prop :=
  I.HasPairSums ∧ ∀ Y, ∀ i ≤ 5, ∀ j ≤ 5, ∃ N : G' → ℝ,
    (∀ Z, (gramCov I.n I.ops.cov (I.term i Y) (I.term j Z)).NormLe (ω Y) (N Z)) ∧
    Summable (fun Z => Real.exp (c' * I.coarse.dist Y Z) * N Z) ∧
    ∀ S : Finset G', ∑ Z ∈ S, Real.exp (c' * I.coarse.dist Y Z) * N Z ≤ K

/-- Telescoping one kernel or input tensor at a time (L2050–L2056). -/
def FormalReplacementBounds (I : FormalInput G G') (ω : G' → Leg G G' → ℝ)
    (c B K : ℝ) (σ : ℕ × ℕ → ℝ) : Prop :=
  ∀ (O' : StepOps G G') (a' : PolyCoef) (t : ℝ), 0 ≤ t →
    O'.SmallOn I.grid I.fine I.coarse c B → InBox σ (fun _ => B) a' →
    (I.ops.sub O').SmallOn I.grid I.fine I.coarse c t → InBox σ (fun _ => t) (I.poly - a') →
    let I' : FormalInput G G' := { I with ops := O', poly := a' }
    ∀ Y, (∀ j ≤ 7, (PowerSeries.coeff j (I.exponentAt Y - I'.exponentAt Y)).NormLe (ω Y)
        (K * t)) ∧
      (∀ m ≤ 5, (I.lowCoef m Y - I'.lowCoef m Y).NormLe (ω Y) (K * t)) ∧
      (I.second Y - I'.second Y).NormLe (ω Y) (K * t) ∧
      (I.fourth Y - I'.fourth Y).NormLe (ω Y) (K * t) ∧
      ∀ m ≤ 6, (PowerSeries.coeff m (I.energyAt Y - I'.energyAt Y)).NormLe (ω Y) (K * t)

/-- The three estimates with a common rate and bound. -/
def FormalBoundsParts.Stmt : Prop :=
  ∀ (n ℓ : ℕ) (c₀ c B : ℝ) (σ : ℕ × ℕ → ℝ), 0 < c → (∀ p, 0 < σ p) → ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧
    ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), g.IsLawful → g.side = ℓ → sym.Nonempty →
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G'),
        Periods.IsCoarse g T T' → ∀ (O : StepOps G G') (a : PolyCoef), O.SmallOn g T T' c B →
          InBox σ (fun _ => B) a →
          let I : FormalInput G G' := ⟨n, g, T, T', O, c₀, sym, a⟩
          let ω := anchorWeight g T T' c'
          FormalOriginBounds I ω K ∧ FormalConnectedBounds I ω c' K ∧
            FormalReplacementBounds I ω c B K σ

/-- Recover the pointwise grouping. -/
theorem formalBounds (h : FormalBoundsParts.Stmt) : FormalBounds.Stmt := by
  intro n ℓ c₀ c B σ hc hσ
  obtain ⟨c', K, hc', hK, h⟩ := h n ℓ c₀ c B σ hc hσ
  refine ⟨c', K, hc', hK, ?_⟩
  intro g sym hg hℓ hsym G G' _ _ T T' hT O a hO ha
  obtain ⟨hs, ⟨hp, hc⟩, hd⟩ := h g sym hg hℓ hsym G G' T T' hT O a hO ha
  exact ⟨hp, fun Y => ⟨(hs Y).1, (hs Y).2.1, (hs Y).2.2.1,
    (hs Y).2.2.2.1, (hs Y).2.2.2.2, hc Y⟩, hd⟩

end SigmaModel
