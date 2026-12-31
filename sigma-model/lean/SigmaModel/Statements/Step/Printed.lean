module

public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Statements.Step.Step

/-!
# Printed forms of l.step.restore and t.step (Paper 1, L1990-L2147)

The older statements choose the constant of the cover norm together with `C_L`, and the constant of
the error of the strength after `P_cut` and `D_log`. Here both are fixed as printed.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- l.step.restore (L1990-L2003) with the constant `C` of the cover norm (L2002, "at most
`C g^{1/4} e^{-√p}`") chosen with `Cs`, before `L`, the bulk input and `C_L`. All other clauses
are those of `Restore.At`. -/
def RestorePrinted.At (disk : Bool) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs C : ℝ, 0 < Cs ∧ 0 < C ∧
    ForBulk (disk := disk) n Cl fun {𝕜} _ {G G'} _ _ m K r δ _ w X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      let F' := R.smoothOn X.T' X.smoothOut
      let K' := R.coverOn X.T' X.smoothOut X.coverOut
      let R₀ := Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m
      let κ' := C * X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)
      (X₀.nextBulk D h).IsRegular X₀.sym r X₀.M' X₀.u' s R₀ κ' ∧
        X₀.u' ^ 2 * ‖R.shift - ((X₀.increment n : ℝ) : 𝕜)‖ ≤ R₀ ∧
        F'.IsRegular X.T' r X₀.M' X₀.u' s R₀ ∧ K'.IsRegular X.T' X₀.M' X₀.u' s κ' ∧
        (X₀.nextBulk D h).Agrees X.T' w F' K' ∧ R.RawTestsSummable ∧
        ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 ∧
        ∀ [Fintype G] [Fintype G'] (V : Config G' n),
          X₀.g.observe X.T X.T' X₀.b (X.T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly D.vol
              X.F X.K) V =
            X.T'.strengthForm X₀.S (X₀.lvl + 1) X₀.sym R.strength X₀.u' (X₀.formalOut n).poly
              (X₀.nextBulk D h).vol F' K' V

/-- l.step.restore with constants of the cover norm uniform in `L`, for the ordinary and the disk
cap. -/
def RestorePrinted.Stmt : Prop := ∀ (disk : Bool), RestorePrinted.At disk

/-- t.step (L2141-L2147) with the error `b_{i+1} - b_i = α_i + ζ_i/b_i + O_L(H(k)^{-2}
log^{D_log} H(k))` (L2149) with the implied constant `4`, independent of `P_cut` and `D_log` (and
here also of `L`). All other clauses are those of `Step.Stmt`, which follows with `E = 4`. -/
def StepPrinted.Stmt : Prop :=
  ∀ (n : ℕ) (𝒞 : StepClass), 3 ≤ n → ∃ (L₀ : ℕ) (P₀ Clog : ℝ), 1000 < P₀ ∧ 0 < Clog ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (U : ℝ),
      𝒯.n = n → 𝒯.IsRegular 𝒞 κ C ε → (∀ i, (𝒯.grid i).side = L ∨ (𝒯.grid i).side = 5 * L) →
      (∀ i, CoefBound (𝒯.poly i) σ U) →
      ∃ C₀ : ℝ, 3 ≤ C₀ ∧ ∀ C_L : ℝ, C₀ ≤ C_L → ∀ P D : ℝ, P₀ ≤ P → Clog * P + 2 < D →
        ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ (H β : ℝ) (N : ℕ), H₀ ≤ H →
          stepH n L H N / 2 ≤ β → β ≤ 2 * stepH n L H N →
          let s : StepScales n := ⟨L, H, P, D, N⟩
          ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n), b 0 = β ∧ (Y 0).vol = 0 ∧
            ∀ j ≤ N, (∀ i < j, s.InRange i (b i)) →
              (𝒯.rules 𝒞.d 𝒞.R ε).HasPrefix s C_L β b Y j ∧
              ∀ i < j, |b (i + 1) - b i - (𝒯.α i + 𝒯.ζ i / b i)| ≤ 4 * s.h i * s.δ i ∧
                s.h (i + 1) / 3 ≤ b (i + 1) ∧ b (i + 1) ≤ 3 * s.h (i + 1)

end SigmaModel
