module

public import SigmaModel.Defs.Obs.Energy
public import SigmaModel.Statements.Obs.Window

/-!
# The energy near large differences (paper, L1204-L1299)

e.obs.energy, u.s45.precision and l.obs.energy for every regular step, on tori with any lattice of
periods.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- **The difference of the energies** (e.obs.energy, L1206-L1224), for arbitrary matrices, 0-1
output masks and vector fields. -/
def EnergyIdentity.Stmt : Prop :=
  ∀ (𝔅 𝔅' 𝔜 ℌ : Type) [Fintype 𝔅] [Fintype 𝔅'] [Fintype 𝔜] [Fintype ℌ] (n : ℕ)
      (D : EnergyData 𝔅 𝔅' 𝔜 ℌ n),
    0 ≤ D.c₀ → 0 ≤ D.u' → (∀ f, D.mask' f = 0 ∨ D.mask' f = 1) →
      D.input + (∑ Y, ‖D.obs Y‖ ^ 2) / 2 - D.output =
        ∑ e, D.F e + ∑ Y, D.B Y + ∑ f, (D.C f + D.U f + D.Z f) + ∑ h, D.N h

/-- **The error of the chosen direction** (L1281-L1287, L6861-L6865): for a mean of unit vectors
with the weights of a block. The right side of the second line is estimated along coordinate paths
by `SampledPaths`. -/
def MeanError.Stmt : Prop :=
  ∀ (n : ℕ) (g : StepGrid) (A : ℕ → ℝ) (s : Lattice → Sph n) (u : Amb n), g.IsRegular A →
    g.IsDirection (fun k => (s k : Amb n)) u →
      ‖g.mean (fun k => (s k : Amb n)) - u‖ ≤ 4 * (1 - ‖g.mean fun k => (s k : Amb n)‖ ^ 2) ∧
      1 - ‖g.mean fun k => (s k : Amb n)‖ ^ 2 =
        (∑ k ∈ g.block, ∑ k' ∈ g.block, g.weight k * g.weight k' * ‖(s k : Amb n) - s k'‖ ^ 2) / 2

/-- **The distance of a torus** has quadratic growth of balls, with one constant for all lattices of
periods. -/
def TorusSiteDist.Stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Periods G),
      IsSiteDist T.dist K

/-- **The precision on all sites** (u.s45.precision, L1237-L1248). `A_0 = (D^s)* D^s` for the
truncated rows `D^s = (𝖣_i^s, -Q)`, on every torus. It satisfies the hypotheses of l.obs.window with
constants depending on the side `ℓ`. `A = A_0[E, E]` is then immediate, because an omitted row
vanishes on `E`. Uses `Bg.BlockPoincare`. -/
def PrecisionBounds.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (c₀ c B : ℝ) (ℓ : ℕ), 0 < c₀ → 0 < c → ∃ a c₁ B₁ : ℝ, ∃ r₀ : ℕ,
      0 < a ∧ 0 < c₁ ∧ 0 < B₁ ∧
    ∀ (O : StepOps Lattice Lattice) (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
        (ε ε' : EdgeCoef),
      O.IsRegularStep g A F c₀ c B κ C ε ε' → g.side = ℓ →
        ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G'),
            Periods.IsCoarse g T T' →
          ∀ r : ℕ, r₀ ≤ r →
            IsWindowPrecision (((O.trunc g (r / 10 : ℕ)).fold T T').gram T.step c₀) T.dist c₁ B₁ a r

/-- **Omitted rows vanish at the free sites** (L1235-L1238). `D = (𝖣_i^s, -Q)` with a root of range
`s`; a row within `5M/2` of the marks does not see a site beyond `3M`. The root has range `s ≤ M/4`,
a difference costs one, and two sites of a block have distance at most `√2 ℓ`. For the truncated
kernels `O.trunc g s` the hypothesis on the range holds by definition; it also holds, with `s + 1`,
for a truncation by the distance of midpoints. -/
def OmittedRowsZero.Stmt : Prop :=
  ∀ (g : StepGrid) (O : StepOps Lattice Lattice) (c₀ s : ℝ)
    (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G') (M : ℕ)
    (m : Finset (Mark G G')), g.IsLawful → Periods.IsCoarse g T T' → O.avg = g.avg →
      (∀ e f, O.root e f ≠ 0 → euclNorm (e.1 - f.1) ≤ s) → 4 * s ≤ M → 100 * (g.side + 2) ≤ M →
        let U := O.fold T T'
        ∀ (ρ : RowOf G ⊕ G') (x : G),
          NearMarks g T T' m (5 * M / 2) (Sum.elim rowSite (T.blockBase g T') ρ) →
            ¬ NearMarks g T T' m (3 * M) x →
              Sum.elim (fun r => rowKer T.step c₀ U.root r x) (fun Y => -U.avg Y x) ρ = 0

/-- **The selected precision is the restriction of the full one** (L1238): if the rows outside `S`
vanish on `E`, then `D_S* D_S = D* D` on `E`. -/
def SelectedGram.Stmt : Prop :=
  ∀ {ρ V : Type} [Fintype ρ] (E : Finset V) (S : Finset ρ) (D : ρ → V → ℝ),
    (∀ r, r ∉ S → ∀ x ∈ E, D r x = 0) →
      ∀ x ∈ E, ∀ y ∈ E, ∑ r ∈ S, D r x * D r y = ∑ r, D r x * D r y

/-- **Parents of nearby sites are near** (u.s45.precision, L1246-L1247): if the output chords near
`x` are at most `t`, the parent spins of two sites at distance `r` differ by at most `4(1 + r/ℓ) t`.
Uses `IndexSpread`. -/
def ParentSpread.Stmt : Prop :=
  ∀ (g : StepGrid) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
      (T' : Periods G') (n : ℕ) (V : Config G' n)
    (x y : G) (r t : ℝ), g.IsLawful → Periods.IsCoarse g T T' → T.dist x y ≤ r →
      (∀ f : EdgeOf G', T.dist x (T.blockBase g T' f.1) ≤ 2 * r + 8 * g.side → ‖T'.diff V f‖ ≤ t) →
        ‖(V (T.blockOf g T' x) : Amb n) - V (T.blockOf g T' y)‖ ≤ 4 * (1 + r / g.side) * t

/-- **Energy near large differences** (l.obs.energy, L1253-L1259, proof L1261-L1297; L6861-L6865 for
the inclined grid). `m` are the marks of one component (`IsMarking`; that they are connected is not
used). Both the regular case and the extension are covered. Order: `c₁` and `ℓ₀` depend on the
classes and on `d, R`; then `ℓ`, `W`, and `θ`, which stands for "`H` large" (`LargeScales`). The
constant `c₁` does not depend on `ℓ, W`. Uses `EnergyIdentity`, `MeanError`, `SampledPaths`,
`MaskBounds`, `TorusStep`, `FoldBound`. -/
def EnergyLower.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (c₀ c B d R : ℝ) (n : ℕ), 0 < d → d < c₀ / 16 → c₀ < 1 → 0 < c →
      0 < B → 2 * √2 ≤ c * R →
    ∃ (c₁ : ℝ) (ℓ₀ : ℕ), 0 < c₁ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W →
        ∃ θ : ℝ, 0 < θ ∧
      ∀ (O : StepOps Lattice Lattice) (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
          (ε ε' : EdgeCoef),
        O.IsRegularStep g A F c₀ c B κ C ε ε' → g.side = ℓ →
          ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
              (T : Periods G) (T' : Periods G')
            (M : ℕ) (u u' : ℝ), Periods.IsCoarse g T T' → T.Long (100 * M) → 0 < u →
                u ≤ u' → u' ≤ 2 * u →
            θ⁻¹ ≤ M → (M : ℝ) ^ 2 * u ≤ θ → Real.exp (-θ * M) ≤ θ * u → Real.log (2 / u) ≤ θ * M →
              ∀ (clip : Bool) (q : Config G n) (V : Config G' n) (mhat : G' → Amb n)
                  (m : Finset (Mark G G')),
                (∀ Y, g.IsDirection (fun k => (q (T.siteOf g T' Y k) : Amb n)) (mhat Y)) →
                IsMarking g T T' M W u u' clip q V mhat m →
                  c₁ * u ^ 2 * m.card ≤ assignedEnergy
                      (energyData ((O.trunc g (cutRange M)).fold T T') T T' c₀ d R u u' clip
                    q V mhat) g T T' M m

end SigmaModel
