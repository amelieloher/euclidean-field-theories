module

public import SigmaModel.Defs.Count.Periods
public import SigmaModel.Defs.Count.Remainder
public import SigmaModel.Statements.Reflection.Periods

/-!
# p.count.rotation and p.count.rotation/terminal (L7043–L7050, L7094–L7111)

First compare the two rotated lattices with fixed terminal periods. Only the last
step of the assembly uses the special columns of the shifted rectangle.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Matrix Topology

namespace SigmaModel

/-- L6650 at fixed terminal periods, using the scale of (e.grid). -/
noncomputable def countInclinedLogDiff (n L : ℕ) (H β : ℝ) (hL : 0 < L)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) : ℝ :=
  let h := L ^ gridTop n L H β
  let hh : 0 < h := pow_pos hL _
  Real.log (countInclinedPartition .plus n β h D hh hD) -
    Real.log (countInclinedPartition .minus n β h D hh hD)

/-- L7046–L7047, with legality supplied by positivity of the two input lengths. -/
noncomputable def countShiftLogDiff (n : ℕ) (β : ℝ) (b m : ℕ) (hb : 0 < b) (hm : 0 < m) : ℝ :=
  letI : NeZero (25 * b) := ⟨by positivity⟩
  letI : NeZero (4200 * m * b) := ⟨by positivity⟩
  Real.log (countShiftPartition n β b m hb hm) -
    Real.log (partitionFn β (25 * b) (4200 * m * b) n)

/-- p.count.rotation, L7110. The shortest terminal period is `5k`, the plus matrix
is sheared by `49m`, and the minus matrix is a quarter-turned rectangle.
Use `Bg.LatticeShortest`, `Bg.LatticeBasis`, `PeriodSquareSymmetry` and
`quotientPeriod_rectangle` for the changes of presentation. -/
def CountRotationBasis.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ) (h k m : ℕ), ∀ (hh : 0 < h) (hk : 0 < k) (hm : 0 < m),
    let D := countComparisonMatrix k m
    let hD := countComparisonMatrix_det k m hk hm
    (Periods.ofSubgroup (Bg.periodLattice D)).Long (5 * k) ∧
    Real.log (countInclinedPartition .plus n β h D hh hD) -
      Real.log (countInclinedPartition .minus n β h D hh hD) =
        countShiftLogDiff n β (k * h) m (Nat.mul_pos hk hh) hm

/-- p.count.rotation/terminal, L7094–L7103. A fixed finite depth controls the old
remainders and leaves a geometric tail. Only eventual inequalities at each fixed
depth are required, so the `j`-th inequality may start after a depth-dependent temperature. -/
def CountFiniteDepth.Stmt : Prop :=
  ∀ (C : ℝ) (d e : ℕ → ℝ → ℝ), 0 ≤ C →
    (∀ j, ∀ᶠ β in atTop, 0 ≤ d j β ∧ d j β ≤ C) →
    (∀ j, Tendsto (e j) atTop (𝓝 0)) →
    (∀ j, ∀ᶠ β in atTop, d j β ≤ d (j + 1) β / 2 + e j β) →
    Tendsto (d 0) atTop (𝓝 0)

/-- p.count.rotation/terminal, L7104–L7108. A comparison of two real densities after
volume subtraction. The bounds from the common cap of configurations give a strictly
positive mass for each density. The uniform difference of the integrands follows by
telescoping the finite signed cover and the smooth exponent.
Integrability here is a property of the regular density form and `ObserveMass`. -/
def CountTerminalMass.Stmt : Prop :=
  ∀ {G : Type} [Fintype G] (n : ℕ) (f f' : ℝ → Config G n → ℝ) (c : ℝ), 0 < c →
    (∀ᶠ β in atTop, Integrable (f β) (productUnif G n) ∧ Integrable (f' β) (productUnif G n)) →
    (∀ᶠ β in atTop, c ≤ ∫ q, f β q ∂productUnif G n) →
    (∀ᶠ β in atTop, c ≤ ∫ q, f' β q ∂productUnif G n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop, ∀ q, |f β q - f' β q| ≤ ε) →
    Tendsto (fun β => Real.log (∫ q, f β q ∂productUnif G n) -
      Real.log (∫ q, f' β q ∂productUnif G n)) atTop (𝓝 0)

/-- p.count.rotation/terminal, L7104–L7108. At fixed final periods the common masks let
one compare the two exponents term by term, and telescoping the finite cover yields the
difference bound. On a cap where every chord is short, the cover is one. The regular
input class supplies the measurable coefficients and the bounds used for integrability. -/
def CountTerminalIntegrands.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (U : Periods G) (w : ℝ), 3 ≤ w → U.Long w →
    ∀ (M : ℕ) (u δ ω c B d R c₀ bmin bmax : ℝ) (σ : ℕ → ℕ → ℝ),
    0 < M → 0 < u → 0 < δ → 0 < ω → 0 < c → 0 < B →
    0 < d → 0 < R → 0 < c₀ → 0 < bmin → bmin ≤ bmax →
    ∃ K cap : ℝ, 0 < K ∧ 0 < cap ∧
    ∀ (b : ℝ), bmin ≤ b → b ≤ bmax →
    ∀ (i : ℕ) (ε ε' : ℕ → EdgeCoef) (a a' : PolyCoef) (e e' : CountRemainder n G) (t : ℝ),
      0 ≤ t → (ε i).DistLe 0 c B → (ε' i).DistLe 0 c B → (ε i).DistLe (ε' i) c t →
      CoefBound a σ B → CoefBound a' σ B → CoefBound (a - a') σ t →
      e.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w →
      e'.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w →
      let dist := (e - e').norm U 7 M u 32 δ ω
      dist < ∞ →
      let f := U.densityForm (StepGeometry.ofRoots c₀ d R ε)
        i turnCodes b u a (0 : ℂ) e.smooth e.cover
      let f' := U.densityForm (StepGeometry.ofRoots c₀ d R ε')
        i turnCodes b u a' (0 : ℂ) e'.smooth e'.cover
      (∀ q, (f q).im = 0 ∧ (f' q).im = 0 ∧ 0 ≤ (f q).re ∧ 0 ≤ (f' q).re) →
      Integrable (fun q => (f q).re) (productUnif G n) ∧
      Integrable (fun q => (f' q).re) (productUnif G n) ∧
      (∀ q, ‖f q - f' q‖ ≤ K * (dist.toReal + t)) ∧
      cap ≤ ∫ q, (f q).re ∂productUnif G n ∧ cap ≤ ∫ q, (f' q).re ∂productUnif G n

/-- The inclined partition comparison (L6650, L7094–L7108).
The theorem `countRotationTerminal` assembles this limit from the actual runs. -/
def CountRotationTerminal.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) (hL : 2 ≤ L), L₀ ≤ L → IsDyadic L →
    ∃ P₀ Clog : ℝ, 1000 < P₀ ∧ 0 < Clog ∧ ∀ P Dlog : ℝ, P₀ ≤ P → Clog * P + 2 < Dlog →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ w : ℝ, 3 ≤ w ∧ ∀ D : Matrix (Fin 2) (Fin 2) ℤ, ∀ hD : D.det ≠ 0,
      (Periods.ofSubgroup (Bg.periodLattice D)).Long w →
      Tendsto (fun β => countInclinedLogDiff n L H β (by omega) D hD) atTop (𝓝 0)

/-- p.count.rotation, L7043–L7050 and L7052–L7111. The cutoff on `k` is chosen
with the regular parameters and `H`, before the integer `m` and the temperature.
`CountRotationBasis` and `CountRotationTerminal` compare exactly the partition
functions used by the shifted trace at L7187–L7191. -/
def CountRotation.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) (hL : 2 ≤ L), L₀ ≤ L → IsDyadic L →
    ∃ P₀ Clog : ℝ, 1000 < P₀ ∧ 0 < Clog ∧ ∀ P Dlog : ℝ, P₀ ≤ P → Clog * P + 2 < Dlog →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ k₀ : ℕ, ∀ (k : ℕ) (hk : k₀ + 1 ≤ k) (m : ℕ) (hm : 0 < m),
      let hkpos : 0 < k := by omega
      let hLpos : 0 < L := by omega
      Tendsto (fun β =>
        let b := k * L ^ gridTop n L H β
        countShiftLogDiff n β b m (Nat.mul_pos hkpos (pow_pos hLpos _)) hm) atTop (𝓝 0)

end SigmaModel
