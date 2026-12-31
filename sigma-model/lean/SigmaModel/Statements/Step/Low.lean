module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Defs.Step.FormalEval

/-!
# The terms of low order (l.step.restore/{moments,kernels,low,energy}; paper, L2005-L2095)

`X.smoothOut = X.highOut + X.smoothSingles + (X.lowOut - X.smoothSingles)`. The first part is
bounded in `ExpLog`, the second in `Contract`. The third consists of single ordinary factors of
order two and four, their squares and pairs. It is computed in four steps:
* `LowExpansion`: the ordinary exponents at one origin are their formal expansion, for each noise;
* `LowMoments`: the third part, gathered in the ball, is the formal logarithm with the short
  kernels;
* `LowKernels`: the short kernels are replaced by the exact ones; then `FormalOrders` leaves `𝒟_2,
  𝒟_4`;
* `ModelTaylor`: `𝒟_2, 𝒟_4` are the energy and the next polynomials (`FormalMatch`), up to order
  six. `LowAway` and `NominalTerms` bound what lies outside the balls. `RawError` collects
  everything.

The order of the replacements is that of the paper: cutoffs are removed at fixed supports, the
polynomial moments are computed with short kernels, where separated factors are independent, and
only then the kernels are changed, in the sum over all pairs (L2050-L2060).
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

section Exponents

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

open Classical in
/-- The ordinary exponents of order `2(j+1)` with origin `Y`, without the old smooth errors: terms
of finite range for `j = 0`, trace and tangent term, old polynomials. Only the blocks count whose
supports lie in the ball `𝓑_Y`. -/
noncomputable def StepOn.lowExpo (j : Fin 2) (Y : G') : ℝ :=
  (if j = 0 then X.locExp s Y else 0) +
    ∑ P ∈ (X.T'.ball X.M' Y).powerset.filter fun P =>
        wide X.g X.T' X.M 20 (insert Y P) ⊆ X.T'.ball X.M' Y,
      (X.matExp s j.castSucc Y P + X.polyExp s (j + 1) Y P)

open Classical in
/-- A noise on the free sites as a field on all sites, zero elsewhere. -/
noncomputable def StepOn.noiseField (B : Finset G') (Z : X.free B ∅ × Fin n → ℝ) (x : G) : Amb n :=
  if h : x ∈ X.free B ∅ then WithLp.toLp 2 fun i => Z (⟨x, h⟩, i) else 0

/-- The state without marks in the region `B` with output `V` and noise `Z`. -/
noncomputable def StepOn.calmState (B : Finset G') (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ) : StepState n G G' :=
  ⟨B, ∅, V, X.sample B ∅ V (fun y => X.parent V y) Z⟩

end Exponents

/-- **The formal expansion of the exponents** (L2040-L2046), a deterministic statement: for every
noise in the event `𝒜` and all output chords below `4u'`, the ordinary exponents at the origin `Y`
are the evaluated series of `FormalInput.exponentAt` with the short kernels, up to `g⁶`; and those
of order two up to `g⁴`. The bounds hold through eight derivatives in the output, uniformly in the
noise. The region is any set of blocks which contains the ball. `exponentAt` is `g² ∑ W`, so the
power of `g` is `j - 2`; the coefficients with `j < 4` vanish for exact kernels and are
exponentially small in `M` here.

Proof: the terms of `exponentAt` are those of `locExp, matExp, polyExp` with the same origins; the
Möbius sums over blocks add up to the full matrices, up to walks and polynomials which leave the
ball (cost `e^{-c_L M}`). Taylor's formula in `g` at fixed `v, Z`; all spins stay within `C_L g
X_*^C` of the pole. -/
def LowExpansion.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    let I := X₀.shortIn n
    let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
    I.AvgOne ∧ ∀ (Y : Lattice) (B : Finset Lattice), Periods.plane.ball X₀.M' Y ⊆ B →
      ∀ Z ∈ X.calm B K,
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let W := fun (j : Fin 2) (V : Config Lattice n) => X.lowExpo (X.calmState B V Z) j Y
        let formal := fun (N : ℕ) (V : Config Lattice n) =>
          ∑ j ∈ Finset.range N, X₀.eps ^ ((j : ℤ) - 2) *
            (PowerSeries.coeff j (I.exponentAt Y)).eval
              (X₀.legs Y V (X.noiseField B Z))
        (∀ j < 8, ∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          (PowerSeries.coeff j (I.exponentAt Y)).HasEvalJets
            (fun V' => X₀.legs Y V' (X.noiseField B Z)) 8 V) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => W 0 V + W 1 V - formal 8 V)
            (K * X₀.eps ^ 6 * X₀.big ^ m) ∧
          Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => W 0 V - formal 6 V)
            (K * X₀.eps ^ 4 * X₀.big ^ m) ∧
          Periods.plane.SmoothLe 8 X₀.u' Y E (W 0) (K * X₀.eps ^ 2 * X₀.big ^ m) ∧
          Periods.plane.SmoothLe 8 X₀.u' Y E (W 1) (K * X₀.eps ^ 4 * X₀.big ^ m)

/-- **The logarithm of low order in a ball** (l.step.restore/moments, L2011-L2048). On the plane
the terms of total order below six, without the old smooth errors, gathered in the ball of `Y`,
are the formal logarithm through the order five, with the short kernels and without cutoffs.

Proof: `LowOrder` writes the left side as means of single factors, half the means of their squares
and half the covariances. Pairs with disjoint supports are independent, so the sum over the second
factor may be extended to all origins. Outside `𝒜` everything is `e^{-c p²/K}` (L2030-L2036); on
`𝒜` all cutoffs are one, also in `𝔼[χ W²] - 𝔼[χ W]²` for a repetition. `LowExpansion` replaces the
exponents (`FormalBounds` and `FormalDegree` bound its series at spins of size `X_*^C`), and
`FormalExpectation` computes the Gaussian moments of the polynomials. -/
def LowMoments.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ), X₀.Admits r δ κ D true →
      ∀ Y : Lattice,
        let X := X₀.onPlane D
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        (∀ j < 6, ∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          ((X₀.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X₀.legs Y V' 0) r V) ∧
        Periods.plane.SmoothLe r X₀.u' Y E (fun V =>
          (X.lowOut - X.smoothSingles).gather Periods.plane X₀.M' Y
              (Periods.plane.ball X₀.M' Y) E V -
            ((∑ j ∈ Finset.range 6, X₀.eps ^ j *
              ((X₀.shortIn n).lowCoef j Y).eval (X₀.legs Y V 0) : ℝ) : 𝕜))
          (K * X₀.eps ^ 6 * X₀.big ^ m)

/-- **Exact kernels** (l.step.restore/kernels, L2048-L2066): with the exact kernels of the step
the formal logarithm is `g² 𝒟_2 + g⁴ 𝒟_4`. The short kernels differ by `C_L e^{-c_L M}` in
exponential sums (`Obs` window bounds), `FormalBounds` gives the difference of the series, also
for pairs, `FormalDegree` the number of legs, and `FormalOrders` the orders. The arguments vanish
outside the ball, which is part of both sides. -/
def LowKernels.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ => ∀ Y : Lattice,
    let I := X₀.formalIn n
    let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
    (∀ (V : Config Lattice n), (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
      (∀ j < 6, ((X₀.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
        (I.second Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V ∧
        (I.fourth Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
    Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V : Config Lattice n =>
        ∑ j ∈ Finset.range 6, X₀.eps ^ j * ((X₀.shortIn n).lowCoef j Y).eval (X₀.legs Y V 0) -
          (X₀.eps ^ 2 * (I.second Y).eval (X₀.legs Y V 0) +
            X₀.eps ^ 4 * (I.fourth Y).eval (X₀.legs Y V 0)))
      (K * X₀.eps ^ 6 * X₀.big ^ m)

/-- The constant `g² d_2 + g⁴ d_4` (L2066, L2168). -/
noncomputable def StepData.drop (X : StepData) (n : ℕ) : ℝ :=
  X.eps ^ 2 * (X.formalOut n).d₂ + X.eps ^ 4 * (X.formalOut n).d₄

/-- **The formal result is the energy with the next polynomials** (l.step.restore/energy,
L2084-L2095). In the ball of `Y`, `g² 𝒟_2 + g⁴ 𝒟_4` is the gathered nominal family: the constant,
the energy with the coefficient `α + ζ/b`, and the polynomials with the prefactors of `b_- = b + α
+ ζ/b`.

Proof: `FormalMatch` at `Y` (`FormalSymmetry` moves the origin), evaluated at `g v = Π_{V_Y} V`,
where the polynomials are exact. The omitted products are `ζ/b` times the quartic term, `α + ζ/b`
times the sextic term, `b_-⁻¹ - b⁻¹` times the last quadratic term, `ζ` times the quartic part of
the energy, and the energy beyond the order `g⁴`. Terms of the families which leave the ball cost
`e^{-c_L M'}`. -/
def ModelTaylor.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → Uniformly n Cl fun m K X₀ =>
    ∀ (e v : Amb n) (h : IsFrame e v) (Y : Lattice),
      let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) h
      let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
      (∀ (V : Config Lattice n),
        (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          ((X₀.formalIn n).second Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V ∧
          ((X₀.formalIn n).fourth Y).HasEvalJets (fun V' => X₀.legs Y V' 0) 8 V) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
        X₀.eps ^ 2 * ((X₀.formalIn n).second Y).eval (X₀.legs Y V 0) +
          X₀.eps ^ 4 * ((X₀.formalIn n).fourth Y).eval (X₀.legs Y V 0) -
          (R.nominal (X₀.drop n) (X₀.increment n)).gather Periods.plane X₀.M' Y
            (Periods.plane.ball X₀.M' Y) E V)
        (K * X₀.eps ^ 6 * X₀.big ^ m)

/-- **Low orders outside the balls** (L2008-L2010), on the plane and on every torus: terms of
finite range, walks and pairs of them lie in the ball of their origin (the anchor of a pair is the
average of the two origins, and both supports lie in the ball of each). There remain old
polynomials with displacements above `M`, whose coefficients are at most `C_L e^{-c_L M}`. -/
def LowAway.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForDiskSteps n Cl fun m K r _ _ X => ((X.lowOut - X.smoothSingles).away X.T' X.M').NormLe
      X.T' r X.M' X.u' s (K * X.eps ^ 6 * X.big ^ m)

/-- **The terms of the energy** (L2068-L2080): the affine coefficients add up to one in both
directions, and the terms are bounded with their loads by `C (u')²`, with `C` independent of `L`.
Uses `IsRegularStep` for `c₀ + 𝖤'(0)² = 1` and the decay of `𝖤'`. -/
def EnergyTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ C : ℝ, 0 < C ∧
    Uniformly n Cl fun _ _ X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
      R.energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
        R.energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' s (C * X₀.u' ^ 2) ∧
        ∀ (μ : Fin 2) (Y : Lattice),
          HasSum (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
            R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1 ∧
          ∀ S : Finset (Finset Lattice × Finset (EdgeOf Lattice)),
            ∑ p ∈ S, Real.exp (s * Periods.plane.load X₀.M' p.1) *
              ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ ≤ C

/-- **The terms of the polynomials** (L2082, L2090-L2095, L2130-L2134) at a complex strength `B`
close to `b`: each type `(j, 2h)` is bounded by `C_L g^{2j} p^{2h}`; the terms outside the balls
are exponentially small, for the energy too; and a change of the strength costs `(u')² |B - B'|`
times a small factor. -/
def NominalTerms.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    Uniformly n Cl fun m K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v) (B : 𝕜),
      ‖B - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
      let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
      (R.polyRaw B).IsLocal Periods.plane 8 X₀.u' ∧
        (R.polyRaw B).NormLe Periods.plane 8 X₀.M' X₀.u' s (K * X₀.eps ^ 2 * X₀.big ^ m) ∧
        (∀ d : 𝕜, (R.nominal d (B - (X₀.b : 𝕜))).away Periods.plane X₀.M' |>.NormLe Periods.plane 8
          X₀.M' X₀.u' s (K * X₀.eps ^ 6 * X₀.big ^ m)) ∧
        ∀ B' : 𝕜, ‖B' - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
          (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 8 X₀.M' X₀.u' s
            (X₀.eps * X₀.u' ^ 2 * ‖B - B'‖)

/-- The formal increment is bounded before the comparison with tails at `b_-`
(l.step.restore/low, L2081–L2092). Uses the scalar extraction bounds of `FormalBounds` and
`FormalMatch`, and `b ≥ 1` from `LargeStep`. -/
def StepIncrementBound.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X => |X.increment n| ≤ K

/-- **The raw smooth errors are the nominal family up to `R₀`** (l.step.restore/low, L2064-L2098):
`R₀ = C_s ℓ⁻² δ + C_L g⁶ X_*^C`, with `C_s` independent of `L`, on the plane and on every torus,
after the terms in a ball have been added. On a torus the nominal family is folded.

Proof: `ExpLog` for `highOut`, `Contract` for `smoothSingles`. In the ball a torus term is the
bulk term (`RawStructure`), and `LowMoments`, `LowKernels`, `ModelTaylor` apply; outside,
`LowAway` and `NominalTerms`. `FoldTermBound` controls the folded norm.
`StepIncrementBound` and
`LargeStep` put `b_-` within `b/4` of `b` before applying `ModelTaylor` and `NominalTerms`. -/
def RawError.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs : ℝ, 0 < Cs ∧
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ m K r δ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let N := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
      ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe X.T' r X₀.M' X₀.u' s
        (Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m)

end SigmaModel




