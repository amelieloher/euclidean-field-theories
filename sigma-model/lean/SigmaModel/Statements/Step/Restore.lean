module

public import SigmaModel.Statements.Step.Low

/-!
# Returning to the regular density (l.step.restore; paper, L1990-L2137)

The maps are those of `Defs/Step/Restore.lean`. For the bulk and for every torus over it:
* `RawStructure` (periods): what Section 6 needs about the raw families of Section 5 besides their
  bounds: unit bonds in the graphs, translations and square symmetries, agreement on small supports;
* `RestoreStructure` (periods): the same for the new families, and their normalisation;
* `RestoreBounds`: the bounds of the new smooth errors and of the strength, from `RawError`;
* `RestoreExponent`: the identity of the exponents, where all mask changes are collected;
* `ChangeBounds`: the mask changes satisfy the hypotheses of `CoverChanges` (p.exp.log/changes);
* `Restore`: l.step.restore. It is derived in `Assembly.lean`.

Everything is an explicit map of the input families and holds for complex families too; then the
output strength is complex (Section 16).
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- A nonzero raw smooth key retains the four unit bonds at its anchor (L1752, L2097).
Uses the widened primitive supports, retained by joins, and the anchor rule in `LogIdentity`. -/
def RawUnitBonds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun _ _ _ _ _ _ _ _ X =>
      ∀ Y P E, X.smoothOut Y P E ≠ 0 → ∀ μ, (Y, μ) ∈ E ∧ (Y - X.T'.step μ, μ) ∈ E

/-- The raw bulk lists preserve translation and square covariance (L1752, L2097–L2106).
Uses `SelectionsLocal`, the covariance of the kernels, and the geometry of `Defs/Exp/Place`. -/
def RawCovariance.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ _ X₀ D _ =>
      let B : BulkPart 𝕜 n := ⟨0, (X₀.onPlane D).smoothOut, (X₀.onPlane D).coverOut⟩
      B.IsCovariant X₀.sym

/-- Exact small-support matching of the raw lists (L2097–L2114, V3). The flag selects the
smooth list or the cover list. `SmallLayerProjection` unwraps selections, repeated factors and
joined supports. `WeightSplit` and `RegionFree` identify lifted marginals. The absolute sums of
`LogBounds` justify regrouping before comparing them. -/
def RawAgreement.At (cover : Bool) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ w X₀ D X =>
      let B : BulkPart 𝕜 n := if cover then ⟨0, 0, (X₀.onPlane D).coverOut⟩
        else ⟨0, (X₀.onPlane D).smoothOut, 0⟩
      B.Agrees X.T' w (if cover then 0 else X.smoothOut) (if cover then X.coverOut else 0)

/-- `RawAgreement` for every value of the parameter: the target of the proof. -/
def RawAgreement.Stmt : Prop := ∀ (cover : Bool), RawAgreement.At cover

/-- **The raw families of Section 5** (l.step.restore/periods, L2097-L2112, with L1752). For a
step `X` over the bulk input `D`: the graph of a raw term contains the four unit bonds of its
anchor. The raw bulk families have the translations and the square symmetries `sym`.
On small supports the raw torus families have the bulk functions, graphs and assigned bonds.

Proof: supports are neighbourhoods of blocks with three more layers (`wide`), so for a small
output support all input supports, windows and paths lift (`SmallLayerProjection`,
`SmallSupport`), also repetitions and joins, whose members lie in the union. All geometric choices
of Section 5 are invariant under `sym` about centres of blocks (`Defs/Exp/Place.lean`), and the
kernels are covariant. -/
def RawStructure.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ w X₀ D X =>
      let B : BulkPart 𝕜 n := ⟨0, (X₀.onPlane D).smoothOut, (X₀.onPlane D).coverOut⟩
      (∀ Y P E, X.smoothOut Y P E ≠ 0 → ∀ μ, (Y, μ) ∈ E ∧ (Y - X.T'.step μ, μ) ∈ E) ∧
        B.IsCovariant X₀.sym ∧ B.Agrees X.T' w X.smoothOut X.coverOut

/-- **The new families have the form of the class** (l.step.restore/periods, L2116-L2137). The new
smooth errors are local, invariant and smooth on every torus; in the bulk they have the
symmetries, value zero and affine coefficient zero; and the new families of the torus are those of
the bulk on small supports, since scalars are bulk sums and counter terms are folded.

Proof: the value and both affine coefficients of `counter` equal those of the raw key.
The new polynomials have zero affine coefficient (`FormalMatch`), and `S_Y^μ` has coefficient
one in direction `μ`. A symmetry `γ`
exchanges the coefficients of the two directions of the keys `X`, `γ X`, as it exchanges `S_Y^0,
S_Y^1`. `gather` commutes with symmetries. A folded connected support with a small image is one
lift (`SmallSupport`). A member of the joined cover with small support has only parts with small
supports. Uses `RawStructure`, `EnergyTerms`, `NominalTerms`, `ExpLog`. -/
def RestoreStructure.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ r _ _ w X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      (R.smoothOn X.T' X.smoothOut).IsLocal X.T' r X₀.u' ∧
        (X₀.nextBulk D h).IsCovariant X₀.sym ∧ (X₀.nextBulk D h).smooth.IsNormalised ∧
        (X₀.nextBulk D h).Agrees X.T' w (R.smoothOn X.T' X.smoothOut)
          (R.coverOn X.T' X.smoothOut X.coverOut)

/-- **The bounds of the new smooth errors and of the strength** (L2114-L2134). If the raw errors
are the nominal family up to `R₀` in the bulk and on the torus, the new errors are bounded by `C
R₀` and the strength `b' = b + ∑ a_X` is `b_- + O(R₀ / (u')²)`, with `C` independent of `L`.

Proof: let `G` be the gathered difference in the bulk. The test along a rotation of angle `u' x_μ`
gives `∑ e^{s h}(|c_X| + (u')²|a_X|) ≤ C R₀` for `G`, and `Δ = R.shift - (α + ζ/b)` is the sum of
its coefficients, since those of the nominal family add up to `α + ζ/b` (`EnergyTerms`;
polynomials have none). So `gather (raw - counter)` is the normalised `G`, plus `Δ` times
normalised energy terms, plus polynomials times differences of prefactors (`NominalTerms`). On the
torus the rest `nominal - counter` is folded, and gathering before or after folding gives the
same. -/
def RestoreBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ C : ℝ, 1 ≤ C ∧
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ K r _ _ _ X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v) (R₀ : ℝ), 0 ≤ R₀ → R₀ ≤ 1 →
      let R := X₀.restoration D h
      let N := R.nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
      ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
      (X₀.u' ^ 2 * ‖R.shift - ((X₀.increment n : ℝ) : 𝕜)‖ ≤ C * R₀) ∧
      (R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
        ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe X.T' r X₀.M' X₀.u' s R₀ →
          (R.smoothOn X.T' X.smoothOut).NormLe X.T' r X₀.M' X₀.u' s (C * R₀))

/-- Absolute value and affine extraction from the regular raw bulk jets (L2116–L2120).
No restored polynomial or folded counterterm is used. -/
def RawBulkTests.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (R : Restoration 𝕜 n) (r : ℕ) (s N : ℝ),
    2 ≤ r → 0 < R.u → 0 ≤ s → R.raw.IsRegular Periods.plane r R.M R.u s N →
      R.RawTestsSummable

open Classical in
/-- Absolute convergence of the folded counterterms and mask changes before regrouping
(l.step.restore/fold and l.step.restore/periods, L1885–L1893, L2114–L2137).
The raw tests, the polynomial bounds and the exponential bounds of the output energy
supply summable majorants at the lifted anchor. -/
def RestoreFoldSums.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ G'} _ _ _ _ _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
        ∀ (Y : G') (P : Finset G') (V : Config G' n),
          (∀ E : Finset (EdgeOf G'), Summable fun p :
            {p : Finset Lattice × Finset (EdgeOf Lattice) //
              p.1.image X.T'.proj = P ∧ p.2.image X.T'.projEdge = E} =>
              ‖R.counter (X.T'.lift Y) p.1.1 p.1.2 (fun x => V (X.T'.proj x))‖) ∧
          Summable fun Q : {Q : Finset Lattice // Q.image X.T'.proj = P} =>
            ‖R.restChange (X.T'.lift Y) Q.1 (fun x => V (X.T'.proj x))‖

/-- **The identity of the exponents** (L2075-L2080, L2097-L2100, L2116-L2137), on finite tori, at
every output and for every cover `K₁`: the density with the raw smooth errors, no polynomials and
the old strength is the density with the new smooth errors, the next polynomials, the new strength
and the new volume scalar, times the exponential of the mask changes.

Proof: the sum over all keys of `1_X counter_X`, compared with `∑ c_X + A E' + P'`. The multiples
of `S_Y` add up to zero on the common mask of the unit bonds, because `∑_X a_X = A` in both
directions (the quarter turn) and `∑ a^E_X = 1`. Absolute convergence from `ExpLog`,
`EnergyTerms`, `NominalTerms` and `RestoreFoldSums`. -/
def RestoreExponent.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ G'} _ _ _ _ _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
      ∀ [Fintype G'] (vol : 𝕜) (K₁ : WeightFamily 𝕜 n G') (V : Config G' n),
        X.T'.strengthForm X₀.S (X₀.lvl + 1) X₀.sym (X₀.b : 𝕜) X₀.u' 0 vol X.smoothOut K₁ V =
          X.T'.strengthForm X₀.S (X₀.lvl + 1) X₀.sym R.strength X₀.u' R.poly (vol - R.scalar)
              (R.smoothOn X.T' X.smoothOut) K₁ V *
            NormedSpace.exp (∑ P, R.changeOn X.T' X.smoothOut P V)

/-- **The mask changes are small and need a long bond** (L2075-L2080, L2088, L2130-L2134): the
hypotheses of `CoverChanges` for the changes with support `P`, on the plane and on every torus,
for every exponent `s` fixed before `L`.

Proof: `gatherChange` and the unmasked values are bounded by the norms of `ExpLog`; the multiples
of `S_Y` occur only where the unit bonds are short; a long bond costs `2 d_* u'` in the energy, an
enabled square `(u')²` with the decay of `𝖤'`. `|R.shift| ≤ C_L` by `RestoreBounds`. If the mask
`a_e` is zero, there is a long bond within `R_* log(2/u')`, inside the ball (`MaskBounds`). -/
def ChangeBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForBulk (disk := true) n Cl fun {_} _ {_ G'} _ _ m K _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let A := (X₀.restoration D h).changeOn X.T' X.smoothOut
      (∀ P, Measurable (A P)) ∧ (∀ P, DependsOn (A P) (P : Set G')) ∧
        (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, A P (rotConfig g V) = A P V) ∧
        (∀ P V, A P V ≠ 0 → P.Nonempty ∧ X.T'.Connected P ∧
          ∃ f ∈ X.T'.bondsIn P, X₀.u' < ‖X.T'.diff V f‖) ∧
        ∃ d : Finset G' → ℝ, (∀ P V, ‖A P V‖ ≤ d P) ∧
          SiteLe X.T' X₀.M' s id d (K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m)

/-- **The step on regular densities** (l.step.restore, L1990-L2003). For a regular step `X` over
the bulk input `D`, on the plane and on every torus, with `R₀ = C_s ℓ⁻² δ + C_L g⁶ X_*^C`, `C_s`
independent of `L`: the new bulk data `X₀.nextBulk D` are regular with the smooth bound `R₀` and
the cover bound `C_L g^{1/4} e^{-√p}`; the new strength is `b_- + O(R₀ / (u')²)`; the new families
of the torus are regular with the same bounds and agree with the bulk on small supports; and the
observed density has the form of d.obs.density with them. The volume scalar and the strength are
bulk sums.

For real families the strength is real and `strengthForm` is `densityForm` (`strengthForm_real`),
so the output is in the class of the input, one level later. The exponent `s` of the output is
arbitrary, that of the input is 32. The disk flag uses `ExpLogDisk` and `StepData.coverCap` at
L6976–L6988. The bulk tests converge absolutely (`RestoreExponent`), and the complex strength
stays in the radius `b/4` neighbourhood of `b` (L2128, L7017–L7019). -/
def Restore.At (disk : Bool := false) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs : ℝ, 0 < Cs ∧
    ForBulk (disk := disk) n Cl fun {𝕜} _ {G G'} _ _ m K r δ _ w X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      let F' := R.smoothOn X.T' X.smoothOut
      let K' := R.coverOn X.T' X.smoothOut X.coverOut
      let R₀ := Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m
      let κ' := K * X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)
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

/-- `Restore` for every value of the parameter: the target of the proof. -/
def Restore.Stmt : Prop := ∀ (disk : Bool), Restore.At disk

end SigmaModel




