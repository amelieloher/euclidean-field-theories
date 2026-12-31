module

public import SigmaModel.Defs.Step.MovedIntegrand
public import SigmaModel.Statements.Exp.Main

/-!
# Contraction of the old smooth errors (l.step.contract; paper, L1798-L1895)

`Contract` is the lemma for the map `X.transfer` (x.s67.smoothop), on the plane and on all tori.
Its four parts are `MovedTail` (tail), `MovedOrbit` (short), `MovedLong` (long) for one old term,
and the sum over the terms with the passage to tori inside the proof of `Contract` (fold): on a
torus the terms of small supports are those of the bulk, and `MovedLong` holds for every torus, so
no difference of folded families has to be estimated. `SmoothSingles` writes the raw family
through single old terms.

Constants: `C_s` and `C₁` do not depend on `L`. The factor is `C_s / ℓ²` with the side `ℓ` of the
grid, `L` or `5L`; the terms `o_H(1)` of the paper are absorbed for large `H`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

open Classical in
/-- **The raw terms with one old smooth error** (x.s67.smoothop, L1799-L1804), for output chords
below `4u'`: the sum of the old terms which have the given output support, at the block of their
anchor. The sums are finite. From the definitions of `selections` and `weightIn`: without marks
the compulsory factor is one, there are no auxiliary draws and no fixed sites. -/
def SmoothSingles.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {_ G'} _ _ _ _ _ _ _ X => ∀ (Y : G') (P : Finset G')
      (E : Finset (EdgeOf G')) (V : Config G' n), (∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u') →
      X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
        ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => X.regionOf x Q = P,
          ∑ E' ∈ (X.edges P).powerset, X.moved x Q E' (X.F x Q E') Set.univ V else 0

/-- **The Gaussian tail** (l.step.contract/tail, L1811-L1822). The part of a term with a large
noise is exponentially small in `p²`, through all derivatives, with a power of the load. Any
torus. Uses l.exp.prediction for the chords, `Bg` Gaussian tails for `O(M^C (1+h)^C)` sites, and
that each derivative of a cutoff costs `C_L/u`, against `u'` for each differentiated spin. -/
def MovedTail.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ m K r _ _ X => ∀ (x : G) (Q : Finset G)
      (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ), X.T.IsTermAt r X.u x Q E f N →
        (∀ V : Config G' n,
          (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
          Integrable (X.movedIntegrand x Q E f V) (X.noise n (X.regionOf x Q) ∅)) ∧
        X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x) (X.T'.bondsIn (X.regionOf x Q))
          (X.moved x Q E f (X.calm (X.regionOf x Q) K)ᶜ)
          (K * (X.big + X.T.load X.M Q) ^ m * Real.exp (-X.p ^ 2 / K ^ 2) * N)

/-- **A term of any load** (l.step.contract/long, L1871-L1883). No symmetry is used: an
observation costs at most a power of the load, with a constant and a power which do not depend on
`L`. Any torus. The leading first derivative costs `C (1 + dist/ℓ)⁸` by the row bounds of the
prediction; every other term has another factor `u'` or `g|Z|`. -/
def MovedLong.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ (C₁ : ℝ) (m₁ : ℕ), 0 < C₁ ∧
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ X => ∀ (x : G) (Q : Finset G)
      (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ), X.T.IsTermAt r X.u x Q E f N →
        (∀ V : Config G' n,
          (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
          Integrable (X.movedIntegrand x Q E f V) (X.noise n (X.regionOf x Q) ∅)) ∧
        X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x) (X.T'.bondsIn (X.regionOf x Q))
          (X.moved x Q E f Set.univ) (C₁ * (1 + X.T.load X.M Q : ℝ) ^ m₁ * N)

/-- The short bulk terms admissible for the orbit estimate (L1826, L1859–L1864). The two axial
tests and spin invariance are available on each input key. Positivity of `u` is from `LargeStep`. -/
def ForShortOrbit (n : ℕ) (Cl : StepClass)
    (Qout : ∀ {𝕜 : Type} [RCLike 𝕜], StepData → ℕ → Lattice → Finset Lattice →
      Finset (EdgeOf Lattice) → (Config Lattice n → 𝕜) → ℝ → Prop) : Prop :=
  Uniformly n Cl fun _ _ X₀ =>
    0 < X₀.u → ∀ (𝕜 : Type) [RCLike 𝕜] (r : ℕ), (r = 7 ∨ r = 8) →
      ∀ (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
        (f : Config Lattice n → 𝕜) (N : ℝ), Periods.plane.IsTermAt r X₀.u x Q E f N →
      (Periods.plane.load X₀.M Q : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
      (∀ (e v : Amb n) (h : IsFrame e v), f (fun _ => tilt h 0) = 0 ∧
        ∀ μ, iteratedDeriv 2 (fun t : ℝ => f fun y => tilt h (t * (y μ - x μ : ℤ))) 0 = 0) →
      Qout X₀ r x Q E f N

open Classical in
/-- Local Gaussian domination for the integrand jets, before applying
Bg.ParametricIntegralJet (L1818–L1823). The dominating function is integrable on
the full Gaussian space and hence on either restricted space. -/
def MovedIntegrandDomination.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ X =>
      ∀ (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N : ℝ), X.T.IsTermAt r X.u x Q E f N →
      ∀ V, (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      let μ := X.noise n (X.regionOf x Q) ∅
      ∀ (m : ℕ) (A : Fin m → G' → Skew n),
        let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
        ∃ ε : ℝ, 0 < ε ∧ ∃ N', Integrable N' μ ∧
          (∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
            AEStronglyMeasurable (fun Z => iteratedFDeriv ℝ j (fun t => W t Z) z) μ) ∧
          (∀ᵐ Z ∂μ, ContDiffOn ℝ r (fun t => W t Z) (Metric.ball 0 ε) ∧
            ∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
              ‖iteratedFDeriv ℝ j (fun t => W t Z) z‖ ≤ N' Z)

/-- Support and smoothness of the gathered orbit (L1804, L1820–L1823). These Gaussian integrals
depend on finitely many output spins. The cutoff confines each tested fine graph to the domain
of its bounded derivatives. `Bg.ParametricIntegralJet` supplies local smoothness and
integrability. -/
def MovedOrbitSupport.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f _ =>
      let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      let Y := X₀.g.index x
      let P := Periods.plane.ball X₀.M' Y
      ((∀ γ ∈ X₀.sym, X.regionOf x (Q.image (turnAt γ x)) ⊆ P) ∧
        ∀ V, (∀ e ∈ Periods.plane.bondsIn P, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          ∀ (m : ℕ) (A : Fin m → Lattice → Skew n),
            ContDiffAt ℝ r (fun z : Fin m → ℝ => X.movedOrbit x Q E f (rotateSpins A z V)) 0) ∧
        ∀ γ ∈ X₀.sym, ∀ V,
          (∀ e ∈ Periods.plane.bondsIn P, ‖Periods.plane.diff V e‖ < 4 * X₀.u') →
          let Qγ := Q.image (turnAt γ x)
          let Eγ := E.image (turnEdgeAt γ x)
          let μ := X.noise n (X.regionOf x Qγ) ∅
          let F := X.movedIntegrand x Qγ Eγ (fun q => f fun y => q (turnAt γ x y)) V
          Integrable F μ ∧ ∀ K : ℝ,
            IntegrableOn F (X.calm (X.regionOf x Qγ) K) μ ∧
            IntegrableOn F (X.calm (X.regionOf x Qγ) K)ᶜ μ

/-- One mixed derivative in the test of `Periods.JetLe`. -/
def Periods.JetOrderLe {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (j : ℕ) (u : ℝ) (o : G) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (N : ℝ) : Prop :=
  ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ A : Fin j → G → Skew n,
    (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
    ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z q)) 0 (fun i => Pi.single i 1)‖ ≤ N

/-- Low and high derivative estimates of a short orbit (L1824–L1869). When `low` is true, use
`MovedTail` and Gaussian evenness to remove fluctuations, then `PredictionArray` and
`square_average` in the Taylor expansion. At orders four to eight, bound the differentiated
predictions directly as in L1866–L1868. Integrability comes from `MovedOrbitSupport`. -/
def MovedOrbitJets.At (low : Bool) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
    ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
      let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      let Y := X₀.g.index x
      ∀ j ≤ r, (if low then j ≤ 3 else 4 ≤ j) →
        Periods.plane.JetOrderLe j X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
          (X.movedOrbit x Q E f) (C / (X₀.g.side : ℝ) ^ 4 * N)

/-- `MovedOrbitJets` for every value of the parameter: the target of the proof. -/
def MovedOrbitJets.Stmt : Prop := ∀ (low : Bool), MovedOrbitJets.At low

/-- The orbit of a short term (l.step.contract/short, L1824–L1869). The mixed affine Hessian
can vanish only after the rotated terms are added under one mask. `MovedOrbitSupport` and both
`MovedOrbitJets` estimates give the domain and the integrated bound. -/
def MovedOrbit.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
    ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
      let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      let Y := X₀.g.index x
      let P := Periods.plane.ball X₀.M' Y
      (∀ γ ∈ X₀.sym, X.regionOf x (Q.image (turnAt γ x)) ⊆ P) ∧
        Periods.plane.SmoothLe r X₀.u' Y (Periods.plane.bondsIn P)
          (X.movedOrbit x Q E f) (C / (X₀.g.side : ℝ) ^ 4 * N)

open Classical in
/-- Folding preserves regularity and the anchored jet budget (l.step.contract/fold, L1885–L1893;
used at L2114). Torus rotations lift to periodic rotations whose allowed weight only increases
(`Periods.graphDist`). A key is evaluated only with all its graph chords below `4u`. Finitely many
output spin coordinates and a summable majorant give convergence of the differentiated series. -/
def FoldTermBound.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [Nonempty (Sph n)] (G : Type) [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u s δ : ℝ) (F : TermFamily 𝕜 n Lattice),
    0 < u → 0 ≤ s → F.IsRegular Periods.plane r M u s δ →
    (T.foldTerms F).IsRegular T r M u s δ ∧
      ∀ (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n),
        (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
        Summable fun p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
            p.1.image T.proj = P ∧ p.2.image T.projEdge = E} =>
          ‖F (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x))‖

/-- **Contraction of the smooth errors** (l.step.contract, L1806-L1815, proof L1817-L1895), on the
plane and on all tori. The hypotheses on the discrepancies are in `IsOver`: on small supports the
input is that of the bulk, which is normalised and has the square symmetries; the other supports
have load at least `ℓ w / (16 M)` (`SmallSupport`).

Proof: `SmoothSingles` and the triangle inequality. Terms of load at most `ℓ^{1/4}` are bulk terms
and are added over orbits in the ball (`MovedOrbit`); there are `ℓ²` anchors in a block, which
gives `ℓ⁻²`. For the others `MovedLong` and `h' ≤ C (1 + h/ℓ)` (`LoadProjection`) leave `e^{s h' -
32 h} (1+h)^{m₁}`, which is at most `C_s ℓ⁻⁴ e^{-h}`. -/
def Contract.At (disk : Bool := false) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs : ℝ, 0 < Cs ∧
    ForBulk (disk := disk) n Cl fun _ _ r δ _ _ _ _ X =>
      X.transfer.NormLe X.T' r X.M' X.u' s (Cs / (X.g.side : ℝ) ^ 2 * δ)

/-- `Contract` for every value of the parameter: the target of the proof. -/
def Contract.Stmt : Prop := ∀ (disk : Bool), Contract.At disk

end SigmaModel





