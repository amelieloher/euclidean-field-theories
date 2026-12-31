module

public import SigmaModel.Statements.Step.Formal

/-!
# The five polynomials (paper, L1766-L1796, L1936-L1987)

`PredictionArray` is l.step.spatial, `FormalContraction` the diagonal of the five recursions,
`FormalBoxSame` the invariant box and the difference estimate, `FormalAverage` the equality of the
two averages; `FormalBox` follows from the last two. `polyBounds` (proved here) is
p.step.poly/bounds along a tower, `formalPoly_isInvariant` its square symmetry.

Constants: `σ₀` and the least side depend on the class of kernels only. Then the largest side `Λ` of
a grid is fixed (`L`, or `5L` for an inclined first step), then the rates `σ` and the box `𝒜`. No
strength, scale or period enters.
-/

@[expose] public section

namespace SigmaModel

/-! ### Differences of predictions -/

/-- `𝒫_o(r, z) = P(o + r, [o] + z) - P(o, [o] + z)` (L1771). -/
def predArray (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r z : Lattice) : ℝ :=
  P (o + r) (g.index o + z) - P o (g.index o + z)

/-- The linear part `A_1(r)` of the Newton polynomial at `o` (L1787). -/
noncomputable def predLinear (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r z : Lattice) : ℝ :=
  ∑ μ, (r μ : ℝ) * (latticeDiff [μ] (fun x => P x (g.index o + z)) o -
    latticeDiff [μ, μ] (fun x => P x (g.index o + z)) o / 2)

/-- The quadratic part `A_2(r)` of the Newton polynomial at `o` (L1787). -/
noncomputable def predQuadratic (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r z : Lattice) : ℝ :=
  ∑ μ, (r μ : ℝ) ^ 2 / 2 * latticeDiff [μ, μ] (fun x => P x (g.index o + z)) o +
    r 0 * r 1 * latticeDiff [0, 1] (fun x => P x (g.index o + z)) o

/-- **Predictions along a displacement** (l.step.spatial, L1776-L1784, proof L1786-L1796; used at
L1836, L1972, L4184, L6836). In the weights `(1+|z|)⁸` and `w_σ(z)`, `0 < σ ≤ σ₀`, the difference of
predictions is a linear part, a quadratic part and a remainder of size `C w(r)/ℓ³`. The kernel is
any `P` with the row bounds of `Prediction` through three differences; the constants depend on these
bounds only, not on `σ`. -/
def PredictionArray.Stmt : Prop :=
  ∀ c B : ℝ, 0 < c → 0 < B → ∃ σ₀ K : ℝ, 0 < σ₀ ∧ 0 < K ∧ ∀ g : StepGrid, g.IsLawful →
    ∀ P : Lattice → Lattice → ℝ,
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      ∀ w : Lattice → ℝ, (w = (fun r => (1 + euclNorm r) ^ 8) ∨
          ∃ σ, 0 < σ ∧ σ ≤ σ₀ ∧ w = fun r => polyWeight σ (toPlane r)) →
        ∀ (o r : Lattice) (S : Finset Lattice),
          ∑ z ∈ S, w z * |predLinear g P o r z| ≤ K * (euclNorm r / g.side) ∧
          ∑ z ∈ S, w z * |predQuadratic g P o r z| ≤ K * (euclNorm r / g.side) ^ 2 ∧
          ∑ z ∈ S, w z * |predArray g P o r z - predLinear g P o r z - predQuadratic g P o r z| ≤
            K * w r / (g.side : ℝ) ^ 3

/-- **The average over the square** (u.s67.square-average, L1973-L1976), for the quarter turns and
for the full square group: the symmetric part of the average of `(γr)(γz)*` is `(r·z)/2 I`. -/
theorem square_average {sym : Finset (Bool × Bool × Bool)}
    (h : sym = turnCodes ∨ sym = Finset.univ) (r z : Lattice) (μ ν : Fin 2) :
    ∑ γ ∈ sym, (((symMap γ r μ * symMap γ z ν + symMap γ r ν * symMap γ z μ : ℤ)) : ℝ) =
      sym.card * if μ = ν then ((r 0 * z 0 + r 1 * z 1 : ℤ) : ℝ) else 0 := by
  have hc : ∀ (γ : Bool × Bool × Bool) (x : Lattice), symMap γ x =
      ![(if γ.2.1 then -1 else 1) * (if γ.1 then x 1 else x 0),
        (if γ.2.2 then -1 else 1) * if γ.1 then x 0 else x 1] := by
    rintro ⟨a, b, c⟩ x
    funext i
    fin_cases i <;> cases a <;> cases b <;> cases c <;>
      simp [symMap, toLattice, toPlane, sqMap, coordInt] <;>
      exact Int.cast_id
  simp only [hc]
  rcases h with rfl | rfl
  · fin_cases μ <;> fin_cases ν <;> simp [turnCodes] <;> ring
  · fin_cases μ <;> fin_cases ν <;> simp [Fintype.sum_prod_type] <;> ring

/-! ### The recursions -/

/-- **The diagonal of the recursions** (p.step.poly/bounds, L1970-L1984; u.s67.square-average). Two
inputs which agree on the families before `p` in the order `polyRank` give outputs whose families
`p` differ by at most half the difference of the inputs, in the same weight; later families do not
enter. `α` depends on the first family only, `ζ` on the first four.

Proof: a family enters its own recursion only with linearised arguments in a single expectation, by
the substitution `v_{o+r} - v_o ↦ ∑_z 𝒫_o(r,z) v_z`. An extra factor adds at least two powers
of `g`.
`PredictionArray` gives `C/ℓ` for each argument, so `C ℓ² ℓ⁻⁴` and `C ℓ² ℓ⁻⁶` for degrees four and
six. In degree two the linear parts cancel by `square_average` and `γ ↦ -γ`, which leaves
`C ℓ² (ℓ⁻² ℓ⁻² + ℓ⁻¹ ℓ⁻³)`; affine fields are predicted exactly (`Prediction`), so the affine
coefficient stays zero. Absolute values are taken after the average. -/
def FormalContraction.Stmt : Prop :=
  ∀ 𝒞 : StepClass, ∃ (σ₀ : ℝ) (ℓ₀ : ℕ), 0 < σ₀ ∧
    ∀ (g : StepGrid) (O : StepOps Lattice Lattice) (sym : Finset (Bool × Bool × Bool))
      (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      O.IsAdapted 𝒞 g sym κ C ε ε' → ℓ₀ ≤ g.side →
      ∀ (n : ℕ) (σ : ℕ × ℕ → ℝ) (N : ℝ) (a a' : PolyCoef), (∀ p, 0 < σ p ∧ σ p ≤ σ₀) →
        InBox σ (fun _ => N) a → InBox σ (fun _ => N) a' →
        let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
        let R' := formalStep (formalInput n 𝒞.c₀ sym g O a' Periods.plane Periods.plane)
        (∀ p ∈ polyOrders, (∀ q ∈ polyOrders, polyRank q < polyRank p → a q.1 q.2 = a' q.1 q.2) →
          ∀ t : ℝ, FamilyLe (σ p) t (a p.1 p.2 - a' p.1 p.2) →
            FamilyLe (σ p) (t / 2) (R.poly p.1 p.2 - R'.poly p.1 p.2)) ∧
        (a 1 2 = a' 1 2 → R.α = R'.α) ∧
        ((∀ q ∈ polyOrders, q ≠ (2, 1) → a q.1 q.2 = a' q.1 q.2) → R.ζ = R'.ζ)

/-- The coefficients of the five polynomials are invariant under the square symmetries `sym`, acting
on all displacements at once. -/
def PolyCoef.IsInvariant (a : PolyCoef) (sym : Finset (Bool × Bool × Bool)) : Prop :=
  ∀ p ∈ polyOrders, ∀ γ ∈ sym, ∀ r : Fin p.2 → Site 0 0 × Site 0 0,
    a p.1 p.2 (fun j => (sqMap γ (r j).1, sqMap γ (r j).2)) = a p.1 p.2 r

/-- An invariant family for the full group can be compared with a quarter-turn family.
Equal groups need no extra invariance. -/
def FormalComparisonAllowed (sym sym' : Finset (Bool × Bool × Bool)) (a : PolyCoef) : Prop :=
  sym = sym' ∨ (sym = Finset.univ ∧ sym' = turnCodes ∧ a.IsInvariant Finset.univ)

/-- Triangular comparison in every bounded box at the given rates (L1986, L6823–L6857). -/
def FormalStepComparison (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' : ℝ) (σ : ℕ × ℕ → ℝ)
    (symOK : Finset (Bool × Bool × Bool) → Finset (Bool × Bool × Bool) → PolyCoef → Prop) : Prop :=
  ∀ U : ℝ, 0 < U → ∃ K : ℝ, 0 < K ∧
    ∀ (g : StepGrid) (sym sym₁ : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
      ∀ (O O₁ : StepOps Lattice Lattice) (κ κ₁ : Lattice → ℝ) (C C₁ : Lattice → Lattice → ℝ)
        (ε ε' ε₁ ε₁' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        O₁.IsAdapted 𝒞 g sym₁ κ₁ C₁ ε₁ ε₁' →
        ∀ (a a₁ : PolyCoef) (t : ℝ) (N : ℕ × ℕ → ℝ), symOK sym sym₁ a →
          InBox σ (fun _ => U) a → InBox σ (fun _ => U) a₁ → 0 ≤ t →
          (O.sub O₁).SmallOn g Periods.plane Periods.plane c' t → InBox σ N (a - a₁) →
          let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
          let R₁ := formalStep (formalInput n 𝒞.c₀ sym₁ g O₁ a₁ Periods.plane Periods.plane)
          (∀ p ∈ polyOrders, FamilyLe (σ p) (N p / 2 + K *
            (t + ∑ q ∈ polyOrders.filter fun q => polyRank q < polyRank p, N q))
            (R.poly p.1 p.2 - R₁.poly p.1 p.2)) ∧
          |R.α - R₁.α| + |R.ζ - R₁.ζ| ≤ K * (t + ∑ q ∈ polyOrders, N q)

/-- Earlier slots have strictly larger exponential displacement rates (L1986). -/
def FormalRatesDecrease (σ : ℕ × ℕ → ℝ) : Prop :=
  ∀ p ∈ polyOrders, ∀ q ∈ polyOrders, polyRank p < polyRank q → σ q < σ p

/-- **The invariant box, one group of symmetries** (p.step.poly/bounds, L1943-L1944, L1970-L1986;
E1) and the difference estimate for two sequences of kernels with one grid (L6800-L6857, used for
consecutive levels). The five families are bounded one after the other in the order `polyRank`; the
hypothesis "all norms at most `C`" alone does not reproduce itself.

Proof: compare the input `a` with the input whose families from `p` on are zero. By
`FormalContraction` the output `p` changes by at most `𝒜 p/2`; by `FormalBounds` the other output
is bounded by a function of the earlier `𝒜 q`, at a smaller rate `σ p`. The bounds for `d₂, d₄`
come last. For the differences the same decomposition is applied to both sides, with the Lipschitz
part of `FormalBounds`. -/
def FormalBoxSame.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (n : ℕ), ∃ ℓ₀ : ℕ, ∀ (Λ : ℕ) (c' : ℝ), 0 < c' →
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < K ∧ FormalRatesDecrease σ ∧
      FormalStepComparison 𝒞 n ℓ₀ Λ c' σ (fun sym sym' _ => sym = sym') ∧
      ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
        ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
          (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' → ∀ a : PolyCoef, InBox σ 𝒜 a →
          let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
          InBox σ 𝒜 R.poly ∧ |R.d₂| + |R.d₄| + |R.α| + |R.ζ| ≤ K ∧
          ∀ (O₁ : StepOps Lattice Lattice) (κ₁ : Lattice → ℝ) (C₁ : Lattice → Lattice → ℝ)
            (ε₁ ε₁' : EdgeCoef), O₁.IsAdapted 𝒞 g sym κ₁ C₁ ε₁ ε₁' →
            ∀ (a₁ : PolyCoef) (t : ℝ) (N : ℕ × ℕ → ℝ), InBox σ 𝒜 a₁ → 0 ≤ t →
              (O.sub O₁).SmallOn g Periods.plane Periods.plane c' t → InBox σ N (a - a₁) →
              let R₁ := formalStep (formalInput n 𝒞.c₀ sym g O₁ a₁ Periods.plane Periods.plane)
              (∀ p ∈ polyOrders, FamilyLe (σ p) (N p / 2 + K * (t +
                  ∑ q ∈ polyOrders.filter fun q => polyRank q < polyRank p, N q))
                (R.poly p.1 p.2 - R₁.poly p.1 p.2)) ∧
              |R.α - R₁.α| + |R.ζ - R₁.ζ| ≤ K * (t + ∑ q ∈ polyOrders, N q)

/-- **The two averages agree** on coefficients which are invariant under all eight symmetries
(L6825-L6843, where both averages occur). In a formal step the symmetries enter only through
`FormalInput.polyAt`, and `∑_r a(r) av_γ m(γr) = ∑_r a(r) m(r)` for either group by the substitution
`r ↦ γ⁻¹r` in an absolutely convergent sum; the squares `S_o` do not contain the symmetries. The
convergence, coefficient by coefficient, is that of `FormalBounds`. -/
def FormalAverage.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (g : StepGrid) (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
    (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g turnCodes κ C ε ε' →
    ∀ (n : ℕ) (σ 𝒜 : ℕ × ℕ → ℝ) (a : PolyCoef), (∀ p, 0 < σ p) → InBox σ 𝒜 a →
      a.IsInvariant Finset.univ →
        formalStep (formalInput n 𝒞.c₀ Finset.univ g O a Periods.plane Periods.plane) =
          formalStep (formalInput n 𝒞.c₀ turnCodes g O a Periods.plane Periods.plane)

/-- The invariant box and its comparison at fixed rates and constants (L1943, L6851–L6857). -/
def FormalBoxAt (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' : ℝ)
    (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
    ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
      (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' → ∀ a : PolyCoef, InBox σ 𝒜 a →
      let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
      InBox σ 𝒜 R.poly ∧ |R.d₂| + |R.d₄| + |R.α| + |R.ζ| ≤ K ∧
      ∀ (O₁ : StepOps Lattice Lattice) (κ₁ : Lattice → ℝ) (C₁ : Lattice → Lattice → ℝ)
        (ε₁ ε₁' : EdgeCoef) (sym₁ : Finset (Bool × Bool × Bool)),
        O₁.IsAdapted 𝒞 g sym₁ κ₁ C₁ ε₁ ε₁' →
        ∀ (a₁ : PolyCoef) (t : ℝ) (N : ℕ × ℕ → ℝ),
          (sym = sym₁ ∨ (3 ≤ n ∧ sym = Finset.univ ∧ sym₁ = turnCodes ∧
            a.IsInvariant Finset.univ)) →
          InBox σ 𝒜 a₁ → 0 ≤ t →
          (O.sub O₁).SmallOn g Periods.plane Periods.plane c' t → InBox σ N (a - a₁) →
          let R₁ := formalStep (formalInput n 𝒞.c₀ sym₁ g O₁ a₁ Periods.plane Periods.plane)
          (∀ p ∈ polyOrders, FamilyLe (σ p) (N p / 2 + K * (t +
              ∑ q ∈ polyOrders.filter fun q => polyRank q < polyRank p, N q))
            (R.poly p.1 p.2 - R₁.poly p.1 p.2)) ∧
          |R.α - R₁.α| + |R.ζ - R₁.ζ| ≤ K * (t + ∑ q ∈ polyOrders, N q)

/-- **The invariant box** (p.step.poly/bounds; L6800-L6857): `FormalBoxSame`, and in the same box
the comparison of a step with all eight symmetries, whose coefficients are invariant under them,
with a step which has the quarter turns only. Section 16 uses this for the ordinary and the
inclined tower at a given rate `c'`; `formalPoly_isInvariant` supplies the invariance. Proved
below (`formalBox`) from `FormalBoxSame` and `FormalAverage`; the mixed branch retains the
redundant `3 ≤ n` input for existing clients.
-/
def FormalBox.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (n : ℕ), ∃ ℓ₀ : ℕ, ∀ (Λ : ℕ) (c' : ℝ), 0 < c' →
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < K ∧
      FormalBoxAt 𝒞 n ℓ₀ Λ c' σ 𝒜 K

/-- The invariant box and the comparison in every bounded box use the same decreasing rates
(L1986, L6823–L6857). The larger comparison constant is chosen after the input bound. -/
def FormalBoxWithComparison.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (n : ℕ), ∃ ℓ₀ : ℕ, ∀ (Λ : ℕ) (c' : ℝ), 0 < c' →
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < K ∧
      FormalBoxAt 𝒞 n ℓ₀ Λ c' σ 𝒜 K ∧ FormalRatesDecrease σ ∧
      FormalStepComparison 𝒞 n ℓ₀ Λ c' σ FormalComparisonAllowed

/-- Assemble the box and arbitrary-bound comparison using the same witnesses (L6823–L6857). -/
theorem formalBoxWithComparison (h : FormalBoxSame.Stmt) (h' : FormalAverage.Stmt) :
    FormalBoxWithComparison.Stmt := by
  intro 𝒞 n
  obtain ⟨ℓ₀, h⟩ := h 𝒞 n
  refine ⟨ℓ₀, fun Λ c' hc' => ?_⟩
  obtain ⟨σ, 𝒜, K, hσ, hK, hdec, hdiff, h⟩ := h Λ c' hc'
  refine ⟨σ, 𝒜, K, hσ, hK, ?_, hdec, ?_⟩
  · intro g sym h1 h2 O κ C ε ε' hO a ha
    obtain ⟨b1, b2, b3⟩ := h g sym h1 h2 O κ C ε ε' hO a ha
    refine ⟨b1, b2, fun O₁ κ₁ C₁ ε₁ ε₁' sym₁ hO₁ a₁ t N hsym => ?_⟩
    rcases hsym with rfl | ⟨-, rfl, rfl, hinv⟩
    · exact b3 O₁ κ₁ C₁ ε₁ ε₁' hO₁ a₁ t N
    · have hO' : O.IsAdapted 𝒞 g turnCodes κ C ε ε' := ⟨hO.valid, hO.regular, .inl rfl⟩
      rw [h' 𝒞 g O κ C ε ε' hO' n σ 𝒜 a (fun p => (hσ p).1) ha hinv]
      exact (h g turnCodes h1 h2 O κ C ε ε' hO' a ha).2.2 O₁ κ₁ C₁ ε₁ ε₁' hO₁ a₁ t N
  · intro U hU
    obtain ⟨K', hK', hdiff⟩ := hdiff U hU
    refine ⟨K', hK', ?_⟩
    intro g sym sym₁ h1 h2 O O₁ κ κ₁ C C₁ ε ε' ε₁ ε₁' hO hO₁ a a₁ t N hs ha ha₁ ht hOO' hN
    rcases hs with rfl | ⟨rfl, rfl, hinv⟩
    · exact hdiff g sym sym h1 h2 O O₁ κ κ₁ C C₁ ε ε' ε₁ ε₁' hO hO₁
        a a₁ t N rfl ha ha₁ ht hOO' hN
    · have hO' : O.IsAdapted 𝒞 g turnCodes κ C ε ε' := ⟨hO.valid, hO.regular, .inl rfl⟩
      dsimp only
      rw [h' 𝒞 g O κ C ε ε' hO' n σ (fun _ => U) a (fun p => (hσ p).1) ha hinv]
      exact hdiff g turnCodes turnCodes h1 h2 O O₁ κ κ₁ C C₁ ε ε' ε₁ ε₁' hO' hO₁
        a a₁ t N rfl ha ha₁ ht hOO' hN

/-- The invariant-box estimate used in the ordinary run and in the existing Count assembly. -/
theorem formalBox (h : FormalBoxSame.Stmt) (h' : FormalAverage.Stmt) : FormalBox.Stmt := by
  intro 𝒞 n
  obtain ⟨ℓ₀, h⟩ := formalBoxWithComparison h h' 𝒞 n
  refine ⟨ℓ₀, fun Λ c' hc' => ?_⟩
  obtain ⟨σ, 𝒜, K, hσ, hK, hbox, -, -⟩ := h Λ c' hc'
  exact ⟨σ, 𝒜, K, hσ, hK, hbox⟩

/-- Iterate a fixed box from zero, retaining the witnesses used for comparisons (L1986). -/
theorem formalTowerBounds {𝒞 : StepClass} {n ℓ₀ Λ : ℕ} {c' : ℝ}
    {σ 𝒜 : ℕ × ℕ → ℝ} {K : ℝ} (hσ : ∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p)
    (h : FormalBoxAt 𝒞 n ℓ₀ Λ c' σ 𝒜 K)
    (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef)
    (hn : 𝒯.n = n) (hT : 𝒯.IsRegular 𝒞 κ C ε)
    (hs : ∀ i, ℓ₀ ≤ (𝒯.grid i).side ∧ (𝒯.grid i).side ≤ Λ) :
    ∀ i, InBox σ 𝒜 (𝒯.poly i) ∧
      |(𝒯.out i).d₂| + |(𝒯.out i).d₄| + |𝒯.α i| + |𝒯.ζ i| ≤ K := by
  have step : ∀ i, InBox σ 𝒜 (𝒯.poly i) → InBox σ 𝒜 (𝒯.out i).poly ∧
      |(𝒯.out i).d₂| + |(𝒯.out i).d₄| + |(𝒯.out i).α| + |(𝒯.out i).ζ| ≤ K := fun i hi => by
    have e := h (𝒯.grid i) 𝒯.sym (hs i).1 (hs i).2 (𝒯.ops i) _ _ _ _ (hT.adapted i) _ hi
    rw [← hn, ← hT.c₀_eq] at e
    exact ⟨e.1, e.2.1⟩
  have box : ∀ i, InBox σ 𝒜 (𝒯.poly i) := fun i => by
    induction i with
    | zero => intro p _ S; simpa [FormalTower.poly_zero] using (hσ p).2
    | succ i ih => exact (step i ih).1
  exact fun i => ⟨box i, (step i (box i)).2⟩

/-- **p.step.poly/bounds along a tower**: one box and one bound for all levels, for every tower with
sides between `ℓ₀` and `Λ`. The kernel comparison rate is the same as in `FormalBox`.
Induction from the zero families. -/
theorem polyBoundsAtRate (h : FormalBox.Stmt) (𝒞 : StepClass) (n : ℕ) :
    ∃ ℓ₀ : ℕ, ∀ (Λ : ℕ) (c' : ℝ), 0 < c' →
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < K ∧
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
        𝒯.n = n → 𝒯.IsRegular 𝒞 κ C ε → (∀ i, ℓ₀ ≤ (𝒯.grid i).side ∧ (𝒯.grid i).side ≤ Λ) →
          ∀ i, InBox σ 𝒜 (𝒯.poly i) ∧
            |(𝒯.out i).d₂| + |(𝒯.out i).d₄| + |𝒯.α i| + |𝒯.ζ i| ≤ K := by
  obtain ⟨ℓ₀, h⟩ := h 𝒞 n
  refine ⟨ℓ₀, fun Λ c' hc' => ?_⟩
  obtain ⟨σ, 𝒜, K, hσ, hK, h⟩ := h Λ c' hc'
  exact ⟨σ, 𝒜, K, hσ, hK, formalTowerBounds hσ h⟩

/-- The tower bound at rate one, for users which only need the invariant box. -/
theorem polyBounds (h : FormalBox.Stmt) (𝒞 : StepClass) (n : ℕ) : ∃ ℓ₀ : ℕ, ∀ Λ : ℕ,
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < K ∧
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
        𝒯.n = n → 𝒯.IsRegular 𝒞 κ C ε → (∀ i, ℓ₀ ≤ (𝒯.grid i).side ∧ (𝒯.grid i).side ≤ Λ) →
          ∀ i, InBox σ 𝒜 (𝒯.poly i) ∧
            |(𝒯.out i).d₂| + |(𝒯.out i).d₄| + |𝒯.α i| + |𝒯.ζ i| ≤ K := by
  obtain ⟨ℓ₀, h⟩ := polyBoundsAtRate h 𝒞 n
  exact ⟨ℓ₀, fun Λ => h Λ 1 one_pos⟩

/-- The box in the form of d.obs.density (E1). -/
theorem InBox.coefBound {σ 𝒜 : ℕ × ℕ → ℝ} {a : PolyCoef} (h : InBox σ 𝒜 a) (hσ : ∀ p, 0 < σ p) :
    CoefBound a (fun j m => σ (j, m)) (∑ p ∈ polyOrders, |𝒜 p|) := fun p hp =>
  ⟨hσ p, fun S => (h p hp S).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun q => |𝒜 q|) (fun _ _ => abs_nonneg _) hp))⟩

/-! ### The square symmetry of the families along a tower -/

theorem sqMap_leftInverse (γ : Bool × Bool × Bool) :
    ∃ γ', Function.LeftInverse (sqMap γ') (sqMap γ) ∧
      Function.RightInverse (sqMap γ') (sqMap γ) := by
  obtain ⟨a, b, c⟩ := γ
  refine ⟨if a then (a, c, b) else (a, b, c), fun r => ?_, fun r => ?_⟩ <;>
    cases a <;> cases b <;> cases c <;> simp [sqMap]

theorem symMap_toLattice (γ : Bool × Bool × Bool) (r : Site 0 0) :
    symMap γ (toLattice r) = toLattice (sqMap γ r) := by
  have : toPlane (toLattice r) = r := Prod.ext Int.cast_id Int.cast_id
  rw [symMap, this]

theorem toLattice_injective : Function.Injective toLattice := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

theorem symMap_injective (γ : Bool × Bool × Bool) : Function.Injective (symMap γ) := by
  obtain ⟨γ', h, -⟩ := sqMap_leftInverse γ
  refine toLattice_injective.comp (h.injective.comp fun x y hxy => ?_)
  funext i
  fin_cases i
  · exact (Int.cast_id.symm.trans (congrArg Prod.fst hxy)).trans Int.cast_id
  · exact (Int.cast_id.symm.trans (congrArg Prod.snd hxy)).trans Int.cast_id

/-- The action of a square symmetry on lists of pairs. -/
def mapPairs (γ : Bool × Bool × Bool) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Fin h → Site 0 0 × Site 0 0 := fun j => (sqMap γ (r j).1, sqMap γ (r j).2)

theorem pairMonomial_map (γ : Bool × Bool × Bool) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    pairMonomial (mapPairs γ r) =
      (pairMonomial r).mapDomain (Sym2.map (Leg.mapOut (symMap γ))) := by
  simp [pairMonomial, mapPairs, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Leg.mapOut,
    symMap_toLattice]

theorem Leg.mapOut_injective {X X' : Type} {f : X' → X'} (hf : Function.Injective f) :
    Function.Injective (Leg.mapOut (X := X) f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Leg.mapOut, hf.eq_iff]

/-- The families of an invariant series are invariant. -/
theorem coefFamily_map {γ : Bool × Bool × Bool} {F : Gram Lattice Lattice}
    (hF : Gram.IsMoved (symMap γ) F F) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    coefFamily h F (mapPairs γ r) = coefFamily h F r := by
  obtain ⟨γ', hl, hr⟩ := sqMap_leftInverse γ
  have inj := Finsupp.mapDomain_injective (M := ℕ)
    (Sym2.map.injective (Leg.mapOut_injective (X := Lattice) (symMap_injective γ)))
  have hset : {r' : Fin h → Site 0 0 × Site 0 0 | pairMonomial r' = pairMonomial (mapPairs γ r)} =
      mapPairs γ '' {r' | pairMonomial r' = pairMonomial r} := by
    ext r'
    constructor
    · intro hr'
      have e : mapPairs γ (mapPairs γ' r') = r' := by
        funext j; exact Prod.ext (hr _) (hr _)
      refine ⟨mapPairs γ' r', inj ?_, e⟩
      rw [← pairMonomial_map, ← pairMonomial_map, e]
      exact hr'
    · rintro ⟨s, hs, rfl⟩
      simp only [Set.mem_ofPred_eq, pairMonomial_map] at hs ⊢
      rw [hs]
  have hinj : Function.Injective (mapPairs γ (h := h)) := fun s t hst => by
    funext j
    exact Prod.ext (hl.injective (congrArg Prod.fst (congrFun hst j)))
      (hl.injective (congrArg Prod.snd (congrFun hst j)))
  rw [coefFamily, coefFamily, hset, Set.ncard_image_of_injective _ hinj, pairMonomial_map, hF]

theorem Gram.IsMoved.sub {X X' : Type} {f : X' → X'} {F F' H H' : Gram X X'}
    (h : Gram.IsMoved f F F') (h' : Gram.IsMoved f H H') : Gram.IsMoved f (F - H) (F' - H') :=
  fun m => by rw [map_sub, map_sub, h m, h' m]

theorem Gram.IsMoved.smul {X X' : Type} {f : X' → X'} {F F' : Gram X X'}
    (h : Gram.IsMoved f F F') (t : ℝ) : Gram.IsMoved f (t • F) (t • F') :=
  fun m => by rw [map_smul, map_smul, h m]

/-- **The families of a tower have its square symmetries** (L1093, L1972). For the ordinary grid,
where `𝒯.sym` is the full group, this is the premise of the mixed comparison in `FormalBox`. -/
theorem formalPoly_isInvariant (h : FormalSymmetry.Stmt) {𝒯 : FormalTower} {𝒞 : StepClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hT : 𝒯.IsRegular 𝒞 κ C ε) {σ 𝒜 : ℕ × ℕ → ℝ} (hσ : ∀ p, 0 < σ p)
    (hbox : ∀ i, InBox σ 𝒜 (𝒯.poly i)) (i : ℕ) : (𝒯.poly i).IsInvariant 𝒯.sym := by
  cases i with
  | zero => intro p _ γ _ r; rfl
  | succ i =>
    have box : InBox σ (fun _ => ∑ q ∈ polyOrders, |𝒜 q|) (𝒯.poly i) := fun p hp S =>
      (hbox i p hp S).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun q => |𝒜 q|) (fun _ _ => abs_nonneg _) hp))
    intro p hp γ hγ r
    obtain ⟨h2, h4, hE⟩ := (h 𝒞 _ _ _ _ _ _ _ (hT.adapted i) 𝒯.n _ σ _ hσ box).2 γ hγ
    rw [𝒯.poly_succ]
    unfold FormalTower.out FormalTower.input
    rw [hT.c₀_eq]
    have key : ∀ F : Gram Lattice Lattice, Gram.IsMoved (symMap γ) F F →
        coefFamily p.2 F (fun j => (sqMap γ (r j).1, sqMap γ (r j).2)) = coefFamily p.2 F r :=
      fun F hF => coefFamily_map hF r
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact key _ h2
    · exact key _ (h2.sub ((hE 2).smul _))
    · exact key _ h4
    · exact key _ ((h4.sub ((hE 4).smul _)).sub (h2.smul _))
    · exact key _ (h4.sub ((hE 2).smul _))

end SigmaModel



