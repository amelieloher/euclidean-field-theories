module

public import SigmaModel.Defs.Obs.Energy
public import SigmaModel.Defs.Step.FormalStep
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure

/-!
# The formal terms of a step: expectation, bounds, orders, matching (paper, L1899-L1968)

Statements about the series `term j Y`, `second Y`, `fourth Y` of `Defs/Step/Terms.lean`, for the
plane and every torus at once (`T = T' = Periods.plane` is the plane).
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- **The formal expectation is the Gaussian expectation** (x.s67.algebra, L1904-L1932): for every
polynomial in the scalar products of `e, v_Y, Z_x` with `Z ~ N(0, C ⊗ I_n)`. Proof: both sides solve
the heat equation in the time `s` of `C ↦ sC`; the chain rule gives `Δ_C/2` in the letters
(`gramHeat`). Alternatively from `Bg.Wick`. Integrability is part of the statement. -/
def FormalExpectation.Stmt : Prop :=
  ∀ (n : ℕ) (X X' : Type) [Fintype X] [DecidableEq X] (C : Matrix X X ℝ), C.PosSemidef →
    ∀ (e : Amb n) (v : X' → Amb n), ‖e‖ = 1 → (∀ Y, inner ℝ e (v Y) = 0) →
      ∀ p : MvPolynomial (Sym2 (Leg X X')) ℝ,
        let φ := fun Z : X × Fin n → ℝ => legValue e v fun x => WithLp.toLp 2 fun i => Z (x, i)
        let μ := Bg.gaussianCoords 0 (Matrix.kronecker C (1 : Matrix (Fin n) (Fin n) ℝ))
        Integrable (fun Z => MvPolynomial.eval (letterEval (φ Z)) p) μ ∧
          ∫ Z, MvPolynomial.eval (letterEval (φ Z)) p ∂μ =
            MvPolynomial.eval (letterEval (legValue e v 0)) (polyMean n C p)

/-! ### Absolute sums -/

section Bounds

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The exponential weight of a leg, measured from the block `Y`. -/
noncomputable def anchorWeight (g : StepGrid) (T : Periods G) (T' : Periods G') (a : ℝ) (Y : G') :
    Leg G G' → ℝ
  | .pole => 1
  | .out Z => Real.exp (a * T'.dist Y Z)
  | .noise x => Real.exp (a * T.dist (T.blockBase g T' Y) x)

/-- The kernels of a formal step have exponential sums at most `t` at the rate `c`, in coarse units
for `𝖤', 𝖭` and in fine units for the others. -/
structure StepOps.SmallOn (O : StepOps G G') (g : StepGrid) (T : Periods G) (T' : Periods G')
    (c t : ℝ) : Prop where
  /-- `C` -/
  cov : KernelLe T.dist c O.cov t t
  /-- `P` -/
  pred : KernelLe (fun x Y => T.dist x (T.blockBase g T' Y)) c O.pred t t
  /-- `Q` -/
  avg : KernelLe (fun Y x => T.dist (T.blockBase g T' Y) x) c O.avg t t
  /-- `𝖤` -/
  root : KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c O.root t t
  /-- `𝖤'` -/
  root' : KernelLe (fun e f : EdgeOf G' => T'.dist e.1 f.1) c O.root' t t
  /-- `𝖬` -/
  isoM : KernelLe (fun (ρ : RowOf G ⊕ G') (r : RowOf G') =>
    T.dist (Sum.elim rowSite (T.blockBase g T') ρ) (T.blockBase g T' (rowSite r))) c O.isoM t t
  /-- `𝖭` -/
  isoN : KernelLe (fun (h : RowOf G' ⊕ G') (r : RowOf G') =>
    T'.dist (Sum.elim rowSite id h) (rowSite r)) c O.isoN t t

/-- The difference of two sets of kernels. -/
def StepOps.sub {X X' : Type} (O O' : StepOps X X') : StepOps X X' where
  cov x y := O.cov x y - O'.cov x y
  pred x y := O.pred x y - O'.pred x y
  avg x y := O.avg x y - O'.avg x y
  root x y := O.root x y - O'.root x y
  root' x y := O.root' x y - O'.root' x y
  isoM x y := O.isoM x y - O'.isoM x y
  isoN x y := O.isoN x y - O'.isoN x y

end Bounds

/-- **The terms of the paper** (e.step.terms, L1899-L1903): for the exact kernels of a regular step,
folded onto any torus, the physical vector, the affine field and the cross term are those of the
paper, and `Z_f, N_h` vanish. The identities are those of l.obs.isometry (`TorusStep`): `𝖬𝖣' = (𝖣P,
I - QP)`, `𝖬*(𝖣q, -Qq) = 0`, `𝖬*(0, w) = 𝖣'w`, `𝖬*𝖬 + 𝖭*𝖭 = I`, `𝖭𝖣' = 0`. The sums are exchanged by
absolute convergence, coefficient by coefficient (`FormalPrimitiveSums`). At exact precision,
`E_T = -D_N` by L1135 and L1911, giving the minus sign of L1920 in the additive log term. -/
def FormalExact.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (g : StepGrid) (O : StepOps Lattice Lattice)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
    ∀ (n : ℕ) (a : PolyCoef) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
      (T' : Periods G'), Periods.IsCoarse g T T' →
        let I := formalInput n 𝒞.c₀ sym g O a T T'
        let PV := kerVec I.ops.pred outSpin
        I.AvgOne ∧ (∀ q : G → FormalVec G G', (q = I.ref ∨ q = I.fineSpin) → ∀ d r Y,
          I.physicalAt q d (Sum.inl r) = kerVec I.rows (fun x => q x - PV x) r ∧
            I.physicalAt q d (Sum.inr Y) = kerVec I.ops.avg PV Y - d Y) ∧
        (∀ r, I.crossTerm r = formalDot (kerVec I.rows' outSpin r)
          (kerVec I.rows' (fun Y => I.blockMean Y - I.blockDir Y) r)) ∧
        (∀ r, I.defectTerm r = 0) ∧ ∀ h, I.normalTerm h = 0

/-- **Absolute convergence and continuity** (u.s67.trees, L1942-L1943, L1962-L1963; used again at
L2050-L2060 and L6823). The series converge absolutely in weights anchored at their origin,
including the sum over the second origin of a pair. They are Lipschitz in the kernels and
families under exponential sum bounds. The kernels need
not be exact, so the statement covers truncated kernels and window covariances. The coefficient of
`g^j` in `exponentAt` is `term (j - 2)` for `j ≥ 2`; the first two vanish for exact kernels
(`FormalOrders`), and for truncated kernels they are as small as the change of the kernels.

Proof: the weights are multiplicative, so the norm of a product is at most the product of the norms,
and each application of a kernel costs its exponential sum at a slightly smaller rate. An
expectation costs the supremum of `C` for every pairing. A pair needs one pairing between the
factors, which decays in the distance of the origins. The constants depend on `n`, the side and the
bounds only, not on the torus or the level. -/
def FormalBounds.Stmt : Prop :=
  ∀ (n ℓ : ℕ) (c₀ c B : ℝ) (σ : ℕ × ℕ → ℝ), 0 < c → (∀ p, 0 < σ p) → ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧
    ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), g.IsLawful → g.side = ℓ → sym.Nonempty →
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G'),
        Periods.IsCoarse g T T' → ∀ (O : StepOps G G') (a : PolyCoef), O.SmallOn g T T' c B →
          InBox σ (fun _ => B) a →
          let I : FormalInput G G' := ⟨n, g, T, T', O, c₀, sym, a⟩
          let ω := anchorWeight g T T' c'
          I.HasPairSums ∧
          (∀ Y, (∀ j ≤ 7, (PowerSeries.coeff j (I.exponentAt Y)).NormLe (ω Y) K) ∧
            (∀ m ≤ 5, (I.lowCoef m Y).NormLe (ω Y) K) ∧
            (I.second Y).NormLe (ω Y) K ∧ (I.fourth Y).NormLe (ω Y) K ∧
            (∀ m ≤ 6, (PowerSeries.coeff m (I.energyAt Y)).NormLe (ω Y) K) ∧
            ∀ i ≤ 5, ∀ j ≤ 5, ∃ N : G' → ℝ,
              (∀ Z, (gramCov n O.cov (I.term i Y) (I.term j Z)).NormLe (ω Y) (N Z)) ∧
              Summable (fun Z => Real.exp (c' * T'.dist Y Z) * N Z) ∧
              ∀ S : Finset G', ∑ Z ∈ S, Real.exp (c' * T'.dist Y Z) * N Z ≤ K) ∧
          ∀ (O' : StepOps G G') (a' : PolyCoef) (t : ℝ), 0 ≤ t → O'.SmallOn g T T' c B →
            InBox σ (fun _ => B) a' → (O.sub O').SmallOn g T T' c t →
            InBox σ (fun _ => t) (a - a') →
            let I' : FormalInput G G' := ⟨n, g, T, T', O', c₀, sym, a'⟩
            ∀ Y, (∀ j ≤ 7, (PowerSeries.coeff j (I.exponentAt Y - I'.exponentAt Y)).NormLe (ω Y)
                (K * t)) ∧
              (∀ m ≤ 5, (I.lowCoef m Y - I'.lowCoef m Y).NormLe (ω Y) (K * t)) ∧
              (I.second Y - I'.second Y).NormLe (ω Y) (K * t) ∧
              (I.fourth Y - I'.fourth Y).NormLe (ω Y) (K * t) ∧
              ∀ m ≤ 6, (PowerSeries.coeff m (I.energyAt Y - I'.energyAt Y)).NormLe (ω Y) (K * t)

/-! ### Orders -/

/-- The number of legs of a monomial which are not the pole. -/
def legDegree {X X' : Type} (m : Sym2 (Leg X X') →₀ ℕ) : ℕ :=
  let one : Leg X X' → ℕ := fun a => match a with
    | .pole => 0
    | _ => 1
  m.sum fun s k => k * s.lift ⟨fun a b => one a + one b, fun _ _ => add_comm _ _⟩

/-- **Every leg costs a factor `g`** (u.s67.orders, L1949-L1952), for arbitrary kernels: at order
`j` the exponent has at most `j` legs `v, Z`, and the coefficient of `g^m` in the negative
logarithm at most `m + 4`. So a series with `Gram.NormLe` has the value `O(K R^{j})` at fields of
size `R ≥ 1`.

Proof: the series whose coefficient at `g^j` has at most `j` legs form a ring which is closed under
`formalSum` (a coefficient of a `tsum` of zeros is zero), and all vectors of a step are combinations
of `e, g v_Y, g Z_x` over it. `gramHeat` does not increase the number of legs. The powers of `g` in
front of the polynomials are nonnegative. -/
def FormalDegree.Stmt : Prop :=
  ∀ (X X' : Type) [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X') (Y : X')
    (m : Sym2 (Leg X X') →₀ ℕ),
    (∀ j, MvPowerSeries.coeff m (PowerSeries.coeff j (I.exponentAt Y)) ≠ 0 → legDegree m ≤ j) ∧
      ∀ k, MvPowerSeries.coeff m (I.lowCoef k Y) ≠ 0 → legDegree m ≤ k + 4

/-- All monomials of `F` are products of at most `h` letters `v_Y · v_Z`. -/
def Gram.IsOuterLe {X X' : Type} (F : Gram X X') (h : ℕ) : Prop :=
  ∀ m, MvPowerSeries.coeff m F ≠ 0 →
    (∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)) ∧ (m.sum fun _ k => k) ≤ h

/-- **The orders** (u.s67.orders, L1942, L1949-L1960). For exact kernels the terms start at `g²`,
that is, `g² W` at `g⁴`; the odd orders three and five have mean zero and order three is
uncorrelated with order two; `𝒟_2` and `𝒟_4` are polynomials in the `v_Y · v_Z` with at most two and
three letters.

Proof: `[g]μ = Pv - v_c` by `C (𝖣^∞)*𝖣^∞ = I` and `P1 = 1`, so `[g] r^a = 0` and
`[g](𝓡 - 𝖣ξ - F^a) = 0`, and `[g²](𝓡 - 𝖣ξ - F^a)` is a multiple of the pole; `[g⁰, g¹](m - m̂) = 0`.
For the parity count the letters `e · Z_x`: their number has the parity of the order, and an odd
number has mean zero since `e · v_Y = 0`. For the degrees count the legs `v, Z`: at order `j` of
`g²W` there are at most `j`, and a covariance uses two. Uses `TorusStep` on tori. -/
def FormalOrders.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (g : StepGrid) (O : StepOps Lattice Lattice)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
    ∀ (n : ℕ) (a : PolyCoef) (σ : ℕ × ℕ → ℝ) (N : ℝ), (∀ p, 0 < σ p) → InBox σ (fun _ => N) a →
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G'),
        Periods.IsCoarse g T T' →
          let I := formalInput n 𝒞.c₀ sym g O a T T'
          ∀ Y, (∀ j < 4, PowerSeries.coeff j (I.exponentAt Y) = 0) ∧
            I.avgNoise (I.term 3 Y) = 0 ∧ I.avgNoise (I.term 5 Y) = 0 ∧
            (∀ Z, gramCov n I.ops.cov (I.term 2 Y) (I.term 3 Z) = 0 ∧
              gramCov n I.ops.cov (I.term 3 Y) (I.term 2 Z) = 0) ∧
            (∀ m ∈ ({0, 1, 3, 5} : Finset ℕ), I.lowCoef m Y = 0) ∧
            I.lowCoef 2 Y = I.second Y ∧ I.lowCoef 4 Y = I.fourth Y ∧
            (I.second Y).IsOuterLe 2 ∧ (I.fourth Y).IsOuterLe 3

/-! ### Symmetry -/

/-- The action of a map of the output sites on the legs without noise. -/
def Leg.mapOut {X X' : Type} (f : X' → X') : Leg X X' → Leg X X'
  | .out Y => .out (f Y)
  | a => a

/-- `F'` is `F` with the output sites moved by `f`: it has the coefficient of `m` at the moved
monomial. Read for injective `f` and for series without noise. -/
def Gram.IsMoved {X X' : Type} (f : X' → X') (F F' : Gram X X') : Prop :=
  ∀ m, MvPowerSeries.coeff (m.mapDomain (Sym2.map (Leg.mapOut f))) F' = MvPowerSeries.coeff m F

/-- **Translations and square symmetries** of the coefficients (L1093, L1972). The origins and the
kernels are covariant, and the two ends of a bond are treated alike. So the series at `Y + Z` is
the moved one, and on the plane the series at the origin zero is invariant under `sym`. -/
def FormalSymmetry.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (g : StepGrid) (O : StepOps Lattice Lattice)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
    ∀ (n : ℕ) (a : PolyCoef) (σ : ℕ × ℕ → ℝ) (N : ℝ), (∀ p, 0 < σ p) → InBox σ (fun _ => N) a →
      (∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G'),
        Periods.IsCoarse g T T' → ∀ Y Z,
          let I := formalInput n 𝒞.c₀ sym g O a T T'
          Gram.IsMoved (· + Z) (I.second Y) (I.second (Y + Z)) ∧
            Gram.IsMoved (· + Z) (I.fourth Y) (I.fourth (Y + Z)) ∧
            ∀ j, Gram.IsMoved (· + Z) (PowerSeries.coeff j (I.energyAt Y))
              (PowerSeries.coeff j (I.energyAt (Y + Z)))) ∧
      let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
      ∀ γ ∈ sym, Gram.IsMoved (symMap γ) (I.second 0) (I.second 0) ∧
        Gram.IsMoved (symMap γ) (I.fourth 0) (I.fourth 0) ∧
        ∀ j, Gram.IsMoved (symMap γ) (I.energyCoef j) (I.energyCoef j)

/-! ### Matching -/

/-- **(e.step.match)** (p.step.poly/match, L1937-L1942, proof L1964-L1968), as an identity of
coefficients at the origin zero of the plane, by powers of `g = b^{-1/2}`; `b_- = b + α + ζ/b`. The
affine coefficient of `E'_2` is one and those of the new quadratic families are zero, so their
compensations sum to zero.

Proof: `FormalOrders` gives the degrees, `FormalSymmetry` the average over `sym`, `FormalBounds` the
convergence; the rest is linear algebra. The affine coefficient of `E'_2` is one by
`𝖡_{i+1}(0) = I`, that is `c₀ + 𝖤'(0)² = 1` (`EdgeCoef.IsRoot.form` and `IsForm.expand`). -/
def FormalMatch.Stmt : Prop :=
  ∀ (𝒞 : StepClass) (g : StepGrid) (O : StepOps Lattice Lattice)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
    ∀ (n : ℕ) (a : PolyCoef) (σ : ℕ × ℕ → ℝ) (N : ℝ), (∀ p, 0 < σ p) → InBox σ (fun _ => N) a →
      let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
      let R := formalStep I
      I.second 0 = MvPowerSeries.C R.d₂ + R.α • I.energyCoef 2 + polySeries sym (R.poly 1 1) +
          polySeries sym (R.poly 1 2) ∧
        I.fourth 0 = MvPowerSeries.C R.d₄ + R.ζ • I.energyCoef 2 + R.α • I.energyCoef 4 +
          polySeries sym (R.poly 2 1) + polySeries sym (R.poly 2 2) +
          R.α • polySeries sym (R.poly 1 2) + polySeries sym (R.poly 2 3) ∧
        affineCoef (I.energyCoef 2) = 1 ∧
        (∀ j ∈ ({1, 2} : Finset ℕ), HasSum (fun r : Fin 1 → Site 0 0 × Site 0 0 =>
          R.poly j 1 r * dispInner (r 0).1 (r 0).2) 0) ∧
        (∀ j ∈ ({0, 1, 3, 5} : Finset ℕ), I.energyCoef j = 0) ∧
        ∀ F ∈ ({I.second 0, I.fourth 0, I.energyCoef 2} : Set (Gram Lattice Lattice)),
          Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
            |coefFamily 1 F r * dispInner (r 0).1 (r 0).2|

end SigmaModel

