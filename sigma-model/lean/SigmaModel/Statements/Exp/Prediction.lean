module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main
public import SigmaModel.Statements.Obs.Window

/-!
# The centre of the Gaussian (paper, L1302-L1417)

x.s45.centre and l.exp.prediction. All estimates are local: at a block `o` they use the region
within `M` of `o`. `JetAt 8` is `|·|_8`, at fixed input spins. The state `s` has any marks; `IsGood`
holds on the extension and also for patterns with output marks which pass the tests. In place of the
logarithms of the paper the tangent coordinate is `ξ = Π_T q` (graph chart), so `F^a, μ, r^a` are
explicit. The first term of `F^a` is not projected (see `StepOn.affine`).

`PrecisionAt` and `EnergyLowerAt` are `PrecisionBounds` and `EnergyLower` of Section 4 for kernels
which are cut by the distances of `Defs/Exp/Place.lean`, with the same proofs.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- **The precision of a regular step** (u.s45.precision, L1237-L1248), with the cut of
`StepOps.cut`: the hypotheses of l.obs.window hold for `A₀` at the range `r = ⌊M/10⁵⌋`. Same proof
as `PrecisionBounds`: only the range of the truncated root enters. -/
def PrecisionAt.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
      (T' : Periods G'), Periods.IsCoarse X.g T T' →
        IsWindowPrecision ((X.cutO.fold T T').gram T.step X.S.c₀) T.dist K⁻¹ K K⁻¹ X.range

/-- **The energy near large differences** (l.obs.energy, L1253-L1259), for a region which contains
the `50M` neighbourhood of the marks, and with the distances of `Place`. Same proof as
`EnergyLower`. -/
def EnergyLowerAt.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ K _ _ _ X =>
      ∀ (s : StepState n G G') (A : G' → Option Lattice),
      X.IsPlaced s → X.IsMarked s A → K⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A

/-- **The affine field, the mean and the stationary residual are of order `u`**
(l.exp.prediction/affine, L1341, proof L1361-L1363), at the free sites of the block `o` and the
selected rows at `o`. Paths between the parents use unmarked output bonds only. Uses `PrecisionAt`,
`WindowBounds`, `ParentSpread`. -/
def CentreBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        (∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = o →
          JetAt 8 X.u' (fun V => X.mu { s with V := V } x) s.V (K * X.big ^ m * X.u)) ∧
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          JetAt 8 X.u' (fun V => X.affine { s with V := V } h) s.V (K * X.big ^ m * X.u) ∧
          JetAt 8 X.u' (fun V => X.resid { s with V := V } h) s.V (K * X.big ^ m * X.u)

/-- Jets of the Gaussian mean (x.s45.centre, L1328, l.exp.prediction/affine,
L1341–L1344, L1361). Uses `PrecisionAt`, `WindowBounds` and the affine row bound. -/
def CentreMean.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      0 ≤ X.u ∧ (wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        ∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = o →
          JetAt 8 X.u' (fun V => X.mu { s with V := V } x) s.V (K * X.big ^ m * X.u))

/-- Jets of the affine rows and the residual (x.s45.centre, L1324–L1328, L1341–L1344,
L1361). Uses `ParentSpread` for the affine rows and the Gaussian mean bound for the residual. -/
def CentreRows.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      0 ≤ X.u ∧ (wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          JetAt 8 X.u' (fun V => X.affine { s with V := V } h) s.V (K * X.big ^ m * X.u) ∧
          JetAt 8 X.u' (fun V => X.resid { s with V := V } h) s.V (K * X.big ^ m * X.u))

/-- **The affine square is correct to fourth order** (l.exp.prediction/affine, L1342-L1346, proof
L1365-L1383), at a selected row at `o`, on the quadratic branch with the normalised means: free
spins within `3 K_L u` of their parents, and fixed spins, if there are any near the row, within
`K_L u`. In the frame of a parent near the row, the tangent parts of `𝓡` and `Dξ + F^a` differ by
`O(u³)` and the normal parts are `O(u²)`. -/
def SquareError.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
          X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          JetAt 8 X.u' (fun V => X.rowRest { s with V := V } h) s.V (K * X.big ^ m * X.u ^ 4)

/-- Tangential orders of the sum and difference (l.exp.prediction/affine, L1342–L1345,
L1363–L1374). Uses the cubic Taylor remainder of the chart and `ParentSpread`. -/
def SquareErrorTangent.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      0 ≤ X.u ∧ (U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
          X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          let e : Amb n := s.V o
          let R := fun V => X.phys s.B s.q V h
          let D := fun V => X.affineAt {s with V := V} (X.coord V s.q) h

          JetAt 8 X.u' (fun V => tang e (R V - D V)) s.V (K * X.big ^ m * X.u ^ 3) ∧
          JetAt 8 X.u' (fun V => tang e (R V + D V)) s.V (K * X.big ^ m * X.u))

/-- Normal orders of the sum and difference (l.exp.prediction/affine, L1342–L1345,
L1363–L1374). The scalar component uses the reference unit spin at the selected row. -/
def SquareErrorNormal.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      0 ≤ X.u ∧ (U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
          X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          let e : Amb n := s.V o
          let R := fun V => X.phys s.B s.q V h
          let D := fun V => X.affineAt {s with V := V} (X.coord V s.q) h

          JetAt 8 X.u' (fun V => inner ℝ e (R V - D V)) s.V (K * X.big ^ m * X.u ^ 2) ∧
          JetAt 8 X.u' (fun V => inner ℝ e (R V + D V)) s.V (K * X.big ^ m * X.u ^ 2))

/-- Contract the tangent and normal components (l.exp.prediction/affine, L1370–L1376).
Apply the mixed product rule after decomposing the two arguments at a single unit spin. -/
def SquareErrorContraction.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : Type) (e : Sph n) (V : Config G n)
      (F D : Config G n → Amb n) (u' u B : ℝ), 0 ≤ u → 0 ≤ B →
      JetAt r u' (fun V => tang (e : Amb n) (F V - D V)) V (B * u ^ 3) →
      JetAt r u' (fun V => tang (e : Amb n) (F V + D V)) V (B * u) →
      JetAt r u' (fun V => inner ℝ (e : Amb n) (F V - D V)) V (B * u ^ 2) →
      JetAt r u' (fun V => inner ℝ (e : Amb n) (F V + D V)) V (B * u ^ 2) →
        JetAt r u' (fun V => (‖F V‖ ^ 2 - ‖D V‖ ^ 2) / 2) V (C * B ^ 2 * u ^ 4)

/-- **Away from the marks the prediction is `P_i V`** (l.exp.prediction/far, L1347-L1351, proof
L1385-L1411): the linear parts cancel, by the isometry and `C_i (D^∞)* D^∞ = I`. The remainder has
two relative arguments or a tail. The bound through three fine differences (L1352) follows with a
factor `2³`. The sum over the blocks converges absolutely because the predictor decays
exponentially. Uses `Isometry`, `Prediction`, `WindowBounds`. -/
def FarBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
        let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
        (∀ x ∈ X.sites {o}, (Summable fun Y => |X.ker.pred x Y|) ∧
          PolynomialJetAt X.T' o 8 X.u' (fun V => (X.predicted { s with V := V } x : Amb n) -
            ∑' Y, X.ker.pred x Y • (V Y : Amb n)) s.V ρ) ∧
        ∀ h, X.IsRowAt h o → JetAt 8 X.u' (fun V => X.resid { s with V := V } h) s.V ρ

/-- Predictor comparison (l.exp.prediction/far, L1345–L1350, L1378–L1395).
Uses `Prediction`, `WindowBounds` and the constant-preserving identity. -/
def FarPrediction.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
        let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
        ∀ x ∈ X.sites {o}, (Summable fun Y => |X.ker.pred x Y|) ∧
          PolynomialJetAt X.T' o 8 X.u' (fun V => (X.predicted { s with V := V } x : Amb n) -
            ∑' Y, X.ker.pred x Y • (V Y : Amb n)) s.V ρ

/-- Stationary residual comparison (l.exp.prediction/far, L1345–L1350, L1385–L1395).
Uses the row identity of `Isometry` and the linear prediction cancellation. -/
def FarResidual.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
        let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
        ∀ h, X.IsRowAt h o → JetAt 8 X.u' (fun V => X.resid { s with V := V } h) s.V ρ

/-- **The predicted chords are of order `u` with a constant that does not depend on `L`**
(l.exp.prediction/far, L1350, proof L1399-L1406). This is what allows the choice of `W` and `K_L`
after `L`. Uses the exponential moment of the predictor, `Prediction`. -/
def CentreChords.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
        (∀ x ∈ X.sites {o}, ‖X.mu s x‖ ≤ C * X.u ∧ ∀ μ, X.g.side *
          ‖(X.predicted s (X.T.tip (x, μ)) : Amb n) - X.predicted s x‖ ≤ C * X.u) ∧
        ‖(s.V o : Amb n) - X.g.mean fun k => (X.predicted s (X.T.siteOf X.g X.T' o k) : Amb n)‖ ≤
          C * X.u

/-- **Samples with `|Z| ≤ 2ε_L p` stay in the interior of all cutoffs** (l.exp.prediction/far,
L1352-L1354, proof L1407-L1408), also on the segment from zero to `Z`; `ε_L` is `K⁻¹`. So a profile
difference or a chart difference is zero there, with all derivatives. Uses `CentreChords`. -/
def Margins.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ K _ _ _ X => ∀ (B : Finset G') (m : Finset (Mark G G'))
      (V : Config G' n) (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ) (o : G') (t : ℝ),
      let U := wide X.g X.T' X.M 1 {o}
      U ⊆ B → X.IsGood ⟨B, m, V, fun x => X.parent V x⟩ U →
      ¬ X.Near m 4 (X.g.blockPlace (X.T'.lift o)) → 0 ≤ t → t ≤ 1 →
      (∀ x : X.free B m, X.T.blockOf X.g X.T' x ∈ U →
        ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ≤ K⁻¹ * X.p) →
        let q := X.sample B m V η (t • Z)
        (∀ e : EdgeOf G, endWeight X.g X.T X.T' e o ≠ 0 → ‖X.T.diff q e‖ < X.u / 8) ∧
          ‖(V o : Amb n) - X.chosen (fun _ => none) q o‖ < X.W * X.u / 2 ∧
          ∀ x ∈ X.sites {o}, X.turnSq V q x < (X.Kc * X.u / 2) ^ 2

/-- **The other terms of the energy are of fourth order** (l.exp.prediction/terms, L1352–L1355,
proof L1407–L1416): `U_f, Z_f, N_h` beyond `5M` from the marks, on the quadratic branch, where
`C_f = 0`. Uses `Isometry` (`𝖬*𝖬 + 𝖭*𝖭 = I` on gradients, `𝖭 𝖣 = 0`). -/
def TermsSmall.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K _ _ _ X => ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      let ρ := K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K))
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o ≠ 0 →
          JetAt 8 X.u' (fun V => X.bondFar { s with V := V } f) s.V ρ) ∧
        ∀ Y : X.T'.plaquettesIn s.B, cornerWeight X.T' Y.1 o ≠ 0 →
          JetAt 8 X.u' (fun V => X.plaquetteFar { s with V := V } Y) s.V ρ

/-- Separate bond contributions (l.exp.prediction/terms, L1352–L1355, L1407–L1416).
The depth-five exclusion is at the bond midpoint. The branch and local cutoff are those of
`TermsSmall`; `Isometry` supplies the cancellations before bounding the tails. -/
def BondTermsSmall.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {_ _} _ _ m K _ _ _ X => ∀ s o,
      let U := wide X.g X.T' X.M 1 {o}
      let ρ := K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K))
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        ∀ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o ≠ 0 →
          ¬ X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) →
          (X.quad s.B s.q s.V).C f = 0 ∧
          JetAt 8 X.u' (fun V => (X.quad s.B s.q V).U f) s.V ρ ∧
          JetAt 8 X.u' (fun V => (X.quad s.B s.q V).Z f) s.V ρ ∧
          ∀ i, JetAt 8 X.u'
            (fun V => (X.quad s.B s.q V).N (Sum.inl (i, f))) s.V ρ

end SigmaModel


