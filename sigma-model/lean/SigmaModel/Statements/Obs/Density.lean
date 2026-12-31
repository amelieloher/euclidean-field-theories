module

public import SigmaModel.Defs.Obs.Class

/-!
# The class of regular densities (paper, L1032-L1103)

Facts on the masked energy and on the polynomials, the edge kernels in the form of
`StepGeometry.IsValid`, and level zero. Level zero is stated twice: for the class of
`Defs/Obs/Class.lean` on every torus, and for `IsRegularPrefix`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- **The masks** (x.s45.energy, L1034-L1039). Where the mask is one, the second part of the energy
is at most `C u`; the test at `e` can fail only at bonds within `R_* log (2/u)`. `C` is the bound of
the rows of `𝖤_i` at the rate `2/R_*`. -/
def MaskBounds.Stmt : Prop :=
  ∀ (n i : ℕ) (S : StepGeometry) (C u : ℝ) (q : Config (Site 0 0) n) (e : Bond 0),
      0 < S.rStar → 0 < u →
    (∀ (μ : Fin 2) (Y : Finset (Site 0 0)),
      ∑ y ∈ Y, ∑ ν, |S.edge i y μ ν| * Real.exp (2 / S.rStar * siteDist y 0) ≤ C) →
      ((∀ f, ‖bondDiff q f‖ ≤ u * Real.exp (bondDist e f / S.rStar)) →
        ‖S.apply i (bondDiff q) e‖ ≤ C * Real.exp S.rStar⁻¹ * u) ∧
      ∀ f, S.rStar * Real.log (2 / u) ≤ bondDist e f → ‖bondDiff q f‖ ≤ u * Real.exp
          (bondDist e f / S.rStar)

/-- **The polynomial terms** (x.s45.poly, L1063-L1072): a term uses only the sites of its mask, has
the invariances of the bulk, and vanishes at alignment together with its affine coefficient. The
affine coefficient of `S_o` is one, which fixes the subtraction in degree two. For both groups of
symmetries `2 av (𝓡r)₁(𝓡s)₁ = r · s`. The last line identifies the terms of `Defs/Density.lean`. -/
def PolyTerms.Stmt : Prop :=
  ∀ (n h : ℕ) (sym : Finset (Bool × Bool × Bool)) (r : Fin h → Site 0 0 × Site 0 0)
      (o : Site 0 0), 1 ≤ h →
    sym = Finset.univ ∨ sym = turnCodes →
      DependsOn (polyTermOn (n := n) sym r o) (bondSites (polyGraphOn sym r o) : Set (Site 0 0)) ∧
      (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, polyTermOn sym r o (rotConfig g q) = polyTermOn sym r o q) ∧
      (∀ a q, polyTermOn (n := n) sym r (o + a) q = polyTermOn sym r o fun x => q (x + a)) ∧
      (∀ g ∈ sym, ∀ q, polyTermOn (n := n) sym r (sqMap g o) q = polyTermOn sym r o fun x => q
          (sqMap g x)) ∧
      (∀ (e v : Amb n) (f : IsFrame e v),
        let q := fun (t : ℝ) (x : Site 0 0) => tilt f (t * (coordInt x.1 - coordInt o.1 : ℤ))
        polyTermOn sym r o (q 0) = 0 ∧ iteratedDeriv 2 (fun t => polyTermOn sym r o (q t)) 0 = 0 ∧
          iteratedDeriv 2 (fun t => unitSquare (q t) o) 0 = 1) ∧
      ∀ q : Config (Site 0 0) n, polyTermOn Finset.univ r o q = polyTerm r o q ∧
          polyGraphOn Finset.univ r o = polyGraph r o

/-- **On a square torus the class uses the objects of `Defs/Density.lean`**: the load, the energy
and the polynomials agree. `SquareDensityClass` compares the classes. -/
def SquareTorus.Stmt : Prop :=
  ∀ (n w : ℕ) [NeZero w], 3 ≤ w →
    (∀ (M : ℕ) (P : Finset (Site w w)), (Periods.square w w).load M P = load M P) ∧
    ∀ q : Config (Site w w) n,
      (∀ (S : StepGeometry) (i : ℕ) (u : ℝ), (Periods.square w w).energy S i u q =
          maskedEnergy S i u q) ∧
      ∀ (a : PolyCoef) (b u : ℝ), (Periods.square w w).polySum Finset.univ a b u q = polySum a b u q

/-- **On a square torus the class is the class of Theorem B** (d.obs.density, L1042-L1094). Both
notions of small support use Euclidean balls, and both have joint smoothness as a field. The
conditions of `DensityGuard` are those which Theorem B supplies: `StepGeometry.IsValid` and
`CoefBound`. `isRegularPrefix_of_density` in `Statements/Obs/Assembly.lean` applies it to
`IsRegularPrefix`. Uses `SquareTorus`. -/
def SquareDensityClass.Stmt : Prop :=
  ∀ (n w i L : ℕ) [NeZero w] [NeZero L] (φ : ℝ → ℝ) (S : StepGeometry) (a : PolyCoef)
    (σ : ℕ → ℕ → ℝ) (C C' : ℝ) (D : BulkPart ℝ n) (M : ℕ) (b u s δ κ : ℝ)
    (f : Config (Site w w) n → ℝ), S.IsValid φ L C → CoefBound a σ C' → 0 < b → 0 < u →
      (D.IsRegular Finset.univ 8 M u s δ κ ↔ D.toBulkData.IsRegular M u s δ κ) ∧
      ((Periods.square w w).IsRegularDensity S i Finset.univ b a D 8 M u s δ κ w f ↔
        ∃ (F : SmoothFamily n w) (K : CoverFamily n w),
          F.IsRegular M u s δ ∧ K.IsRegular M u s κ ∧ AgreesWithBulk D.toBulkData F K ∧
            ∀ q, f q = densityForm S i b u a D.toBulkData F K q)

/-- **The free kernels of the statement of Theorem B** (x.s45.free on tori, L782, L1011): on the
torus of side `w ≥ 1` the iterate `freeKernel` is the fold of the form `κ i` of the plane. -/
def FreeKernelFold.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] (κ : ℕ → Lattice → ℝ)
      (C : ℕ → Lattice → Lattice → ℝ),
    (ordinaryGrid φ L).IsRegular A → (∀ i, IsForm F (κ i)) → κ 0 = laplaceForm →
        IsFreeTower (fun _ => ordinaryGrid φ L) κ C →
      ∀ (i w : ℕ) [NeZero w] (x y : Site w w), freeKernel φ L w i x y =
        foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer (κ i)) x y

/-- **The edge kernels in the form of the main theorem** (l.obs.isometry, L932-L946, and L1032).
Roots of a tower which starts at `Δ`, given by `Isometry`, satisfy all conditions of
`StepGeometry.IsValid`: the square root on every torus, positivity, the square symmetries on
oriented bonds, and `𝖤_0 = √(1-c₀) I`. The constants `d_*, R_*` are chosen after `c₀` and before
`L`. -/
def GeometryValid.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (c₀ c B d R : ℝ), 0 < d → d < c₀ / 16 → 0 < c →
      2 * √2 ≤ c * R →
    ∀ (L : ℕ) [NeZero L] (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
      (ordinaryGrid φ L).IsRegular A → (∀ i, IsForm F (κ i)) → κ 0 = laplaceForm →
          IsFreeTower (fun _ => ordinaryGrid φ L) κ C →
        (∀ i, (ε i).IsRoot (κ i) c₀ c B ∧ (ε i).swap = ε i) → ε 0 = edgeScalar √(1 - c₀) →
          (StepGeometry.ofRoots c₀ d R ε).IsValid φ L B

/-- **Level zero lies in the class** (u.s45.initial, L1096-L1103), on every torus with periods of
length at least `20 M`: zero polynomials, volume scalar and smooth errors, and signed weights on the
long bonds which are common to all tori. `β` is any number above `H(k)`; `k = N` is the case of the
grid (`GridStrength`). Uses `Bg.SupportTour`, `Bg.TourCount`. -/
def InitialDensity.Stmt : Prop :=
  ∀ (n : ℕ) (S : StepGeometry), 3 ≤ n → 0 < S.dStar → S.dStar < S.c₀ / 16 → S.c₀ ≤ 1 → 0 < S.rStar →
    (∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0) →
      ∀ (L : ℕ) (P D : ℝ), 2 ≤ L → 1 ≤ P → ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ (H β : ℝ) (k : ℕ), H₀ ≤ H →
          stepH n L H k ≤ β →
        ∃ K : WeightFamily ℝ n Lattice, let Y : BulkPart ℝ n := ⟨0, 0, K⟩
          let M := stepM n L H k
          let u := stepU n L H P k
          let δ := stepDelta n L H D k
          let ω := stepW n L H P k
          Y.IsRegular Finset.univ 8 M u 64 δ ω ∧
          ∀ (sym : Finset (Bool × Bool × Bool)) (G : Type) [AddCommGroup G] [Fintype G]
              (T : Periods G) (w : ℝ),
            sym.Nonempty → 20 * M ≤ w → T.Long w → T.IsRegularDensity S 0 sym β 0 Y 8 M u 64 δ ω w
              fun q : Config G n => Real.exp (-∑ e : EdgeOf G, β / 2 * ‖T.diff q e‖ ^ 2)

/-- **Level zero as a prefix of length zero** (u.s45.initial, L1096-L1103), for `IsRegularPrefix` of
the statement of Theorem B, with one bulk family for all sides and with long bonds allowed.

-/
def InitialPrefix.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L] (φ : ℝ → ℝ) (S : StepGeometry) (P D : ℝ), 3 ≤ n → 2 ≤ L →
    (0 < S.dStar ∧ S.dStar < S.c₀ / 16 ∧ 0 < S.rStar) → S.c₀ ≤ 1 →
      (∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0) → 1 ≤ P →
        ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ Y₀ : BulkData n,
          ∀ (a : ℕ → PolyCoef) (b : ℕ → ℝ) (Y : ℕ → BulkData n), a 0 = 0 → b 0 = β → Y 0 = Y₀ →
            ∀ R : ℕ, 13 * (stepM n L H (gridTop n L H β) : ℝ) ≤ R →
              IsRegularPrefix φ L S a H P D β (gridTop n L H β) b Y 0 R

end SigmaModel
