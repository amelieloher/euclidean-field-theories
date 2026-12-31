module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Statements.Screen.Grid
public import SigmaModel.Statements.Screen.Local

/-!
# Printed forms of l.scr.local and l.scr.grid

The clauses of the paper which the statements of `Statements/Screen/Local.lean` and
`Statements/Screen/Grid.lean` give only in a narrower or in a scattered form.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace SigmaModel

open FormCalc Bg

/-- l.scr.local, second assertion (L5777-L5783): speeds `s ≥ h` on disjoint cells `E_i ⊆ X \ P`
(squares in the paper; any nonempty cells here), real coefficients `c_i`, the weight `e^{-K}`
with `K` a smooth function of the spins of `P`, and the costs `𝒦_{Q,h}[A,A]` in the original
law. The amplitude `f` is `Σ c_i 1_{E_i} √β / s`, so that `rotArr f A` is `Σ c_i 1_{E_i} U^w`.
The law `ν` is not normalised; the normalisation is a constant which may be absorbed in `K`. The
statement also asserts that the costs are integrable. The first assertion is
`ScreenLocalTail.Stmt` and `ScreenLocalSquare.Stmt`. -/
def ScreenLocalCost.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β h : ℝ), 0 < β → 0 < h →
    ∀ (X P : Finset (Site t w)) (η : Config (Site t w) n) (K : (X → Amb n) → ℝ), ContDiff ℝ ∞ K →
    (∀ u v : X → Amb n, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → K u = K v) →
    ∀ (I : Type) [Fintype I] (E : I → Finset (Site t w)), (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
    (∀ i, E i ⊆ X ∧ Disjoint (E i) P ∧ (E i).Nonempty) →
    ∀ (s : Site t w → ℝ), (∀ i, ∀ x ∈ E i, h ≤ s x) →
    ∀ (c : I → ℝ) (f : Site t w → ℝ), (∀ i, ∀ x ∈ E i, f x = c i * (√β / s x)) →
      (∀ x, (∀ i, x ∉ E i) → f x = 0) →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
      let ν := (condLaw β X η).withDensity fun q => ENNReal.ofReal (Real.exp (-K (ambient q)))
      let cost := fun (i : I) (q : Config X n) =>
        rotCost (condLaw β (E i) (glue X q η)) (β / h ^ 2) A
      (∀ i, Integrable (cost i) ν) ∧
        h ^ 2 * minCost (fun x : X => s x / √β) (cls ν (boxArr X (rotArr f fun _ => A) η)) ≤
          β * ∑ i, c i ^ 2 * ((E i).card * ∫ q, cost i q ∂ν)

/-- The grid lines of spacing `S` in the square with lower left corner `b`, described by the
coordinates inside the square: the sites of `X` at which one of the two offsets from `b` is
congruent to `r`, resp. `s`, modulo `S`. The pair `(r, s)` is the grid translate. No condition links
`S` to the periods. If `S` divides the periods, `screenGrid o S X` is such a set
(`ScreenPrintedLines.grid_is_lines`). -/
def screenLines {t w : ℕ} (b : Site t w) (S r s : ℕ) (X : Finset (Site t w)) : Finset (Site t w) :=
  X.filter fun x => (x.1 - b.1).val % S = r % S ∨ (x.2 - b.2).val % S = s % S

/-- The projected score estimate of the proof of l.scr.grid (L6096-L6113) on every torus whose
periods exceed `10S` by two (or are zero), for every translate of the grid. The case with
periods divisible by `S` and `screenGrid` is also `ScreenGridProjectedScore.Stmt`. The condition
`M < ⊤` is no extra assumption: it always holds (`ScreenTraceMaximum.Stmt`). -/
def ScreenGridTorusScore.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ),
    let r₀ := L ^ J
    let S := screenSpacing L k r₀
    IsScreenBox t w (10 * S) →
    ∀ (a : Site t w) (r s : ℕ),
    let X := screenBox S a
    let G := screenLines (a - ((↑(5 * S) : ZMod t), (↑(5 * S) : ZMod w))) S r s X
    ∀ (f : Site t w → ℝ), (∀ x ∈ screenInnerBoundary X, f x = 0) →
      (∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ (S : ℝ)⁻¹) →
    ∀ A ∈ planes n, ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let V := fun η =>
        (∫ q, screenBoxScore β X (planeGen A.1 A.2) f (glue (X \ G) q η)
          ∂condLaw β (X \ G) η) ^ 2
      Integrable V μ ∧ (∫ η, V η ∂μ) ≤ C * M.toReal / (1 + Real.log ((S : ℝ) / r₀))

/-- l.scr.grid, L6083-L6093 and L6114-L6120, on every torus whose periods exceed `10S` by two (or
are zero; L5729), for every translate of the grid, with no divisibility of the periods by `S`. The
constant does not depend on the translate or the torus. The motion hypotheses are those of
`ScreenGridRotation.Stmt`. The condition `M < ⊤` always holds (`ScreenTraceMaximum.Stmt`). -/
def ScreenGridTorusRotation.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K Kmot ε : ℝ), 0 < K → 0 ≤ Kmot → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ),
    let r₀ := L ^ J
    let S := screenSpacing L k r₀
    IsScreenBox t w (10 * S) →
    ∀ (a : Site t w) (r s : ℕ),
    let X := screenBox S a
    let G := screenLines (a - ((↑(5 * S) : ZMod t), (↑(5 * S) : ZMod w))) S r s X
    ∀ (R : ℝ → Site t w → Amb n ≃ₗᵢ[ℝ] Amb n)
      (V : ℝ → Site t w → Amb n →L[ℝ] Amb n),
      (∀ x ∈ G, R 0 x = LinearIsometryEquiv.refl ℝ _) →
      (∀ x ∈ G, ContinuousOn (fun τ =>
        (R τ x).toContinuousLinearEquiv.toContinuousLinearMap) (Set.Icc 0 1)) →
      (∃ breaks : Finset ℝ, ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ∉ breaks →
        ∀ x ∈ G, HasDerivAt
          (fun r => (R r x).toContinuousLinearEquiv.toContinuousLinearMap)
          ((V τ x).comp ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, SpinSkew (V τ x)) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ screenInnerBoundary X, V τ x = 0) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 →
        ‖V τ x - V τ y‖ ≤ Kmot / S) →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
        μ.bind (condUpdate β X) = μ →
        let M := screenTraceBound L r₀ J β B X μ
        M < ⊤ →
        let A := {q : Config (Site t w) n |
          ε < |Real.log (screenGridDensity β X G q (fun x => rotSpin (R 1 x) (q x))) -
            Real.log (screenGridDensity β X G q (G.restrict q))|}
        MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (C * M.toReal / (1 + Real.log ((S : ℝ) / r₀)))

/-- l.scr.local, first assertion (L5773-L5776), for every square integrable complex one-form `U`
with labels and dependence in `D ⊂ X \ P`, smooth or not: the energy of `U` at distance at least
`t ≥ 0` from `D`, all sites of `P` identified, is at most `C e^{-ct/h} m_w(U)`. Labels in `D`: the
components with another label vanish `ν`-almost everywhere. Dependence in `D`: `U` is almost
everywhere a measurable function of the spins in `D`. Distances are integers, so the sites are
those at distance at least `⌈t⌉`. A real form is the complex form with imaginary part zero, and
both sides add over the real and imaginary parts (`Bg.FormComplexify.Stmt`), so the real case
follows with the same `c, C`. For real smooth forms this is `ScreenLocalTail.Stmt`; the second
assertion is `ScreenLocalCost.Stmt`. -/
def ScreenLocalSquare.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β h : ℝ) (X P D : Finset (Site t w)), 0 < β → 1 ≤ h → P ⊆ X → D ⊆ X →
    Disjoint P D → ∀ (η : Config (Site t w) n) (K : (X → Amb n) → ℝ) (s : X → ℝ),
    IsScoreData β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
      {x | (x : Site t w) ∈ P} (fun _ => 0) s →
    (∀ x, s x ≤ h) →
    let ν := scoreLaw β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
    let w' := fun x => s x / √β
    ∀ U : FormSp ℂ ν 1,
      (∀ᵐ q ∂ν, ∀ (x : X) (i : Fin n), (x : Site t w) ∉ D →
        (U.val : Config X n → Arr ℂ X n 1) q (fun _ => (x, i)) = 0) →
      (∃ f : Config {x : X // (x : Site t w) ∈ D} n → Arr ℂ X n 1, Measurable f ∧
        (U.val : Config X n → Arr ℂ X n 1) =ᵐ[ν] fun q => f fun x => q x.1) →
      ∀ τ : ℝ, 0 ≤ τ →
        (∑ x : X, if (⌈τ⌉₊ : ℕ∞) ≤ screenDistSet P D x then labelCost w' U x else 0) ≤
          C * Real.exp (-c * τ / h) * minCost w' U

end SigmaModel
