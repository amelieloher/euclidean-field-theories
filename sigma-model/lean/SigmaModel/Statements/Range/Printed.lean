module

public import SigmaModel.Statements.Range.Weighted

/-!
# l.mass.local, p.range.weight and c.range.heat in the printed generality
P2:L801–806, L6567–6573, L6596–6602.

`RelaxBondMoments`, `RelaxHeatWeight` and `RelaxHeatCross` give these results in the form in which the
main theorems use them. The three statements below are the printed ones: real exponents and the plane
limit in the first, and the actual laws (tori, finite conditional laws, plane limit) in the other two.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- **Lemma l.mass.local** (Spin differences), P2:L801–806: "For `a > 0`, `2 ≤ p < ∞`, integer `m ≥ 1` and
`β ≥ β₀(n,a,p,m)`, uniformly in integer `R ≥ a r_β` and also in the periodic plane limit,
`‖√β (q_0 - q_{m e₂})‖_p ≤ C_{n,a,p} √(log (2+m))`."

The exponent `p` is real. The constant is chosen after `n, a, p` and before `m`, the threshold after `m`.
The first clause is the bound on the tori, the second the bound for the periodic plane limit, with the same
constant and threshold. Both are stated for every site and both axes. The periods are at least three
(P2:L205–206). The existence of the plane limit is part of Theorem A of Paper 1. `RelaxBondMoments` is the
first clause for integers `p`. -/
def SpinDifferenceMoments.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 1 ≤ m → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R → ∀ (x : Site R R) (i : Fin 2),
        eLpNorm (fun q : Config (Site R R) n =>
            √β • ((q x : Amb n) - (q (x + m • step R R i) : Amb n)))
          (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C * √(Real.log (2 + m)))) ∧
      ∀ μ : Measure (Config (Site 0 0) n), IsPlaneLimit β μ → ∀ (x : Site 0 0) (i : Fin 2),
        eLpNorm (fun q : Config (Site 0 0) n =>
            √β • ((q x : Amb n) - (q (x + m • step 0 0 i) : Amb n)))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * √(Real.log (2 + m)))

section

variable {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n t w : ℕ}

/-- The assertion of p.range.weight for one law `μ` and given constants, P2:L6568–6572. The spin with label `x`
sits at `site x`; on a torus and in the plane `site` is the identity, in a conditional law the inclusion of the
region. Distances are those of the torus or the plane.

* `P` is the functional calculus of `ℒ`. So `RelaxSpectralSupport P g F` says `1_{[0,g)}(ℒ) F = 0`. It exists by
  `ModelHeatCalculus`, since the gradient is closed (`ModelClosable`).
* `U t = D e^{-tℒ} F` for `t > 0`. This orbit exists by `RelaxHeatOrbit`.
* `r_x = dist(x, A)` is `rangeRadius`, and `ℓ_{g,v}` is `relaxHeatLength`.
* `E t` is the integrand `e^{c(g+v)t} ∑_x e^{c r_x/ℓ} ‖e^{-vt} D_x e^{-tℒ} F‖²`, with values in `[0,∞]`. Its
  measurability is part of the assertion. -/
def RangeWeightedDissipation.Holds (site : ι → Site t w) (μ : Measure (Config ι n)) (β c C : ℝ) : Prop :=
  ∀ P, Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
    ∀ g v : ℝ, 0 ≤ g → g ≤ β → 0 ≤ v → 0 < g + v →
    ∀ (A : Finset ι) (F : FunL2 μ) (U : ℝ → FormL2 μ),
      RangeSupported A F → RelaxSpectralSupport P g F → IsRelaxHeatOrbit F U →
      let E := relaxWeightedEnergy (fun x => rangeRadius (A.image site) (site x)) c (g + v)
        (relaxHeatLength β g v) v U
      AEMeasurable E (volume.restrict (Set.Ioi 0)) ∧
        (∫⁻ τ in Set.Ioi (0 : ℝ), E τ) ≤ ENNReal.ofReal (C * ‖F‖ ^ 2)

/-- The assertion of c.range.heat for one law `μ` and given constants, P2:L6597–6601. The conventions are those of
`RangeWeightedDissipation.Holds`. The hypothesis on `d` is `d ≤ dist(A₀, A₁)`, as in `TheoremRange`; if one of the
sets is empty, it holds for every `d`, and the left side vanishes. The integral converges; this is part of the
assertion. -/
def RangeSeparatedHeat.Holds (site : ι → Site t w) (μ : Measure (Config ι n)) (β c C : ℝ) : Prop :=
  ∀ P, Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
    ∀ g v : ℝ, 0 ≤ g → g ≤ β → 0 ≤ v → 0 < g + v →
    ∀ (A₀ A₁ : Finset ι) (F G : FunL2 μ) (U V : ℝ → FormL2 μ),
      RangeSupported A₀ F → RangeSupported A₁ G →
      RelaxSpectralSupport P g F → RelaxSpectralSupport P g G →
      IsRelaxHeatOrbit F U → IsRelaxHeatOrbit G V →
      ∀ d : ℕ, (∀ x ∈ A₀, ∀ y ∈ A₁, d ≤ siteDist (site x) (site y)) →
      ∀ s : ℝ, 0 ≤ s →
      let H := fun τ => Real.exp (-v * τ) * ‖⟪V (τ / 2), U (τ / 2)⟫_ℂ‖
      IntegrableOn H (Set.Ioi s) ∧
        (∫ τ in Set.Ioi s, H τ) ≤
          C * Real.exp (-(c * d / relaxHeatLength β g v) - c * (g + v) * s) * ‖F‖ * ‖G‖

end

/-- An assertion about one law, for all the laws of p.range.weight, P2:L6568: "On a torus, in a finite conditional
law or in the periodic plane limit". The torus may have two different periods, both at least three (P2:L205–206).
The conditional law is that of a finite set `Q` of a torus or of the plane, given any exterior spins `η`; one
period may also be infinite. Every `β > 0` is allowed. -/
def ForRangeLaws (n : ℕ) (β : ℝ)
    (S : {ι : Type} → [Countable ι] → [MeasurableSpace ι] → [MeasurableSingletonClass ι] → {t w : ℕ} →
      (ι → Site t w) → Measure (Config ι n) → Prop) : Prop :=
  (∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → S (id : Site t w → Site t w) (torusLaw β t w n)) ∧
  (∀ t w : ℕ, (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) → ∀ (Q : Finset (Site t w)) (η : Config (Site t w) n),
    S (Subtype.val : Q → Site t w) (condLaw β Q η)) ∧
  ∀ μ : Measure (Config (Site 0 0) n), IsPlaneLimit β μ → S (id : Site 0 0 → Site 0 0) μ

/-- **Proposition p.range.weight** (Weighted dissipation with a spectral bound), P2:L6567–6573: "On a torus, in a
finite conditional law or in the periodic plane limit, let `0 ≤ g ≤ β`, `v ≥ 0` and `g+v > 0`. For centred `F ∈ L²`
supported on a finite set `A₀` with `1_{[0,g)}(ℒ)F = 0`, we have, with numerical constants,
`∫₀^∞ e^{c(g+v)t} ∑_x e^{c r_x/ℓ_{g,v}} ‖e^{-vt} D_x e^{-tℒ} F‖₂² dt ≤ C ‖F‖₂²`."

The constants are chosen before `n`, `β`, the law and all other data. It is not needed that `F` is centred, so
this hypothesis of the paper is dropped. `RelaxHeatWeight` is the inequality for an abstract law, with three
estimates for `F` as premises; here they are proved for the printed laws. -/
def RangeWeightedDissipation.Stmt : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ForRangeLaws n β fun site μ => RangeWeightedDissipation.Holds site μ β c C

/-- **Corollary c.range.heat**, P2:L6596–6602: "For `g,v` and the laws of Proposition p.range.weight, let `F,G ∈ L²` be
centred functions supported on finite sets `A₀,A₁`, respectively, both with spectral support in `[g,∞)`. For
`s ≥ 0`, with numerical constants,
`∫_s^∞ e^{-vt} |⟨U_G(t/2), U_F(t/2)⟩| dt ≤ C e^{-c dist(A₀,A₁)/ℓ_{g,v} - c(g+v)s} ‖F‖₂ ‖G‖₂`."

The constants are chosen before `n`, `β`, the law and all other data. It is not needed that `F` and `G` are
centred. `RelaxHeatCross` is the step from the two weighted bounds for an abstract law. -/
def RangeSeparatedHeat.Stmt : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ForRangeLaws n β fun site μ => RangeSeparatedHeat.Holds site μ β c C

end SigmaModel
