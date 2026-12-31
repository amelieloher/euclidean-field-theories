module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Cstar

/-!
# Statements 6.7(a), 6.10 and 8.7 of the working note for M1 (tests of the definitions)

`CondLaw.Stmt` is Statement 6.7 (s:condlaw; parts `PartA`-`PartD`), `Byparts.Stmt` is Statement 6.10 (s:byparts,
note:1537-1544) and `Backstep.Stmt` is Statement 8.7 (s:backstep, note:1852-1859). Constants in the
order: `N`, `ε`, the construction `K`, the fixed objects of the note (the radius
`c₁` of Statement 2.8, the cut-off `χ₀` of Definition 6.6), the parameters of the statement, the
existential constants, then (for 8.7, whose constant depends only on the construction, `ν` and `ε₁`)
the number `c_*` of Definition 8.6, the threshold `β̄₁` of Statement 3.1, the unit vector `X₀` of
Statement 8.4, and last the flow, the level and the objects. These are statements, not theorems:
nothing here is proved.

"For large `α`" (note:163) is `∃ A₀ ≥ 3` after the parameters named before `α` (here `χ₀`, `D` and
`ε₁`) and before the flow.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace CondLaw

/-- The number `c_{m+1}^{-n_c}` of Statement 6.7(a): `c_{m+1} = ∫ e^{-β_m ρ(V)} dV` (Statement 2.14) to the
power minus the number `n_c` of coarse links, in `[0, ∞]`. -/
def normFactor {K : Construction N ε} (F : Flow K) (m : ℕ) : ℝ≥0∞ :=
  (∫⁻ q : SU N, ENNReal.ofReal (Real.exp (-(F.βs m * rho q))) ∂haarSU N)⁻¹ ^
    Fintype.card (Link (Torus (F.side (m + 1))))

/-- **Statement 6.7(a)** (s:condlaw, note:1451-1455), for every flow and every `m`
with `U_{m+1}` defined:
* the triple `((U_m, ω), U_{m+1})` has the density `c_{m+1}^{-n_c} e^{-H_m(U) - ℓ(Q(U,ω),V)}` with
  respect to product Haar measure in `U`, `omegaLaw` in `ω` and product Haar measure in `V`;
* each `P̃_V` is a probability measure, and (e.outputdensity)
  `e^{-H_{m+1}(V)} = c_{m+1}^{-n_c} ∬ e^{-H_m(U) - ℓ(Q(U,ω),V)} dU P(dω)` for every coarse `V`;
* `V ↦ P̃_V` is a Borel kernel;
* for every Borel `Ψ` of the triple with values in `[0, ∞]`, `V ↦ 𝓔_V[Ψ(·,·,V)]` is Borel and
  `E[Ψ] = E[𝓔_V[Ψ(·,·,V)]|_{V = U_{m+1}}]`;
* for every bounded Borel `Ψ`, the same (Bochner integrals), and
  `E[Ψ | U_{m+1}] = 𝓔_V[Ψ(·,·,V)]|_{V=U_{m+1}}` almost surely; likewise for bounded Borel functions of
  the pair `(U_m, U_{m+1})`. -/
def PartA (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
    F.fullJoint m hm1 =
      (((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).prod
        (haarField (N := N) (F.side (m + 1)))).withDensity
          (fun p => normFactor F m * F.condDensity m hm1 p.2 p.1) ∧
    (∀ V, IsProbabilityMeasure (F.condLaw m hm1 V) ∧
      ENNReal.ofReal (Real.exp (-F.energyAt (m + 1) hm1 V)) =
        normFactor F m *
          ∫⁻ p, F.condDensity m hm1 V p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1))))) ∧
    (∀ S, MeasurableSet S → Measurable fun V => F.condLaw m hm1 V S) ∧
    (∀ g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞, Measurable g →
      Measurable (fun V => ∫⁻ q, g (q, V) ∂(F.condLaw m hm1 V)) ∧
      ∫⁻ p, g p ∂(F.fullJoint m hm1) =
        ∫⁻ V, (∫⁻ q, g (q, V) ∂(F.condLaw m hm1 V)) ∂(F.law (m + 1) hm1)) ∧
    (∀ g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ, Measurable g → (∃ C, ∀ p, |g p| ≤ C) →
      Measurable (fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V)) ∧
      ∫ p, g p ∂(F.fullJoint m hm1) =
        ∫ V, (∫ q, g (q, V) ∂(F.condLaw m hm1 V)) ∂(F.law (m + 1) hm1) ∧
      F.condTriple m hm1 g =ᵐ[F.fullJoint m hm1] fun p => ∫ q, g (q, p.2) ∂(F.condLaw m hm1 p.2)) ∧
    ∀ f : F.Fine m × F.Coarse m → ℝ, Measurable f → (∃ C, ∀ p, |f p| ≤ C) →
      F.condPair m hm1 f =ᵐ[F.jointLaw m hm1] fun p => ∫ q, f (q.1, p.2) ∂(F.condLaw m hm1 p.2)

/-- **Statement 6.7(b)** (note:1460): if `g'` is a gauge transformation of `Λ_m` and `g(y) = g'(by)`, then
`Ξ(g'U, gV) = Ξ(U,V)`, with `Ξ(U,V) = ∫ e^{-ℓ(Q(U,ω),V)} P(dω)` (`Flow.Xi`). -/
def PartB (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (g' : Gauge (Torus (F.side m)) N)
    (U : F.Fine m) (V : F.Coarse m),
    F.Xi m hm1 (gaugeAct g' U) (gaugeAct (fun y => g' (coarsePt (F.side_succ hm1) y)) V) =
      F.Xi m hm1 U V

/-- **Statement 6.7(c)** (note:1461): for every coarse `V`, gauge transformation `g` of `Λ_{m+1}` and
bounded Borel `φ` of coarse fields, `𝓔_{gV}[φ(Q(U,ω))] = 𝓔_V[φ(gQ(U,ω))]`. -/
def PartC (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (g : Gauge (Torus (F.side (m + 1))) N) (φ : F.Coarse m → ℝ), Measurable φ →
    (∃ C, ∀ v, |φ v| ≤ C) →
    ∫ p, φ (K.Q (F.side_succ hm1) p.1 p.2) ∂(F.condLaw m hm1 (gaugeAct g V)) =
      ∫ p, φ (gaugeAct g (K.Q (F.side_succ hm1) p.1 p.2)) ∂(F.condLaw m hm1 V)

/-- **Statement 6.7(d)** (note:1462-1466, (e.treedensity)): with the objects of Definition 6.6, for every
coarse `V` the image of `P̃_V` under `(U, ω) ↦ g'(U,V) U` is the probability measure on the fields
`U'` which are one on `𝒯` with the density proportional to `e^{-H_m(U')} Ξ(U', g(V)V)` against
product Haar measure on the other links (`treeHaar`). This measure identity is the note's formula
for every bounded or nonnegative Borel `F` of the fine fields. -/
def PartD (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ)
    (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m),
    let ν := (treeHaar (N := N) K.b (F.side m)).withDensity fun U =>
      ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U) * F.Xi m hm1 U (gaugeAct (S.g V) V))
    (F.condLaw m hm1 V).map (fun p => gaugeAct (S.gPrime p.1 V) p.1) = (ν Set.univ)⁻¹ • ν

/-- **Statement 6.7** (s:condlaw), all four parts. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartA N ε K ∧ PartB N ε K ∧ PartC N ε K ∧ PartD N ε K

/-- The conditional expectation of a bounded Borel function of `U_m` given `U_{m+1}` is the
`P̃_V`-average (a consequence of 6.7(a), proved). -/
theorem condNext_eq {K : Construction N ε} (h : PartA N ε K) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (f : F.Fine m → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ U, |f U| ≤ C) :
    F.condNext m hm1 f =ᵐ[F.jointLaw m hm1] fun p => ∫ q, f q.1 ∂(F.condLaw m hm1 p.2) := by
  obtain ⟨C, hC⟩ := hb
  exact (h F m hm1).2.2.2.2.2 (fun p => f p.1) (hf.comp measurable_fst) ⟨C, fun p => hC p.1⟩

end CondLaw

namespace Byparts

/-- The hypotheses of Statement 6.10 on the function `f` and the number `Fb`, in the setting `S` with
`α = β_m`: `f` is jointly Borel, continuously differentiable in the fine coordinates outside `𝒯`
(through `zeroTree`, Defs/Common, as in 6.11), and
`|f| ≤ Fb`, `|∂_{e'}f| ≤ Fb` for `e' ∉ 𝒯` at the fields with `|A|, |B| ≤ 2(log α)^{2D+7}` (`A`
vanishing on `𝒯`). -/
def FunHyp {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
    {χ₀ : ℝ → ℝ} {D : ℝ} (_S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (Fb : ℝ) : Prop :=
  let r := 2 * Real.log (F.βs m) ^ (2 * D + 7)
  Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
    f p.1 p.2) ∧
  (∀ B, ContDiff ℝ 1 fun A : Field (Torus (F.side m)) (Lie N) => f (zeroTree K.b A) B) ∧
  0 ≤ Fb ∧
  ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ e, ‖B e‖ ≤ r) →
    |f A B| ≤ Fb ∧ ∀ e', ¬ inTreeT K.b e' → ‖coordGrad (fun A' => f A' B) A e'‖ ≤ Fb

/-- The left side of Statement 6.10, a function of the coarse field `V`:
`⟨(A - J^Λ B)_e f⟩(V) - Σ_{e' ∉ 𝒯} Γ^Λ(e,e') ⟨∂_{e'} f⟩(V)`; the sum runs over the free links only
(`Γ^Λ(e,e') = 0` for `e' ∈ 𝒯`, and the derivatives on the tree have no use). -/
def lhs {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
    {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (e : Link (Torus (F.side m))) (V : Field (Torus (F.side (m + 1))) (SU N)) : Lie N :=
  S.avg (fun A B => f A B • (A e - F.JL m hm1 B e)) V -
    ∑ e' : FreeT K.b (F.side m),
      F.GammaL m hm1 e e'.1 • S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1) V

/-- Statement 6.10 (s:byparts): in the setting of Definition 6.6, with the radius `c₁`, the fixed cut-off
`χ₀` and the real exponent `D ≥ 6`, for a fine link `e ∉ 𝒯` with `|e - bo| ≤ (log α)^5` and `f`, `Fb`
as in `FunHyp`, for every `ε₁ > 0` and large `α` (a threshold depending on `c₁`, `χ₀`, `D`, `ε₁`),
`‖⟨(A - J^Λ B)_e f⟩ - Σ_{e'∉𝒯} Γ^Λ(e,e')⟨∂_{e'} f⟩‖_{1,𝒰} ≤ Fb α^{-1/2+ε₁}`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ →
    ∀ D : ℝ, 6 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
      A₀ ≤ F.βs m →
      ∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
        (pdist e.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5 →
        ∀ (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
          (Fb : ℝ), FunHyp S f Fb →
          S.norm1U (lhs S f e) ≤ ENNReal.ofReal (Fb * F.βs m ^ (-(1 / 2 : ℝ) + ε₁))

end Byparts

namespace Backstep

/-- `R_Y = ⌈(log β_M)^6⌉` (note:1756) for the level `M = levelM β`. -/
def radiusY {K : Construction N ε} (F : Flow K) (β : ℝ) : ℕ :=
  ⌈Real.log (F.βs (K.levelM β)) ^ 6⌉₊

/-- The left side of Statement 8.7: `‖E[P(B_{m'}) | U_{m'+1}] - 𝒥_{m',1}P(B_{m'+1})‖_{L¹}`, in
`[0, ∞]`, under the joint law of `(U_{m'}, U_{m'+1})`. -/
def lhs {K : Construction N ε} (F : Flow K) (β c₁ : ℝ) (X₀ : Lie N) (m' : ℕ)
    (hm1 : F.Def (m' + 1)) (P : Poly N 4) : ℝ≥0∞ :=
  ∫⁻ p, ‖F.condNext m' hm1 (fun U => P.eval (Bfield (F.βs m') c₁ X₀ (radiusY F β) U)) p -
      Jexp K.params m' 1 P (Bfield (F.βs (m' + 1)) c₁ X₀ (radiusY F β) p.2)‖ₑ ∂(F.jointLaw m' hm1)

/-- Statement 8.7 (s:backstep), with the standing hypotheses of Section 8 (note:1756): `c₁` the radius
of Statement 2.8, `c_*` a value of Definition 8.6, `β ≥ β̄₁` with the conclusions of Statement 3.1,
`L` a multiple of `L₂`, the flow `(n, L/bⁿ, β)`, and `X₀` the unit vector of Statement 8.4. For
`ν > 0` and `0 < ε₁ ≤ 1/8` there is `C(ν, ε₁) > 0`, depending only on the construction (and `c₁`),
`ν` and `ε₁`, and chosen **before** `c_*`, `β̄₁` and `X₀` (the proof at
note:1860-1916 uses of these only the bounds of Statement 3.1(ii) and `|X₀| = 1`), such that, if
`β_M ≥ C(ν, ε₁)`, then for every level `M ≤ m' < M + i_*` and every polynomial `P` of degree at most
`4` with `‖P‖°_ν ≤ 1` which vanishes on gradients, `lhs ≤ C(ν, ε₁) β_M^{-1/2+2ε₁}`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ ν ε₁ : ℝ, 0 < ν → 0 < ε₁ → ε₁ ≤ 1 / 8 → ∃ C : ℝ, 0 < C ∧
    ∀ cstar : ℝ, IsCstar N K.params cstar → ∀ βbar1 : ℝ, LevelsHold K cstar βbar1 →
    ∀ X₀ : Lie N, ‖X₀‖ = 1 →
      ∀ β : ℝ, βbar1 ≤ β → ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) →
      ∀ F : Flow K, F.IsLevelFlow β L → C ≤ F.βs (K.levelM β) →
      ∀ m' : ℕ, K.levelM β ≤ m' → m' < K.levelM β + levelIstar cstar β →
      ∀ (hm1 : F.Def (m' + 1)) (P : Poly N 4), P.wnorm ν ≤ 1 → P.VanishesOnGrad →
        lhs F β c₁ X₀ m' hm1 P ≤
          ENNReal.ofReal (C * F.βs (K.levelM β) ^ (-(1 / 2 : ℝ) + 2 * ε₁))

end Backstep

end YMFlow
