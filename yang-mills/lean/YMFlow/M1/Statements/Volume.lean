module

public import YMFlow.M1.Defs.Common
public import YMFlow.Defs.Correlation
public import Mathlib.Probability.Moments.Covariance

/-!
# Statements 9.1-9.6 of the working note for M1

`CondExp.Stmt` is 9.1 (s:condexp), `LinkRP.Stmt` 9.2 (s:linkrp), `Marginal.Stmt` 9.3 (s:marginal),
`Murp.Stmt` 9.4 (s:murp), `Witness.Stmt` 9.5 (s:witness), `LastStep.Stmt` 9.6 (s:laststep).
Constants in a fixed order. These are statements, not theorems; proved here is only the
bridging lemma `InfVol.tendsto_integral_of_tendsto` (Statement 1.3 along a given sequence).

New definitions (each with a doc string): in `InfVol`, the restriction of a field of `ℤ⁴` to a finite
set `Y` of links (`restr`), product Haar measure on `SU(N)^Y` (`haarY`), gauge transformations at the
endpoints of `Y` (`gaugeY`, `GaugeInvY`); in `CondExp`, `F̄_j`, `h = Rℓ_M/4` and the set `Y_0`;
in `LinkRP`, the reflection `t ↦ -1-t` and the half torus `Λ_+`; in `Marginal`, `Σ(u, U)`, `q_k`,
`p_k`; in `Murp`, the forms `B`, `B_1`, the shift `θ` and the three properties (i)-(iii) of 9.4 = 9.6 (`Props`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Common objects -/

namespace InfVol

/-- The restriction `U|_Y ∈ SU(N)^Y` of a field of `ℤ⁴` to the links of the finite set `Y`, each
labelled positively as `(x, i)` (note, Statements 9.1(a), 9.3, 9.5). -/
def restr (Y : Finset (Link ℤ)) (U : Field ℤ (SU N)) : ↥Y → SU N := fun e => U e.1

/-- The product of the Haar probability measures on `SU(N)^Y` (note, Statements 9.3, 9.5). -/
def haarY (N : ℕ) (Y : Finset (Link ℤ)) : Measure (↥Y → SU N) := Measure.pi fun _ => haarSU N

/-- The gauge transformation `g` acting on `SU(N)^Y` at the endpoints of the links of `Y`:
`(g u)_(x,i) = g(x) u_(x,i) g(x+e_i)⁻¹` (note, Statements 9.1(a), 9.5). Only the values of `g` at the
endpoints of `Y` enter. -/
def gaugeY (Y : Finset (Link ℤ)) (g : Gauge ℤ N) (u : ↥Y → SU N) : ↥Y → SU N :=
  fun e => g e.1.1 * u e * (g e.1.tgt)⁻¹

/-- A function on `SU(N)^Y` is invariant under the gauge transformations at the endpoints of the links
of `Y` (note, Statements 9.1(a), 9.5). -/
def GaugeInvY (Y : Finset (Link ℤ)) (H : (↥Y → SU N) → ℝ) : Prop :=
  ∀ (g : Gauge ℤ N) (u : ↥Y → SU N), H (gaugeY Y g u) = H u

/-- Statement 1.3 along a given sequence of sides (bridging lemma for 9.3 and 9.5):
if the images `periodicWilson N β (L k)` of Wilson's laws converge weakly to `μ`, the expectation of
every continuous function `Ψ` of the field of `ℤ⁴` under `ν_{β,L_k}` (of the periodic extension)
converges to its expectation under `μ`. The Lean form of 1.3 (
`IsInfiniteVolumeLimit.tendsto_integral`) gives this along some witnessing sequence; 9.3 and 9.5 fix
the sequence `L_k`, so they need it along every one. The proof is the same. -/
theorem tendsto_integral_of_tendsto {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))}
    {L : ℕ → ℕ+} (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Continuous Ψ) :
    Tendsto (fun k => ∫ U, Ψ (periodic (L k) U) ∂wilsonLaw (L k) β) atTop
      (𝓝 (∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))))) := by
  let f : BoundedContinuousFunction (Field ℤ (SU N)) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨Ψ, hΨ⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f
  have h2 : ∀ k, ∫ U, f U ∂((periodicWilson N β (L k) : ProbabilityMeasure _) :
      Measure (Field ℤ (SU N))) = ∫ U, Ψ (periodic (L k) U) ∂wilsonLaw (L k) β := fun k =>
    integral_map (measurable_periodic (L k)).aemeasurable hΨ.aestronglyMeasurable
  simp only [h2] at h1
  exact h1

end InfVol

open InfVol

/-! ## Statement 9.1 (s:condexp) -/

namespace CondExp

variable {K : Construction N ε}

/-- `F̄_j(U)` (Statement 9.1): the expectation of `F_j(U_M)` over the variables of the `M` block
averages with `U_0 = U`, that is the integral of `F_j` (of the periodic extension of `U_M`, so that
`p + j e_4` is read on `Λ_M`) against the law `kernelFrom0` of `U_M` given `U_0 = U`
(Statement 2.14, `Joint.Given`). `plaqFn j` is `F_j` of Statement 8.9 (`Defs/Common`). -/
def Fbar (F : Flow K) (M : ℕ) (hM : F.Def M) (j : ℕ) (U : Field (Torus (F.side 0)) (SU N)) : ℝ :=
  ∫ V, plaqFn j (periodic (F.side M) V) ∂(F.kernelFrom0 M hM U)

/-- `h = R ℓ_M / 4` with `ℓ_M = b^M`, `M = K.levelM β` (Statement 9.1; an integer when `4 ∣ R`). -/
def hgt (K : Construction N ε) (β : ℝ) (R : ℕ) : ℕ := R * K.b ^ K.levelM β / 4

/-- `Y_0`: the links of `ℤ⁴` with both endpoints at distance at most `h` from the origin
(Statement 9.1; `ballLinks h` are the links with base point in `[-h, h]⁴`). -/
def Y0 (h : ℕ) : Finset (Link ℤ) := (ballLinks h).filter fun e => pdist e.tgt 0 ≤ h

/-- The point `4y = 4h e_4 = R ℓ_M e_4` of `ℤ⁴`. -/
def y4 (h : ℕ) : Pt ℤ := Pi.single 3 ((4 * h : ℕ) : ℤ)

/-- Statement 9.1 (s:condexp, note:1976-1996), for every `c_*` and `β̄₁` with the conclusions of
Statement 3.1 (`LevelsHold`): let `β ≥ β̄₁`, `R` a multiple of `4` with `R/4 ≥ (3/2)(R_0+2) + 3`,
`b^{3εn} > 2R`, `L` a multiple of `L_2`, `F` the flow `(n, L/bⁿ, β)` and `M` its level (defined, by
3.1(ii); the proof of definedness is an argument), `h = Rℓ_M/4`, `y = h e_4`. Then reduction modulo
`L` is injective on the endpoints of the links of `Y_0`, and (a) `F̄_0` is Borel with values in
`[0, 2]` and gauge invariant, and `F̄_0(U) = H(U|_{Y_0})` (restriction of the periodic extension) for
a Borel `H` on `SU(N)^{Y_0}` invariant under the gauge transformations at the endpoints of `Y_0`, with
values in `[0, 2]`, and `F̄_R(U) = H((sh_{4y} per U)|_{Y_0})`; (b) `F̄_R(U) = F̄_0(sh_{4y} U)` on
`Λ_0`; (c) `cov_{ν_{β,L}}[F̄_0, F̄_R] = cov_M[F_0, F_R]`, `cov_M` the covariance under the law of
the periodic extension of `U_M` (8.8, 8.9), the same `covM` and `plaqFn` as in 8.9 (`Defs/Common`;
`covM` is `E[GG'] - E[G]E[G']`). Differences from the note: the values of `H` in
`[0, 2]` and the form of `F̄_R` through `H` are added; Statement 9.7 (Step 2) uses both, and the note
proves them only inside the proof (`H = F̄_0 ∘ ι`, and `per ∘ sh = sh ∘ per`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (cstar βbar1 : ℝ), LevelsHold K cstar βbar1 → ∀ β : ℝ, βbar1 ≤ β →
  ∀ R : ℕ, 4 ∣ R → 3 * ((K.R₀ : ℝ) + 2) / 2 + 3 ≤ (R : ℝ) / 4 →
  2 * (R : ℝ) < (K.b : ℝ) ^ (3 * ε * (K.stepsM1 β : ℝ)) →
  ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) → ∀ F : Flow K, F.IsLevelFlow β L →
  ∀ hM : F.Def (K.levelM β),
    Set.InjOn (proj (F.side 0)) {x | ∃ e ∈ Y0 (hgt K β R), x = e.1 ∨ x = e.tgt} ∧
    -- (a)
    Measurable (Fbar F (K.levelM β) hM 0) ∧
    (∀ U, 0 ≤ Fbar F (K.levelM β) hM 0 U ∧ Fbar F (K.levelM β) hM 0 U ≤ 2) ∧
    (∀ (g : Gauge (Torus (F.side 0)) N) U,
      Fbar F (K.levelM β) hM 0 (gaugeAct g U) = Fbar F (K.levelM β) hM 0 U) ∧
    (∃ H : (↥(Y0 (hgt K β R)) → SU N) → ℝ, Measurable H ∧ (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧
      GaugeInvY (Y0 (hgt K β R)) H ∧
      (∀ U, Fbar F (K.levelM β) hM 0 U = H (restr (Y0 (hgt K β R)) (periodic (F.side 0) U))) ∧
      ∀ U, Fbar F (K.levelM β) hM R U =
        H (restr (Y0 (hgt K β R)) (translate (y4 (hgt K β R)) (periodic (F.side 0) U)))) ∧
    -- (b)
    (∀ U, Fbar F (K.levelM β) hM R U =
      Fbar F (K.levelM β) hM 0 (translate (proj (F.side 0) (y4 (hgt K β R))) U)) ∧
    -- (c)
    covariance (Fbar F (K.levelM β) hM 0) (Fbar F (K.levelM β) hM R)
        (wilsonLaw (F.side 0) (F.βs 0)) =
      covM F (K.levelM β) hM (plaqFn 0) (plaqFn R)

end CondExp

/-! ## Statement 9.2 (s:linkrp) -/

namespace LinkRP

/-- The reflection `R : t ↦ -1 - t` of the time coordinate (`3`) of a torus, as a symmetry; its pull
`U ↦ U^R` is the signed pullback of Statement 9.2: `U^R(x,i) = U(Rx, i)` for `i ≤ 3` and
`U^R(x,4) = U(Rx - e_4, 4)⁻¹` (`Sym.pull`). -/
def reflT (L : ℕ+) : Sym (Torus L) := ⟨1, fun k => decide (k = 3), Pi.single 3 (-1)⟩

/-- The links with both endpoints in `Λ_+`, the points with time in `{0, …, h-1}`. -/
def PlusLinks (L : ℕ+) (h : ℕ) : Set (Link (Torus L)) :=
  {e | (e.1 3).val < h ∧ (e.tgt 3).val < h}

/-- Statement 9.2 (s:linkrp, note:1998-2022): let `L = 2h` with `h ≥ 2` and `β ≥ 0`. For every real
bounded Borel function `F` of the links with both endpoints in `Λ_+` which is invariant under all
gauge transformations of the torus, `E_{ν_{β,L}}[F(U) F(U^R)] ≥ 0`. No difference from the note. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (h : ℕ), (L : ℕ) = 2 * h → 2 ≤ h → ∀ β : ℝ, 0 ≤ β →
    ∀ F : Field (Torus L) (SU N) → ℝ, Measurable F → (∃ C : ℝ, ∀ U, |F U| ≤ C) →
      DependsOn F (PlusLinks L h) → GaugeInv F →
      0 ≤ ∫ U, F U * F ((reflT L).pull U) ∂(wilsonLaw L β)

end LinkRP

/-! ## Statement 9.3 (s:marginal) -/

namespace Marginal

open Classical in
/-- The torus field `U'` which equals `u` on the projections of the links of `Y` and `U` elsewhere
(Statement 9.3). (When the projection is injective on `Y`, the link of `Y` above a torus link is
unique.) -/
def replace (L : ℕ+) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) :
    Field (Torus L) (SU N) :=
  fun e => if h : ∃ f : ↥Y, projLink L f.1 = e then u h.choose else U e

/-- `Σ(u, U)`: the sum of `ρ(U'(p))` over the plaquettes `p` of `ℤ⁴` which contain a link of `Y`
(`plaqAround Y`), read on the periodic extension of `U'` (Statement 9.3). -/
def sigma (L : ℕ+) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p ∈ plaqAround Y, rho (hol (periodic L (replace L Y u U)) p)

/-- `q_k(u | U) = e^{-β Σ(u,U)} / ∫ e^{-β Σ(u',U)} du'` (Statement 9.3), `du'` product Haar. -/
def qk (β : ℝ) (L : ℕ+) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) : ℝ :=
  Real.exp (-β * sigma L Y u U) / ∫ u', Real.exp (-β * sigma L Y u' U) ∂haarY N Y

/-- `p_k(u) = E_{ν_{β,L}}[q_k(u | U)]` (Statement 9.3). -/
def pk (N : ℕ) (β : ℝ) (L : ℕ+) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) : ℝ :=
  ∫ U, qk β L Y u U ∂(wilsonLaw L β)

/-- The vertices of the plaquettes of `ℤ⁴` which contain a link of `Y`. -/
def plaqPoints (Y : Finset (Link ℤ)) : Set (Pt ℤ) :=
  {x | ∃ p ∈ plaqAround Y, ∃ k, x = (p.links k).1 ∨ x = (p.links k).tgt}

/-- Statement 9.3 (s:marginal, note:2024-2033): let `μ` be an infinite-volume limit with parameter `β`
along multiples of `L_2`, witnessed by the sequence `L_k`, and `Y` a finite set of links. For every
`k` such that reduction modulo `L_k` is injective on the vertices of the plaquettes which contain a link
of `Y`, `p_k` is a continuous density of the law of `(per U)|_Y` under `ν_{β,L_k}` with respect to
product Haar measure; the law of `U|_Y` under `μ` has a continuous density `p` with
`e^{-2|β|P_Y} ≤ p ≤ e^{2|β|P_Y}`, `P_Y = #plaqAround Y`; and `p_k → p` uniformly. The hypothesis on
`L_k` is the definition of a witnessing sequence (Definition 1.2(a)). No difference from the note. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (β : ℝ) (L₂ : ℕ+) (μ : ProbabilityMeasure (Field ℤ (SU N))) (L : ℕ → ℕ+),
    (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) → Tendsto (fun k => (L k : ℕ)) atTop atTop →
    Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ) →
    ∀ Y : Finset (Link ℤ),
      (∀ k, Set.InjOn (proj (L k)) (plaqPoints Y) →
        Continuous (pk N β (L k) Y) ∧
        (periodicWilson N β (L k) : Measure (Field ℤ (SU N))).map (restr Y) =
          (haarY N Y).withDensity fun u => ENNReal.ofReal (pk N β (L k) Y u)) ∧
      ∃ p : (↥Y → SU N) → ℝ, Continuous p ∧
        (∀ u, Real.exp (-(2 * |β| * (plaqAround Y).card)) ≤ p u ∧
          p u ≤ Real.exp (2 * |β| * (plaqAround Y).card)) ∧
        (μ : Measure (Field ℤ (SU N))).map (restr Y) =
          (haarY N Y).withDensity (fun u => ENNReal.ofReal (p u)) ∧
        TendstoUniformly (fun k => pk N β (L k) Y) p atTop

end Marginal

/-! ## Statement 9.4 (s:murp) -/

namespace Murp

/-- `B(F, G) = E_μ[(ΘF) G]` (Statement 9.4); `reflectionForm μ Ψ = B μ Ψ Ψ`. -/
def B (μ : ProbabilityMeasure (Field ℤ (SU N))) (F G : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, F (reflect4.pull U) * G U ∂(μ : Measure (Field ℤ (SU N)))

/-- `B_1(F, G) = E_μ[(ΘF) θG]` (Statement 9.4); `transferForm μ Ψ = B1 μ Ψ Ψ`. -/
def B1 (μ : ProbabilityMeasure (Field ℤ (SU N))) (F G : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, F (reflect4.pull U) * G (translate (unit 3) U) ∂(μ : Measure (Field ℤ (SU N)))

/-- `θF = F ∘ sh_{e_4}`. -/
def theta (F : Field ℤ (SU N) → ℝ) : Field ℤ (SU N) → ℝ := fun U => F (translate (unit 3) U)

/-- The properties (a)-(c) of Statement 9.4, which are the hypotheses (i)-(iii) of Statement 9.6:
(i) `E_μ[Ψ ∘ sh_v] = E_μ[Ψ]` and `E_μ[Ψ ∘ refl] = E_μ[Ψ]` for local observables `Ψ` and `v ∈ ℤ⁴`;
(ii) `B`, `B_1` are symmetric bilinear forms on `𝒜_c = positiveAlgebra N` (bilinearity written
out: additivity and homogeneity in the first argument), `B_1(F,G) = B(θF,G)` and
`B(θF,G) = B(F,θG)`; (iii) `B(F,F) ≥ 0` and `B_1(F,F) ≥ 0` on `𝒜_c`. -/
def Props (μ : ProbabilityMeasure (Field ℤ (SU N))) : Prop :=
  (∀ Ψ : Field ℤ (SU N) → ℝ, IsLocalObservable Ψ → ∀ v : Pt ℤ,
    ∫ U, Ψ (translate v U) ∂(μ : Measure (Field ℤ (SU N))) =
        ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) ∧
      ∫ U, Ψ (reflect4.pull U) ∂(μ : Measure (Field ℤ (SU N))) =
        ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N)))) ∧
  (∀ F ∈ positiveAlgebra N, ∀ G ∈ positiveAlgebra N,
    B μ F G = B μ G F ∧ B1 μ F G = B1 μ G F ∧ B1 μ F G = B μ (theta F) G ∧
      B μ (theta F) G = B μ F (theta G)) ∧
  (∀ F ∈ positiveAlgebra N, ∀ F' ∈ positiveAlgebra N, ∀ G ∈ positiveAlgebra N, ∀ c : ℝ,
    B μ (F + F') G = B μ F G + B μ F' G ∧ B μ (c • F) G = c * B μ F G ∧
      B1 μ (F + F') G = B1 μ F G + B1 μ F' G ∧ B1 μ (c • F) G = c * B1 μ F G) ∧
  ∀ F ∈ positiveAlgebra N, 0 ≤ B μ F F ∧ 0 ≤ B1 μ F F

/-- Statement 9.4 (s:murp, note:2035-2055): for `β ≥ 0`, an even `L_2` and an infinite-volume limit `μ`
along multiples of `L_2`, the properties `Props` hold. Difference from the note: the witnessing
sequence of the note is not needed in the statement (the conclusions do not mention it); bilinearity
is written out. -/
def Stmt (N : ℕ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ L₂ : ℕ+, Even (L₂ : ℕ) →
    ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β L₂ μ → Props μ

end Murp

/-! ## Statement 9.5 (s:witness) -/

namespace Witness

/-- Statement 9.5 (s:witness, note:2057-2070): let `μ` be an infinite-volume limit with parameter `β`
along multiples of `L_2`, witnessed by `L_k`; `Y_0` a finite set of links, `v ∈ ℤ⁴` with
`Y_0 ∩ (Y_0 + v) = ∅`, `a > 0`. If for all large `k` there is a Borel `H_k` on `SU(N)^{Y_0}` with
values in `[0, 2]`, invariant under the gauge transformations at the endpoints of `Y_0`, with
`cov_{ν_{β,L_k}}[H_k ∘ per, H_k ∘ sh_v ∘ per] ≥ a` (`H_k` applied to the restriction to `Y_0`), then
there is a continuous gauge invariant function `Ĥ` of the links in `Y_0` with values in `[0, 2]` and
`cov_μ[Ĥ, Ĥ ∘ sh_v] ≥ a/4`. No difference from the note. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (β : ℝ) (L₂ : ℕ+) (μ : ProbabilityMeasure (Field ℤ (SU N))) (L : ℕ → ℕ+),
    (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) → Tendsto (fun k => (L k : ℕ)) atTop atTop →
    Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ) →
    ∀ (Y₀ : Finset (Link ℤ)) (v : Pt ℤ), Disjoint Y₀ (shiftLinks v Y₀) → ∀ a : ℝ, 0 < a →
      (∀ᶠ k in atTop, ∃ Hk : (↥Y₀ → SU N) → ℝ, Measurable Hk ∧ (∀ u, 0 ≤ Hk u ∧ Hk u ≤ 2) ∧
        GaugeInvY Y₀ Hk ∧
        a ≤ covariance (fun U => Hk (restr Y₀ (periodic (L k) U)))
          (fun U => Hk (restr Y₀ (translate v (periodic (L k) U)))) (wilsonLaw (L k) β)) →
      ∃ Hh : Field ℤ (SU N) → ℝ, Continuous Hh ∧ GaugeInv Hh ∧ DependsOn Hh (Y₀ : Set (Link ℤ)) ∧
        (∀ U, 0 ≤ Hh U ∧ Hh U ≤ 2) ∧
        a / 4 ≤ covariance Hh (fun U => Hh (translate v U)) (μ : Measure (Field ℤ (SU N)))

end Witness

/-! ## Statement 9.6 (s:laststep) -/

namespace LastStep

/-- Statement 9.6 (s:laststep, note:2072-2099): let `μ` be a probability measure on the fields of `ℤ⁴`
with the properties (i)-(iii) (`Murp.Props`). Let `h ≥ 1`, `y = h e_4`, and `H` a continuous gauge
invariant function of finitely many links with both endpoints in the slab `-h ≤ x_4 ≤ h`, with
`|H| ≤ 2`, `E_μ[H] = 0` and `E_μ[H θ_{4y}H] ≥ c' > 0`. Then `c' ≤ 4`, and `ξ ≥ X` for every
`X ∈ (0, X_0]`, `X_0 = 2h / log(8/c')`. No difference from the note. -/
def Stmt (N : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), Murp.Props μ →
    ∀ h : ℕ, 1 ≤ h → ∀ H : Field ℤ (SU N) → ℝ, Continuous H → GaugeInv H →
      (∃ Y : Finset (Link ℤ), (∀ e ∈ Y, |e.1 3| ≤ (h : ℤ) ∧ |e.tgt 3| ≤ (h : ℤ)) ∧
        DependsOn H (Y : Set (Link ℤ))) →
      (∀ U, |H U| ≤ 2) → ∫ U, H U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      ∀ c' : ℝ, 0 < c' →
        c' ≤ ∫ U, H U * H (translate (Pi.single 3 (4 * (h : ℤ))) U) ∂(μ : Measure (Field ℤ (SU N))) →
        c' ≤ 4 ∧ ∀ X : ℝ, 0 < X → X ≤ 2 * h / Real.log (8 / c') → CorrelationLengthAtLeast μ X

end LastStep

end YMFlow
