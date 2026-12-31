/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper file Family in
`Formal`; nothing is copied from them.
-/
import YMFlowBridge.Defs.Energy
import Family

/-!
# T10. Admissibility (A-correspondence.tex:146-229), and Wilson's energy

"for every output of T9 with m < m*, the energy H_{m+1} = −log(f_{m+1}/∫ f_{m+1}) is admissible
with coefficient β_{m+1} and the constants of T3. Wilson's energy is admissible with E = 0."

The output of T9 at native level `i` is a representative `u` with `Lives`, related by `Relays` to the
representative `w` above it, whose coefficient is in its band; `Coarse F nn v i u w` collects these hypotheses and
the positivity and continuity of `u.eval` (from T9F). The objects of Definition d.admissible are explicit:
`α = u.beta`, `τ = t/2` with OpenAI's threshold `t = u.p.threshold = h^{-1/2} exp((log log h)²)`, `h` the number
`hatBeta i` (A-correspondence.tex:91), `W` with `a_X = aCore u.path u.clip α`, and `E_X = ECore u.activities t X`.

Constants. Every part gives its constants for a sheet `p` and a block factor `b`, before the prefix family `F`,
and holds for every smaller rate `c > 0`, larger `C`, larger `C_j` and every `F` whose bar is above a threshold
`h_*`. The threshold `h_*` of `T10` contains `max(12, 3 κ log b)` (A-correspondence.tex:158: "$\nf h4\le\alpha\le3h$
if $\beta_*\ge3\kappa\log b$"; :329: "$\beta_*\ge12$").

Uses (the statements which the proof of each one applies): T10_2c1 uses T0c, T10_1; T10_2c2 uses T10_0; T10_2c follows from T10_2c1 and T10_2c2 (proved below); T10_2a and T10_2b take the family
of T10_2c; T10_2b follows from T10_2b1 to T10_2b4 (`Statements/Hessian.lean`, proved there); T10_3a uses T0c, T10_0;
T10_3b uses T0c, T10_1, T10_3a; T10_4a uses nothing; T10_4r uses nothing; T10_4b uses T0d, T10_4r; T10_5a and
T10_5b use T0d, T10_1, T10_4a, T10_4r; T10 uses T0b, T10_1, T10_2a, T10_2b, T10_2c, T10_3a, T10_3b, T10_4b, T10_5a, T10_5b. Several
proofs also use the fields of `Lives` (OpenAI's `Shoot.Lives`, YM/Shoot/Criteria.lean:74): `valid.paths` (the
weighted bounds of the path data, the metric normalisation `metric_zero` and the loop jets `loop_jets`) and
`valid.labels` (the raw bound `EBound` of the regular activities and the bound `KBound` of the forced ones).
Wilson's energy is the separate statement `TW`.
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory YM YM.RG YM.RG.Supply YM.Wilson

/-- The hypotheses of T10 on the representative `u` at native level `i < nn` of the depth-`nn` schedule of a prefix
family and its predecessor `w` at level `i + 1` ("for every output of T9 with m < m*"). -/
structure Coarse {n : ℕ} {p : Sheet (G n)} {b : Lattice.Side} (F : HS.PrefixFamily p b) (nn v i : ℕ)
    (u : Rep (G n) ((F.levels nn).S.side i v)) (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)) : Prop where
  lt : i < nn
  lives : Shoot.Lives (F.R nn) nn i v u
  relays : (F.R nn).Relays nn i v u w
  band : w.beta ∈ Shoot.band (F.levels nn) (i + 1)
  pos : ∀ U, 0 < u.eval U
  cont : Continuous u.eval

/-- The function `S = α W + E` on the torus of side `s` of a representative (A-correspondence.tex:152). -/
def repS {n : ℕ} {s : ℕ+} (u : Rep (G n) s) (U : Field (Torus s) (SU (n + 2))) : ℝ :=
  u.beta * Wtorus u.path u.clip u.beta (read U) + ∑ X, ECore u.activities u.p.threshold X U

/-- **T10.0. Chart transfer**: bounds of the derivatives at the centre of a chart give
bounds of the derivatives at nearby points of the chart centred elsewhere: for `‖a‖ ≤ r`, the `j`-th derivative at
`a` of `a' ↦ f(exp(a')U)` is at most `K` times the sum of the norms of the derivatives of order `≤ j` of `f` at
`exp(a)U`, if `f` is `C^j` there. `r` and `K` depend only on `N` and `j`, not on the set `X` of links. -/
def T10_0.Stmt : Prop :=
  ∀ N j : ℕ, 2 ≤ N → ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, ∀ {R : Type} [CommRing R] [DecidableEq R]
    (X : Finset (Link R)) (f : Field R (SU N) → ℝ) (U : Field R (SU N)) (a : X → Lie N), ‖a‖ ≤ r →
    ContDiffAt ℝ j (chart f X (expMul (extendZero X a) U)) 0 →
    ‖iteratedFDeriv ℝ j (chart f X U) a‖ ≤
      K * ∑ k ∈ Finset.range (j + 1), ‖derivX f X (expMul (extendZero X a) U) k‖

/-- **T10.1. Scale** (A-correspondence.tex:154-158, 172, 188-192, 196), in the
form in which OpenAI's calendar gives the scales. First clause: with `d = κ log b`, an input coefficient in
`[(h+d)/2, 2(h+d)]` and drift at most `d/4` give `h/4 ≤ α ≤ 3h` when `h ≥ max(12, 3d)`. Second clause, for every
`Levels a` of OpenAI (every level of a prefix family is one) and every level `m` with `h = a.clock.hatBeta m` large
and `h/4 ≤ α ≤ 3h`:
* the threshold: `τ α^{1/2} exp(-(log log α)²)` lies between two positive constants, `τ = t/2` with OpenAI's
  threshold `t = a.clock.threshold m = (√h)⁻¹ exp((log log h)²)` (A-correspondence.tex:158, "Hence $\tau$ has the
  size required");
* the cover size: OpenAI's cover side `B = a.clock.coverSize m = ⌈(log h)²⌉`, with which the regular activities
  are weighted (`BudgetPoint.mass`), lies between two multiples of `(log α)²`, the scale of the weight of part (iii)
  (A-correspondence.tex:194, "diameter at most $C(\log h)^2|X_i|_h$"); T10.3b and T10.5a use it;
* the loop cap: for every `ε > 0`, OpenAI's bound `Λ = a.clock.loopCap m = 2 M^θ` of the quadratic atoms
  (`Lives.valid.paths.two`, `M = exp((log log h)²)`, `θ = a.clock.theta (a.clock.J m)`) is at most `ε α` for large
  `h`. This uses `Fits.thetaRange` (`θ ≤ 1/J m`) and `Calendar.adm` (`J m ≥ 4`), so `Λ ≤ 2 M^{1/4}`, and
  `2 M^{1/4} ≤ ε α` for large `h` (A-correspondence.tex:180, "since $\exp(\nf14(\log\log h)^2)\le\alpha$ for large
  $h$"; :192, "$\alpha^{-1}\hat\Psi(k)$ is smaller than $\nf\lambda2$ for large~$h$"). T10.2c1 uses it with
  `ε = 1`, T10.2b3 and T10.2b4 with `ε` a fraction of `λ = clip.direct`. -/
def T10_1.Stmt : Prop :=
  (∀ h d α βin : ℝ, 0 < d → 12 ≤ h → 3 * d ≤ h → (h + d) / 2 ≤ βin → βin ≤ 2 * (h + d) →
      |βin - α - d| ≤ d / 4 → h / 4 ≤ α ∧ α ≤ 3 * h) ∧
    ∃ cτ Cτ cB CB : ℝ, 0 < cτ ∧ 0 < cB ∧ ∀ ε : ℝ, 0 < ε → ∃ h₁ : ℝ, 12 ≤ h₁ ∧
      ∀ {Gg : YM.Gauge} (a : Levels Gg) (m : ℕ) (α : ℝ), h₁ ≤ a.clock.hatBeta m →
        a.clock.hatBeta m / 4 ≤ α → α ≤ 3 * a.clock.hatBeta m →
        (cτ ≤ a.clock.threshold m / 2 * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ∧
          a.clock.threshold m / 2 * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ Cτ) ∧
        (cB * Real.log α ^ 2 ≤ (a.clock.coverSize m : ℝ) ∧
          (a.clock.coverSize m : ℝ) ≤ CB * Real.log α ^ 2) ∧
        a.clock.loopCap m ≤ ε * α

/-- **T10.2(c1). The terms of `W`** (A-correspondence.tex:166, 174-176): the terms `wTerm t` of `W`, read on Core
fields, satisfy part (i) of Definition d.admissible term by term with the supports `wSupport t`: each reads only
the links of its support, is smooth and gauge invariant (a gauge transformation conjugates every transported
curvature by `g(0)`), and `Σ_t exp(c d(wSupport t)) ‖wTerm t‖_{C^j} ≤ C_j` for every smaller rate `c > 0` and larger
`C_j`. (Proof: a term of length `l` reads at most `l` links within distance `l`, its `j`-th derivative has at most
`l^j` terms; the weights of `Lives.valid.paths` with the loop cap of T10.1 (`ε = 1`) for `α⁻¹Ψ₂`; `l^j` is absorbed by
a smaller rate; T0c for the chart of the Core; `Lives.valid.paths.invariant` for the gauge invariance of the atoms.
The norms `‖·‖_{C^j}` are derivatives at the centre of the chart at every field, so no chart transfer is needed.) -/
def T10_2c1.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side,
    ∃ (c₁ : ℝ) (Cj₁ : ℕ → ℝ) (h₁ : ℝ), 0 < c₁ ∧
      ∀ (c : ℝ) (Cj : ℕ → ℝ), 0 < c → c ≤ c₁ → (∀ j, Cj₁ j ≤ Cj j) →
      ∀ F : HS.PrefixFamily p b, h₁ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        LocalFamily (n + 2) c Cj (fun t V => wTerm u.path u.clip u.beta t (read V)) (wSupport u.path)

/-- **T10.2(c2). Grouping by support** (A-correspondence.tex:164, "Let $a_X$ be the sum of those of them for which $X$
is the set of these links"): a family of terms which satisfies part (i) of Definition d.admissible term by term
gives, grouped by support, a family of local terms. (Proof: `‖a_X‖_{C^j}` is at most the sum of the norms of its
terms, by the derivative of a series with summable derivatives; T10.0 bounds the derivatives of the charts near
their centres uniformly, which gives smoothness of the series; regroup the series of `ℝ≥0∞`.) -/
def T10_2c2.Stmt : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (T : Type) (c : ℝ) (Cj : ℕ → ℝ) (f : T → Field ℤ (SU N) → ℝ)
    (S : T → Finset (Link ℤ)), 0 < c → LocalFamily N c Cj f S →
      ∃ W : LocalTerms N c Cj, W.a = fun X V => ∑' t : {t : T // S t = X}, f t.1 V

/-- **T10.2(c). The family `a_X` is a family of local terms** (A-correspondence.tex:164-166,
174-176): part (i) of Definition d.admissible for `aCore`: each `a_X` depends on the links of `X`, is
smooth and gauge invariant, and `Σ_X exp(c d(X)) ‖a_X‖_{C^j} ≤ C_j`. It follows from T10.2c1 and T10.2c2
(`T10_2c.of_parts`). -/
def T10_2c.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side,
    ∃ (c₁ : ℝ) (Cj₁ : ℕ → ℝ) (h₁ : ℝ), 0 < c₁ ∧
      ∀ (c : ℝ) (Cj : ℕ → ℝ), 0 < c → c ≤ c₁ → (∀ j, Cj₁ j ≤ Cj j) →
      ∀ F : HS.PrefixFamily p b, h₁ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        ∃ W : LocalTerms (n + 2) c Cj, W.a = aCore u.path u.clip u.beta

/-- T10.2c follows from T10.2c1 and T10.2c2: group the terms of T10.2c1 by their support. -/
theorem T10_2c.of_parts {n : ℕ} (h1 : T10_2c1.Stmt n) (h2 : T10_2c2.Stmt) : T10_2c.Stmt n := by
  intro p hp b
  obtain ⟨c₁, Cj₁, h₁, hc₁, H⟩ := h1 p hp b
  refine ⟨c₁, Cj₁, h₁, hc₁, ?_⟩
  intro c Cj hc hcc hCj F hF nn v i u w hu
  exact h2 (n + 2) (by omega) _ c Cj _ _ hc (H c Cj hc hcc hCj F hF nn v i u w hu)

/-- **T10.2(a). The sum of the `a_X` on the torus of the output side** (A-correspondence.tex:160-166,
172): for every family of local terms with `a_X = aCore u.path u.clip α`, its sum on the torus of side
`(F.levels nn).S.side i v`, the side of `u` and of the output of the step, is `Wtorus`, and that sum is invariant
under gauge transformations and the symmetries of that torus. Only this torus is claimed; it is the one on which T10
needs admissibility. -/
def T10_2a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ h₁ : ℝ,
      ∀ (c : ℝ) (Cj : ℕ → ℝ),
      ∀ F : HS.PrefixFamily p b, h₁ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        ∀ W : LocalTerms (n + 2) c Cj, W.a = aCore u.path u.clip u.beta →
          (∀ U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2)),
            W.onTorus U = Wtorus u.path u.clip u.beta (read U)) ∧
          GaugeInv (W.onTorus (L := (F.levels nn).S.side i v)) ∧
          SymInv (W.onTorus (L := (F.levels nn).S.side i v))

/-- **T10.2(b). The Hessian of `W`** (A-correspondence.tex:178-192): for every family of local
terms with `a_X = aCore u.path u.clip α`, part (ii) of Definition d.admissible holds. -/
def T10_2b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side,
    ∃ (c₂ C₂ h₂ : ℝ), 0 < c₂ ∧
      ∀ (c C : ℝ) (Cj : ℕ → ℝ), c ≤ c₂ → C₂ ≤ C →
      ∀ F : HS.PrefixFamily p b, h₂ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        ∀ W : LocalTerms (n + 2) c Cj, W.a = aCore u.path u.clip u.beta → SecondDerivBounds W C

/-- **T10.3(a). The functions `E_X`, qualitative** (A-correspondence.tex:168-172, 200-204; uses
T10.0 for the termwise derivatives): the cut-off activities `E_X = ECore u.activities t X` are gauge invariant,
depend only on the links of `X`, have six continuous derivatives, vanish at the flat field, their sum is invariant,
and the second derivative at the flat field vanishes on affine fields when `10 diam X ≤ L`. -/
def T10_3a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ h₃ : ℝ,
      ∀ F : HS.PrefixFamily p b, h₃ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        let L := (F.levels nn).S.side i v
        let E := ECore u.activities u.p.threshold
        (GaugeInv (fun U => ∑ X, E X U) ∧ SymInv (fun U => ∑ X, E X U)) ∧
        (∀ X, GaugeInv (E X)) ∧ (∀ X, YMFlow.DependsOn (E X) (X : Set (Link (Torus L)))) ∧
        (∀ X, IsCk 6 (E X) X) ∧ (∀ X, E X 1 = 0) ∧
        ∀ X : Finset (Link (Torus L)), 10 * sdiam X ≤ (L : ℕ) → ∀ e₀ ∈ X,
          ∀ A A' : X → Lie (n + 2), IsAffineLift e₀ A → IsAffineLift e₀ A' →
            derivX (E X) X 1 2 ![A, A'] = 0

/-- **T10.3(b). The weighted bound of the `E_X`** (A-correspondence.tex:194-200; uses T10.1, T10.3a):
for every link `e` and `j ≤ 6`, `Σ_{X ∋ e} exp(c diam X / (log α)²) τ^j ‖D^j E_X‖_∞ ≤ α^{-1-c}`, with
`α = u.beta` and `τ = t/2`. -/
def T10_3b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side,
    ∃ (c₃ h₃ : ℝ), 0 < c₃ ∧ ∀ c : ℝ, 0 < c → c ≤ c₃ →
      ∀ F : HS.PrefixFamily p b, h₃ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
        (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
        let L := (F.levels nn).S.side i v
        let E := ECore u.activities u.p.threshold
        ∀ (e : Link (Torus L)) (j : ℕ), j ≤ 6 →
          (∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
            ENNReal.ofReal (Real.exp (c * sdiam X / Real.log u.beta ^ 2) * (u.p.threshold / 2) ^ j) *
              supDeriv (E X) X j)
            ≤ ENNReal.ofReal (u.beta ^ (-1 - c))

/-- **T10.4(a). Gas bound** (A-correspondence.tex:219, 228: "its logarithm
is at most $4\,\#P$", "the logarithm in~\eqref{e.representation} is at most
$|\Lambda|\exp(-\exp(\nf15(\log\log h)^2))$"): with `h = hatBeta i` and `D_U` the set of flagged sites at OpenAI's
threshold, `0 < gas(U) ≤ exp(#D_U · exp(-exp((log log h)²/5)))`. -/
def T10_4a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ h₄ : ℝ,
    ∀ F : HS.PrefixFamily p b, h₄ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
      (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
      ∀ U : YM.Wilson.Config (G n) ((F.levels nn).S.side i v),
        0 < u.activities.gas u.p U ∧
        u.activities.gas u.p U ≤ Real.exp ((YM.RG.flags u.p.threshold U).card *
          Real.exp (-Real.exp (Real.log (Real.log ((F.levels nn).clock.hatBeta i)) ^ 2 / 5)))

/-- **T10.4(r). The native energy compared with `S`, term by term** (A-correspondence.tex:160-162, 206-228; the
common first step of T10.4b, T10.5a and T10.5b). For the representative `u` of a step and every field `U` of its
torus:
* on the torus, `α W` is the sum over the sites of the average over the 384 signed permutations of the native
  terms without clip and masks: `α Wtorus = 384⁻¹ Σ_s principalRaw(pull s 0 U)` (A-correspondence.tex:162, "the
  function $W(U)$ is the average over the $384$ symmetries of $\sum_{x\in\Lambda}(\dots)(\theta_xU)$");
* the native masked regular activities and the cut-off ones of `E` are summable series;
* hence `H - S`, with `H = -log u.eval`, is `-v |Λ|` plus three differences of native and cut-off terms: the clip
  and masks of the path action, the masks and cutoffs of the regular activities, and `-log gas`.
(Proof: unfold `Rep.eval` and `Rep.exponent`, `log gas` is defined because `u.eval > 0`; reindex the sites by
`expandAt_pull` (YM/Lattice/Path.lean:227) and expand `‖ℓ‖²` into the pairs of rows; regroup `E` by enlarged supports.
All series converge absolutely by `Lives.valid`: `paths` for the path action, `labels.boundE`, the raw bound of the
regular activities, for `E`.) -/
def T10_4r.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ hr : ℝ,
    ∀ F : HS.PrefixFamily p b, hr ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
      (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
      ∀ U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2)),
        u.beta * Wtorus u.path u.clip u.beta (read U) =
            (Fintype.card Signed : ℝ)⁻¹ *
              ∑ s : Signed, principalRaw u.path u.clip u.beta (Lattice.pull s 0 (read U)) ∧
        Summable (fun k => u.activities.regularOccurrence u.p k (read U)) ∧
        Summable (fun k => ETerm u.activities u.p.threshold k (read U)) ∧
        repEnergy u 0 U - repS u U =
          -(u.v * (Fintype.card (Lattice.Site ((F.levels nn).S.side i v)) : ℝ)) +
            (Fintype.card Signed : ℝ)⁻¹ * ∑ s : Signed,
              (u.path.principal u.clip u.p u.beta (Lattice.pull s 0 (read U)) -
                principalRaw u.path u.clip u.beta (Lattice.pull s 0 (read U))) +
            ∑' k, (u.activities.regularOccurrence u.p k (read U) - ETerm u.activities u.p.threshold k (read U)) -
            Real.log (u.activities.gas u.p (read U))

/-- **T10.4(b). Small fields** (A-correspondence.tex:206: "Hence $H-S$ is constant on the set of
these fields"; no flags occur, so the gas is one by `Activities.gas_one`): `H - S` is constant on the fields with
`|U(p)| ≤ τ` for every plaquette, `H = -log u.eval`. (Proof: by T10.4r, `H - S + v|Λ|` is a sum of differences
which all vanish when every chord is at most `τ = t/2`: `clipped` is `λ s²/2` for `s ≤ t`, `kept` holds, every mask
is healthy, every `χ` is one, and the gas is one.) -/
def T10_4b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ h₄ : ℝ,
    ∀ F : HS.PrefixFamily p b, h₄ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
      (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
      ∃ k : ℝ, ∀ U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2)),
        (∀ q, absSU (hol U q) ≤ u.p.threshold / 2) → repEnergy u 0 U - repS u U = k

/-- **T10.5(a). The first large-field bound** (e.largeone; A-correspondence.tex:208-222). (Proof: the
decomposition of T10.4r at `U` and at the flat field; the five contributions of A-correspondence.tex:210-220 bound
the differences per plaquette with chord above `τ`, the regular ones by the raw bound `Lives.valid.labels.boundE`
with the cover size of T10.1, the gas by T10.4a.) -/
def T10_5a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ (C₅ h₅ : ℝ),
    ∀ C : ℝ, C₅ ≤ C →
    ∀ F : HS.PrefixFamily p b, h₅ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
      (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
      ∀ U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2)),
        repEnergy u 0 U - repEnergy u 0 1 ≥ repS u U - repS u 1 -
          C * u.beta ^ 2 *
            ((Finset.univ.filter fun q => u.p.threshold / 2 < absSU (hol U q)).card : ℝ)

/-- **T10.5(b). The second large-field bound** (e.largetwo; A-correspondence.tex:224-228). (Proof:
the decomposition of T10.4r; the clipped plaquette terms give `λ' min(s², τ s)`, the squares `‖ℓ‖²` are nonnegative,
the surviving atoms have chords at most `t`, the regular activities are bounded per site by the raw bound
`Lives.valid.labels.boundE`, the gas by T10.4a; T10.1 compares the errors with `α^{-c}`.) -/
def T10_5b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → ∀ b : Lattice.Side, ∃ (c₅ h₅ : ℝ), 0 < c₅ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₅ →
    ∀ F : HS.PrefixFamily p b, h₅ ≤ F.bar → ∀ (nn v i : ℕ) (u : Rep (G n) ((F.levels nn).S.side i v))
      (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)), Coarse F nn v i u w →
      ∀ U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2)),
        repEnergy u 0 U - repEnergy u 0 1 ≥
          c * u.beta * ∑ q, min (absSU (hol U q) ^ 2) (u.p.threshold / 2 * absSU (hol U q)) -
            u.beta ^ (-c) * (Fintype.card (Pt (Torus ((F.levels nn).S.side i v))) : ℝ)

/-- **T10. Admissibility** (A-correspondence.tex:146-149): constants `c₀, C₀, C_j⁰, h_*` for
the sheet and the block factor such that, for every smaller rate, larger constants, every prefix family with bar at
least `h_*`, and every output `u` of T9 below the top, the energy `-log u.eval + k` is admissible with coefficient
`u.beta`, on every Core torus of the same side. (Proof: `h/4 ≤ α ≤ 3h` and `τ` from T10.1 and T0b, with the band of
`w`, `Relays.drift` and `Fits.driftSmall`; `W` from T10.2c, T10.2a, T10.2b; `E` from T10.3a, T10.3b; part (iv) from
T10.4b, T10.5a, T10.5b; the constants the minimum and maximum of theirs; `h_*` also at least `max(12, 3 κ log b)`;
`subst` the side.) -/
def T10.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → p.kernel.penalty = 1 → ∀ b : Lattice.Side,
    ∃ (c₀ C₀ : ℝ) (Cj₀ : ℕ → ℝ) (hstar : ℝ), 0 < c₀ ∧
      ∀ (c C : ℝ) (Cj : ℕ → ℝ), 0 < c → c ≤ c₀ → C₀ ≤ C → (∀ j, Cj₀ j ≤ Cj j) →
      ∀ F : HS.PrefixFamily p b, hstar ≤ F.bar → ∀ (nn v i : ℕ)
        (u : Rep (G n) ((F.levels nn).S.side i v)) (w : Rep (G n) ((F.levels nn).S.side (i + 1) v)),
        Coarse F nn v i u w →
        ∀ (L : ℕ+) (hL : L = (F.levels nn).S.side i v) (k : ℝ),
          IsAdmissible c C Cj u.beta (repEnergyAt u hL k)

/-- **TW. Wilson's energy is admissible** ("Wilson's energy is admissible with E = 0";
sections/02-construction.tex:73; the field `Construction.wilson`): there are constants such that for every
smaller rate, larger constants, every side and every `β ≥ 3`, Wilson's energy has admissible data with every
`E_X = 0` whose `W` is Wilson's action on that torus. The statement does not bound `c_W`. Wilson's energy is
admissible only with `c ≤ 1/2`, so a proof produces `c_W ≤ 1/2`; neither the
assembly nor any other statement uses that bound. -/
def TW.Stmt (n : ℕ) : Prop :=
  ∃ (cW CW : ℝ) (CjW : ℕ → ℝ), 0 < cW ∧
    ∀ (c C : ℝ) (Cj : ℕ → ℝ), 0 < c → c ≤ cW → CW ≤ C → (∀ j, CjW j ≤ Cj j) →
    ∀ (L : ℕ+) (β : ℝ), 3 ≤ β →
      ∃ d : AdmissibleData (n + 2) c C Cj L β (wilsonEnergy L β),
        (∀ X, d.E X = 0) ∧ ∀ U : Field (Torus L) (SU (n + 2)), d.W.onTorus U = wilsonAction U

end Bridge
