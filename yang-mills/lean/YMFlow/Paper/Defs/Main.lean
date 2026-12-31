module

public import YMFlow.Paper.Defs.Coupling
public import YMFlow.Defs.Correlation
public import YMFlow.Statements.TheoremA

/-!
# The main theorems as predicates of the shared exit data, and the joint statement `CoreMain`

The paper, sections/01-results.tex:25-31 (Theorem t.xi), 108-114 (t.maxwellflow), 144-151 (t.flow),
155-162 (c.clock), 176-182 (t.typical), 194-200 (t.cubeenergy), 211-218 (t.expansion), 142 (the
convergence of `σ_m`, `c_m`, `c'_m`), and Corollary c.exit (04-energy.tex:269-278, with (e.hM) 04:320
and Step 2, 04:307); the joint statement J: "There are δ > 0,
j ∈ ℕ and β̄ such that, with L₁ = L₀bʲ, M = M(δ, β) given by bᴹ ≤ R_e < bᴹ⁺¹, and n = n(β) the least
n with h₀ ≥ Φ(β), there is one block of constants … such that for all β ≥ β̄: (0) n ≤ M + j; (A) holds
for every limit along sides L₁bᴹ; (B)–(F) and c.clock hold for every allowed L = bⁿL′ and every
history βs with βs 0 = β given by K.step."

Each part is a predicate of a construction `K` and the exit data `δ`, `j`, `β̄`, and is meant to be
stated alone. So each part asserts `ExitSetting` (without it the levels or the histories could be
empty), and the conditions under which the objects it reads are the paper's:
* `ObservedUpTo` wherever `cgm`, `ā`, `cgm_{*,m}`, `cgm^D_{m,R}` or `H_m⁻¹` is read: the law of every
  `U_m`, `m ≤ M`, is a law of the subsection s.hs (`IsHSLaw`), and the transition energies `τ_{0,m}`
  are regular with laws `μ^{(0)}_V` of the subsection (`Flow.TransRegular`), so that `cgm_m` is the
  paper's minimum (Paper/Defs/HS.lean). The paper proves both (02:162, 02:186, 02:219, p.exactstep);
* `IsNormalising` wherever `g_m` is read (t.flow, c.clock, t.expansion): `c_m`, `c'_m` are the numbers
  of 01:138-142, for which `g_m` is the paper's coupling, and
  `CouplingDomain`: `0 < σ_m`, `0 < cgm_{*,m} < ⊤` and `1/g_m > 0`;
* `KmDomain` (Lemma l.km) wherever `K_m^{Λ_m}`, `σ_m` or the covariance `C_m` of the linear model is
  read: directly in t.typical, through `IsNormalising` in t.flow, c.clock and t.expansion;

* `3 ≤ ā_m` wherever a logarithm or power of `ā_m` is taken (01:178, "In the setting of
  Theorem~\ref{t.maxwellflow}"), and measurability of the event of t.typical.
The definedness of `U_m` for `m ≤ M` (01:110, "Then the observations up to this scale are defined") is
the witness `hdef`. Corollary c.exit, which the paper proves for the same exit data and which the
proofs of the theorems use, is the predicate `ExitAt C β_** δ j β̄` of its constant `C` and the floor
`β_**` (c.exit's own node is `∃ C > 0, ∀ β_**, ∃ δ j β̄, ExitAt C β_** δ j β̄`, 04:269-273). The
constants of each part (`c`, `C`, `θ`, `C(D)`, …) are existential inside it, chosen before `β`, the side
and the history; the existential quantifiers of different parts commute, so their
order relative to `δ` does not matter. `CoreMain K` asserts the existence of exit data with all parts;
the normalising sequences `c_m`, `c'_m` of the coupling are shared by t.flow, c.clock and t.expansion.

Theorem A. `TheoremAAt K δ j β̄` is the body of the Core's `CoreTheoremA` (Statements/TheoremA.lean)
for given `δ`, `j`, `β̄`, with `M` given by `IsExitLevel` (`∀ M` with the defining property; existence
is in `ExitSetting`). `coreMain_coreTheoremA` shows that `CoreMain` for all constructions with
`ε = 1/4` implies `CoreTheoremA`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Construction

variable (K : Construction N ε)

/-- **Corollary c.exit** (04:269-278) for its constant `C`, the floor `β_**` and the exit data `δ`, `j`,
`β̄`, with the bounds of its proof which the main theorems use ((e.hM) 04:318-321 and `β_M ≤ 2h_M`,
Step 2, 04:307): the setting holds, `C > 0`, and for every `β ≥ β̄`, the exit
level `M`, every allowed side and every history, with `h_M = β_* + κ(n - M) log b`:
`κ log(1/δ) ≤ h_M < κ log(1/δ) + 2κ log b`; `h_M/2 ≤ β_M ≤ 2h_M`; the floor `β_M ≥ β_{**}` (04:273,
"such that $\beta_M\ge\beta_{**}$"); the field `U_m` is defined for every `m ≤ M + β_M/C` (04:273);
and at these `m`, for the numbers `a_{m,h}` of every perturbative flow with `q ≥ 2` (p.perturbative;
they are determined by it, 03:87), `y_m > 0` (04:258, "$\beta_m/2\le y_m\le2\beta_m$"; so that `log y_m`
and `C/y_m` are the paper's) and (e.clock) `|Φ(y_m) - Φ(β) + mκ log b| ≤ C/y_m` (04:274-277,
`Φ = exitPhi`).
The constant `C` and the floor are parameters, so that c.exit as printed, "There is~$C$ …
such that for every~$\beta_{**}$ there are … $\delta$, $L_1$ and~$\bar\beta$" (04:271), is the node
`∃ C, 0 < C ∧ ∀ β_**, ∃ δ j β̄, ExitAt C β_** δ j β̄`, with `C` before `β_**` (04:364-366 uses that `C`
does not depend on `δ`), and the joint statement `CoreMain` asserts `∃ C β_**, ExitAt C β_** δ j β̄`
for its shared exit data (there the floor adds nothing to `β_M ≥ h_M/2 ≥ ½ κ log(1/δ)`). -/
def ExitAt (C βss δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ 0 < C ∧
  ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M →
      (kappa N * Real.log (1 / δ) ≤ hseq N K.b K.βstar F.n M ∧
        hseq N K.b K.βstar F.n M < kappa N * Real.log (1 / δ) + 2 * kappa N * Real.log K.b) ∧
      hseq N K.b K.βstar F.n M / 2 ≤ F.βs M ∧ F.βs M ≤ 2 * hseq N K.b K.βstar F.n M ∧
      βss ≤ F.βs M ∧
      (∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C → F.Def m) ∧
      ∀ (q : ℕ) (c' : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c' Cj),
        2 ≤ q → IsPerturbativeFlow K q a W → ∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C →
          0 < F.ySeq a m ∧
          |exitPhi N (F.ySeq a m) - (exitPhi N β - m * kappa N * Real.log K.b)| ≤ C / F.ySeq a m

/-- **Theorem t.xi** (01:25-31) for the exit data: the setting holds, and there is `c > 0` such that for
every `β ≥ β̄`, the exit level `M` and every infinite-volume limit along the sides `L₁ ℓ_M`,
`ξ(β) ≥ c β^{-51/121} exp(12π²β/(11N²))`. -/
def TheoremAAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideA j M) μ →
      ENNReal.ofReal (c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)) ≤
        correlationLength μ

/-- The conditions under which the coarse-grained objects of the levels `0, …, M` are the paper's
(01:72-79, 02:110, 02:162-169, 02:200-219), for levels which are defined (`hdef`; 01:110, "Then the
observations up to this scale are defined"): the law `μ_m` of `U_m` is a law of the subsection s.hs
(`IsHSLaw`: the paper's `𝔡(μ_m)`, `H_m` and least energies), and for `0 < m` the transition energy
`τ_{0,m}` is regular with conditional laws `μ^{(0)}_V` of the subsection (`Flow.TransRegular`), so that
`cgm_m` is the paper's minimum. The paper proves both (02:162, 02:186, 02:219; `H_m` is smooth). -/
def ObservedUpTo (F : Flow K) (M : ℕ) (hdef : ∀ m, m ≤ M → F.Def m) : Prop :=
  ∀ m (hM : m ≤ M), IsHSLaw (F.law m (hdef m hM)) ∧ ∀ h : 0 < m, F.TransRegular 0 m (hdef m hM) h

/-- The domain of the coupling `g_m` (e.gm) at the levels `0, …, M` (01:133-136): `0 < σ_m`,
`0 < cgm_{*,m} < ⊤` (so `cgm_{*,m}` is a positive real) and `1/g_m > 0`. The paper proves all three
(01:126; 01:124 with l.hs; 05:158, "$\beta_m/2\le g_m^{-1}\le2\beta_m$ for $m\le M$"). -/
def CouplingDomain (F : Flow K) (M : ℕ) (hdef : ∀ m, m ≤ M → F.Def m) (cs cs' : ℕ → ℝ) : Prop :=
  ∀ m (hM : m ≤ M), 0 < K.sigma m ∧ 0 < F.cgmStar m (hdef m hM) ∧ F.cgmStar m (hdef m hM) < ⊤ ∧
    0 < F.gInv cs cs' m (hdef m hM)

/-- **Theorem t.maxwellflow** (01:108-114): the setting holds, and there are `c > 0` and `C > 0` such that
for every `β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations up to the
scale `ℓ_M` are defined (`hdef`, with `ObservedUpTo`), `ā_0 = β`, `ā` decreases to `ā_M ∈ [3, C]`, and
for every `m < M`
`|ā_{m+1} - ā_m + κ log b + (51/121) κ² log b / ā_m| ≤ C(ā_m^{-2} + e^{-cm})`. -/
def MaxwellFlowAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ F.abar 0 (hdef 0 (Nat.zero_le M)) = β ∧
      3 ≤ F.abar M (hdef M le_rfl) ∧ F.abar M (hdef M le_rfl) ≤ C ∧
      ∀ m (hm : m < M),
        F.abar (m + 1) (hdef (m + 1) hm) < F.abar m (hdef m hm.le) ∧
        |F.abar (m + 1) (hdef (m + 1) hm) - F.abar m (hdef m hm.le) + kappa N * Real.log K.b +
            51 / 121 * kappa N ^ 2 * Real.log K.b / F.abar m (hdef m hm.le)| ≤
          C * (F.abar m (hdef m hm.le) ^ (-2 : ℤ) + Real.exp (-(c * m)))

/-- **Theorem t.flow** (01:144-151) for the normalising sequences `c_m`, `c'_m`: the setting holds, `c_m`,
`c'_m` are the normalising numbers (`IsNormalising`, 01:138-142), and there is `C > 0` such that for every
`β ≥ β̄`, the exit level `M`, every allowed side and every history,
the observations up to `ℓ_M` are defined (`ObservedUpTo`), the couplings `g_m`, `m ≤ M`, are defined
(`CouplingDomain`), `|g_0⁻¹ - β| ≤ Cβ^{-2}` and for every `m < M`
`|g_{m+1}⁻¹ - g_m⁻¹ + κ log b + (51/121) κ² log b g_m| ≤ C g_m²`. -/
def FlowAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      |F.gInv cs cs' 0 (hdef 0 (Nat.zero_le M)) - β| ≤ C * β ^ (-2 : ℤ) ∧
      ∀ m (hm : m < M),
        |F.gInv cs cs' (m + 1) (hdef (m + 1) hm) - F.gInv cs cs' m (hdef m hm.le) +
            kappa N * Real.log K.b + 51 / 121 * kappa N ^ 2 * Real.log K.b * F.gm cs cs' m (hdef m hm.le)| ≤
          C * F.gm cs cs' m (hdef m hm.le) ^ 2

/-- **Corollary c.clock** (01:155-162): the setting holds, `c_m`, `c'_m` are the normalising numbers
(`IsNormalising`), and there is `C > 0`, and there are positive numbers `g₋ ≤ g₊`, such that for every
`β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations and the couplings
up to `ℓ_M` are defined, for every `m ≤ M`
`|1/(κ g_m) - (51/121) log(1/g_m) - log(R_e/(δ ℓ_m))| ≤ C g_m`, and `g₋ ≤ g_M ≤ g₊`. -/
def ClockAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∃ C gl gu : ℝ, 0 < C ∧ 0 < gl ∧ gl ≤ gu ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      (∀ m (hM : m ≤ M),
        |1 / (kappa N * F.gm cs cs' m (hdef m hM)) - 51 / 121 * Real.log (1 / F.gm cs cs' m (hdef m hM)) -
            Real.log (exitRadius N δ β / (δ * (K.b : ℝ) ^ m))| ≤ C * F.gm cs cs' m (hdef m hM)) ∧
      gl ≤ F.gm cs cs' M (hdef M le_rfl) ∧ F.gm cs cs' M (hdef M le_rfl) ≤ gu

/-- **Theorem t.typical** (01:176-182): the setting holds, `K_m` is in the domain of the linear model
(`KmDomain`, so that `K_m^{Λ_m}` is the paper's periodic kernel), and there is `c > 0` (depending only on
`N`), and for every `D ≥ 1` there is `C > 0`, such that for every `β ≥ β̄`, the exit level `M`, every
allowed side and every history, the observations up to `ℓ_M` are defined, `ā_m ≥ 3` for `m ≤ M` (the
setting of t.maxwellflow, 01:178), and for `0 ≤ m ≤ M` and every cube `Y = [a, a + s]⁴` of side
`s ≤ min{ā_m^D, L/ℓ_m - 1}` in the torus of `U_m`, the event below is measurable and
`P_m[‖[ā_m⁻¹ cgm_m(U_m) - K_m[U_m]]_Y‖ > C log ā_m/√ā_m] ≤ C exp(-c (log ā_m)²)`, `[·]_Y` the
restriction to the links with both endpoints in `Y` (01:174), the internal links of the cube (13:6),
`internalLinks (torusCube a s)`; for `s = L/ℓ_m - 1` the cube is the whole torus and every link
counts. -/
def TypicalAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.KmDomain ∧
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ (∀ m (hM : m ≤ M), 3 ≤ F.abar m (hdef m hM)) ∧
      ∀ m (hM : m ≤ M) (a : Pt (Torus (F.side m))) (s : ℕ),
        (s : ℝ) ≤ F.abar m (hdef m hM) ^ D → s + 1 ≤ ((F.side m : ℕ+) : ℕ) →
        MeasurableSet {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ∧
        F.law m (hdef m hM) {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ≤
          ENNReal.ofReal (C * Real.exp (-(c * Real.log (F.abar m (hdef m hM)) ^ 2)))

/-- **Theorem t.cubeenergy** (01:194-200): the setting holds, and there are `θ, c, C > 0` such that for
every `β ≥ β̄`, the exit level `M`, every allowed side and every history, the observations up to `ℓ_M` are
defined, and for every `0 ≤ m ≤ M`: `ā_m ≥ 3` (the setting of t.maxwellflow), `2 ≤ ā_m^θ < ½(L/ℓ_m - 1)`,
and for every integer `2 ≤ R ≤ ā_m^θ` (so `2R + 1 < L/ℓ_m`, the domain of `cgm^D_{m,R}`, 01:186) the
least energies are finite and positive and `cR^{-8} ≤ cgm^D_{m,R}/cgm_{*,m} - 1 ≤ CR^{-8}`. -/
def CubeEnergyAt (δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧
  ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
    ∀ F : Flow K, F.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧
      ∀ m (hM : m ≤ M),
        3 ≤ F.abar m (hdef m hM) ∧
        2 ≤ F.abar m (hdef m hM) ^ θ ∧
        F.abar m (hdef m hM) ^ θ < (1 / 2) * (((F.side m : ℕ+) : ℕ) - 1 : ℝ) ∧
        ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ F.abar m (hdef m hM) ^ θ →
          0 < F.cgmStar m (hdef m hM) ∧ F.cgmStar m (hdef m hM) < ⊤ ∧ F.cgmDir m (hdef m hM) R < ⊤ ∧
          c * (R : ℝ) ^ (-8 : ℤ) ≤
            (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ∧
          (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ≤
            C * (R : ℝ) ^ (-8 : ℤ)

/-- **Theorem t.expansion** (01:211-218) for the normalising sequences: the setting holds, `c_m`, `c'_m`
are the normalising numbers (`IsNormalising`, which contains `KmDomain`, so that `quadCov` is read in its
domain), and for every `q`
and all smooth gauge invariant local functions `F`, `F'` (on the finite sets `X`, `X'`) there are
numbers `v_{m,0..q}`, which do not depend on `β` and `L` and converge, with `v_{m,0}` the covariance of
the quadratic parts in the linear model with coefficient one, and `C > 0` such that for every `β ≥ β̄`,
the exit level `M`, every allowed side and every history, the observations and the couplings up to
`ℓ_M` are defined, and for `m ≤ M` the vector field `H_m⁻¹∂F'` exists (Lemma l.hs; unique almost
everywhere) and every such vector field `𝖷` satisfies
`|g_m^{-2} E_m⟨∂F, 𝖷⟩ - Σ_{i≤q} v_{m,i} g_m^i| ≤ C g_m^{q+1}`. -/
def ExpansionAt (δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSetting δ j βbar ∧ K.IsNormalising δ j cs cs' ∧
  ∀ (q : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    DependsOn F' (X' : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X' → GaugeInv F' →
    ∃ v : ℕ → ℕ → ℝ,
      (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => v m i) Filter.atTop (nhds lim)) ∧
      (∀ m, v m 0 = K.quadCov m F F' X X') ∧
      ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevel δ β M →
        ∀ Fl : Flow K, Fl.IsExitFlow j β M → ∃ hdef : ∀ m, m ≤ M → Fl.Def m,
          K.ObservedUpTo Fl M hdef ∧ K.CouplingDomain Fl M hdef cs cs' ∧
          ∀ m (hM : m ≤ M),
            (∃ Xs : Field (Torus (Fl.side m)) (SU N) → Field (Torus (Fl.side m)) (Lie N),
              IsHSInverse (Fl.law m (hdef m hM)) (gradField (torusObs (Fl.side m) F')) Xs) ∧
            ∀ Xs : Field (Torus (Fl.side m)) (SU N) → Field (Torus (Fl.side m)) (Lie N),
              IsHSInverse (Fl.law m (hdef m hM)) (gradField (torusObs (Fl.side m) F')) Xs →
              |Fl.gm cs cs' m (hdef m hM) ^ (-2 : ℤ) *
                  meanGradPair (Fl.law m (hdef m hM)) (torusObs (Fl.side m) F) Xs -
                ∑ i ∈ Finset.range (q + 1), v m i * Fl.gm cs cs' m (hdef m hM) ^ i| ≤
                C * Fl.gm cs cs' m (hdef m hM) ^ (q + 1)

end Construction

/-- **The joint main statement** `J`: there are exit data `δ`, `j`, `β̄` with
`ExitSetting` (clause (0): `n ≤ M + j`, and the conditions which make the histories exist) such that
Corollary c.exit (`ExitAt`, for some constant `C` and floor `β_**`), Theorems A–F and Corollary c.clock
hold for them, B–F and c.clock for the same normalising sequences `c_m`, `c'_m` of Section 1
(01:138-142; each of t.flow, c.clock and t.expansion asserts `IsNormalising`), which converge together
with `σ_m` (01:142). -/
def CoreMain (K : Construction N ε) : Prop :=
  ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitSetting δ j βbar ∧ (∃ C βss : ℝ, K.ExitAt C βss δ j βbar) ∧
    K.TheoremAAt δ j βbar ∧ K.MaxwellFlowAt δ j βbar ∧
    (∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧
      K.FlowAt δ j βbar cs cs' ∧ K.ClockAt δ j βbar cs cs' ∧ K.ExpansionAt δ j βbar cs cs') ∧
    K.TypicalAt δ j βbar ∧ K.CubeEnergyAt δ j βbar

/-- The Core's Theorem A is the first part of the joint statement: `CoreMain` for every construction
with `ε = 1/4` implies `CoreTheoremA`. -/
theorem coreMain_coreTheoremA (h : ∀ (N : ℕ) (K : Construction N (1 / 4)), CoreMain K) :
    CoreTheoremA := by
  intro N K
  obtain ⟨δ, j, βbar, ⟨hδ, -, hset⟩, -, ⟨-, c, hc, hA⟩, -⟩ := h N K
  refine ⟨δ, hδ, j, c, hc, βbar, fun β hβ => ?_⟩
  obtain ⟨M, hM, -⟩ := hset β hβ
  exact ⟨M, hM.1, hM.2, fun μ hμ => hA β hβ M hM μ hμ⟩

end YMFlow
