module

public import YMFlow.Paper.Defs.Main
public import YMFlow.Paper.Defs.S10
public import YMFlow.Paper.Defs.S12

/-!
# M2 `Statements/Common`: the target of M2 and the definitions shared by the statement files

`YMFlow.M2.Target`, together with
the definitions
which two statement files share. A `module` with exposed declarations.
Changes against the earlier form of the target:
* `SharedCovExp` asserts its domain: `KmDomain` and the smooth gauge invariant functions of the finite sets
  `X`, `X'` (M2-LATE 1);
* `SigmaForm`, `NormalisingForm` read the plaquette with its own support `plaqSupport` (M2-LATE 1);
* `CovExpForm` adds the uniqueness of the shared coefficients in their common orders (M2-LATE 1, "overlap
  uniqueness of v̄ by fixed m, β → ∞ with actual histories");
* `PertFlow.nonempty_of` keeps `Cj` and `W` (M2-LATE 1);
* shared definitions: `formPullK` (P1 `ScalingAll.pullBy` = P2 `formPullK`), `ZPolyParity` (P7, read by
  P2 and P3), `onestepDerivZ`, `OnestepSummable`, `OnestepOfOrder` (P4, = P5 `FlowOnestepOfOrder`).

Features of these statements:
* `SharedCovExp` has no floor `β₁`: for every `C_x` one constant `C` for every exit data (05:8-10, 05:27,
  01:213-218; M2A7A finding 2); `SharedCovExp.isCovExpansionTh` concludes for every exit data;
* `DataOfOrderWith`, `OneStepDataWith`: the data of Section 9 with their constants as parameters, so that the
  statements of Section 9 put them before their existential (09:15-16, CONSTANTS rule 3; M2A4A finding 4);
  `dataOfOrder_iff`, `oneStepData_iff` recover the existential forms;
* `OnestepSummable` adds the summability of the integrated absolute terms (04:185; M2A4A finding 2);
* `root_of_nodes`: `hK`, `hF` (c.clock, t.expansion) without the premise `CouplingNumbersConverge`; the
  convergence comes from t.flow (01:138-142; M2A7A finding 7).

**How θ enters** (unchanged from M2SETUP). The printed number `51/121` occurs in the Core's `exitRadius`
and in the Paper's `exitPhi`, `sSeq'`, `IsNormalising`, `TheoremAAt`, `MaxwellFlowAt`,
`FlowAt`, `ClockAt`. Every definition which reads it, directly or through another, gets a copy
with a real parameter `θ` (suffix `Th`), with the body otherwise unchanged; at `θ = 51/121` each copy
*is* the original definition (`…Th_51` below). `IsCovExpansionTh` is now split at its constant
(`CovBoundTh`), so that x.covexp can fix the constant before the exit data (M2DA finding 3); the bridge
`isCovExpansionTh_51` still identifies it with `IsCovExpansion`.

**The flow** (M2DA finding 1). `M2.PertFlow K q` bundles one perturbative flow of order `q` with its
action bounds (the constants `c`, `C_j` of its type), its numbers, its actions and *named* limits
`W_{∞,h}`, `a_{∞,h}` (08:390-400: Lemma l.flowseries "is stated for the actions constructed in this
proof"). Proposition p.perturbative is `M2.PerturbativeForm K`: for every `q ≥ 1` such a bundle exists, and
for *any* two perturbative flows the numbers `a_{m,h}`, `1 ≤ h ≤ min q q'`, and the determined jets agree
(`M2.FlowUnique`). The number θ is derived from it (`M2.twoLoop_of_perturbative`: the flow with `q = 2`,
its limit `a_{∞,2}`, uniqueness across `q`, division by `-κ² log b`), so the root reads p.perturbative
itself.

**General data** (M2DA finding 2). `M2.DataOfOrder` is Definition d.order for the data of Section 9
(09:13-20: `q ≥ 0`, actions depending on the flow and the level); `RemaindersOfOrder` is its
special case (`M2.dataOfOrder_of_remainders`). `M2.OneStepData` adds the hypotheses of 09:13-20.

**Normalisation** (M2DA finding 3). `M2.SharedCovExp`, `M2.CovExpForm` (x.covexp: shared coefficients,
leading term, a constant fixed before the exit data), `M2.SigmaForm` (x.sigma) and `M2.NormalisingForm`
(x.normalising: every normalising pair is the pair of formulas (e.normalising), for all exit data).

**Modular root** (unchanged). Corollary c.exit fixes `C`, then for every floor `β_**` exit data
`δ, j, β̄` (04:269-273). The parts are stated for every exit data with the conclusions of c.exit above a
floor, so that Theorems D and E compose with them (`coreMain_of_M2`).
`root_of_nodes` composes the root from the revised forms of its nodes.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}
/-! ## θ-copies of the definitions which read `51/121` -/

/-- `R_e = δ β^{-θ} exp(12π²β/(11N²))`: the Core's `exitRadius` (Defs/Scales.lean, (e.Re) 01:38-41) with
`θ` in place of `51/121`. -/
def exitRadiusTh (N : ℕ) (θ δ β : ℝ) : ℝ :=
  δ * β ^ (-θ) * Real.exp (oneLoopExponent N β)

/-- `Φ(x) = x - θκ log x`: `exitPhi` (Paper/Defs/Exit.lean, 04:281) with `θ` in place of `51/121`. -/
def exitPhiTh (N : ℕ) (θ x : ℝ) : ℝ := x - θ * kappa N * Real.log x

/-- `n(β)`, the least `n` with `h₀ ≥ Φ(β)` (04:302), for `Φ = exitPhiTh N θ`. -/
def Construction.exitStepsTh (K : Construction N ε) (θ β : ℝ) : ℕ :=
  ⌈(exitPhiTh N θ β - K.βstar) / (kappa N * Real.log K.b)⌉₊

/-- `b^M ≤ R_e < b^{M+1}` (01:44) for `R_e = exitRadiusTh N θ δ β`. -/
def Construction.IsExitLevelTh (K : Construction N ε) (θ δ β : ℝ) (M : ℕ) : Prop :=
  (K.b : ℝ) ^ M ≤ exitRadiusTh N θ δ β ∧ exitRadiusTh N θ δ β < (K.b : ℝ) ^ (M + 1)

/-- `IsExitFlow` with `n = exitStepsTh θ β`. -/
def Flow.IsExitFlowTh {K : Construction N ε} (F : Flow K) (θ : ℝ) (j : ℕ) (β : ℝ) (M : ℕ) : Prop :=
  F.n = K.exitStepsTh θ β ∧ F.βs 0 = β ∧ F.IsAllowed j M

/-- `ExitSetting` (Paper/Defs/Exit.lean) for the exit level and number of steps of `θ`. -/
def Construction.ExitSettingTh (K : Construction N ε) (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  0 < δ ∧ 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ, K.IsExitLevelTh θ δ β M ∧
    M < K.exitStepsTh θ β ∧ K.exitStepsTh θ β ≤ M + j ∧
    hseq N K.b K.βstar (K.exitStepsTh θ β) 0 / 2 ≤ β ∧ β ≤ 2 * hseq N K.b K.βstar (K.exitStepsTh θ β) 0

/-- `s'_m = -Σ_{i<m} (a_{i,2} + θκ² log b)` (03:103-107). -/
def sSeq'Th (N b : ℕ) (θ : ℝ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  -∑ i ∈ Finset.range m, (a i 2 + θ * kappa N ^ 2 * Real.log b)

/-- `y_m = β_m + s_m + s'_m/β_m` ((e.ym) 04:253-258) with `s'_m` of `θ`. -/
def Flow.ySeqTh {K : Construction N ε} (F : Flow K) (θ : ℝ) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  F.βs m + sSeq N K.b a m + sSeq'Th N K.b θ a m / F.βs m

/-- `c'_m` of (e.normalising) (05:116-119; `normalisingC'`, Paper/Defs/Coupling.lean) with `s'_m` of `θ`. -/
def normalisingC'Th (N b : ℕ) (θ : ℝ) (a : ℕ → ℕ → ℝ) (vbar : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  sSeq'Th N b θ a m - 3 * vbar m 1 ^ 2 / (8 * vbar m 0 ^ 2) + vbar m 2 / (2 * vbar m 0)

namespace Construction

variable (K : Construction N ε)

/-- `ExitAt` (Paper/Defs/Main.lean, Corollary c.exit with (e.hM) and Step 2) for `θ`. -/
def ExitAtTh (θ C βss δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ 0 < C ∧
  ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M →
      (kappa N * Real.log (1 / δ) ≤ hseq N K.b K.βstar F.n M ∧
        hseq N K.b K.βstar F.n M < kappa N * Real.log (1 / δ) + 2 * kappa N * Real.log K.b) ∧
      hseq N K.b K.βstar F.n M / 2 ≤ F.βs M ∧ F.βs M ≤ 2 * hseq N K.b K.βstar F.n M ∧
      βss ≤ F.βs M ∧
      (∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C → F.Def m) ∧
      ∀ (q : ℕ) (c' : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c' Cj),
        2 ≤ q → IsPerturbativeFlow K q a W → ∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / C →
          0 < F.ySeqTh θ a m ∧
          |exitPhiTh N θ (F.ySeqTh θ a m) - (exitPhiTh N θ β - m * kappa N * Real.log K.b)| ≤
            C / F.ySeqTh θ a m

/-- `TheoremAAt` for `θ`: `ξ(β) ≥ c β^{-θ} exp(12π²β/(11N²))`. -/
def TheoremAAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧
  ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideA j M) μ →
      ENNReal.ofReal (c * β ^ (-θ) * Real.exp (oneLoopExponent N β)) ≤ correlationLength μ

/-- `MaxwellFlowAt` for `θ`. -/
def MaxwellFlowAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ F.abar 0 (hdef 0 (Nat.zero_le M)) = β ∧
      3 ≤ F.abar M (hdef M le_rfl) ∧ F.abar M (hdef M le_rfl) ≤ C ∧
      ∀ m (hm : m < M),
        F.abar (m + 1) (hdef (m + 1) hm) < F.abar m (hdef m hm.le) ∧
        |F.abar (m + 1) (hdef (m + 1) hm) - F.abar m (hdef m hm.le) + kappa N * Real.log K.b +
            θ * kappa N ^ 2 * Real.log K.b / F.abar m (hdef m hm.le)| ≤
          C * (F.abar m (hdef m hm.le) ^ (-2 : ℤ) + Real.exp (-(c * m)))

/-- `IsNormalising` (Paper/Defs/Coupling.lean, 01:138-141) for `θ`. -/
def IsNormalisingTh (θ δ : ℝ) (j : ℕ) (cs cs' : ℕ → ℝ) : Prop :=
  (∃ βbar : ℝ, K.ExitSettingTh θ δ j βbar) ∧ K.KmDomain ∧
  ∀ m : ℕ, ∃ C β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M → m ≤ M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hm : F.Def m,
      (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
      |F.gInv cs cs' m hm - (β - m * kappa N * Real.log K.b -
        θ * (m * kappa N ^ 2 * Real.log K.b) / β)| ≤ C * β ^ (-2 : ℤ)

/-- The bound of (e.covexp) (05:12-16) at the exit data of `θ`, with an explicit constant `C`: for every
`β ≥ β̄`, the exit level `M`, every allowed side, every history and every `m ≤ M`, `U_m` is defined, its law
is a probability measure, `F`, `F'` and `FF'` are integrable, and
`|β_m² cov_m[F,F'] - Σ_{i≤q} v̄_{m,i} β_m^{-i}| ≤ C β_m^{-q-1}`. It is the body of `IsCovExpansionTh`
after `∃ C`; x.covexp states it with `C` chosen before the exit data (05:27, "the constant does not depend
on the choice of β_** and δ"; M2DA finding 3). -/
def CovBoundTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) (F F' : Field ℤ (SU N) → ℝ) (q : ℕ)
    (vbar : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
      (IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) F) (Fl.law m hm) ∧
        Integrable (torusObs (Fl.side m) F') (Fl.law m hm) ∧
        Integrable (fun U => torusObs (Fl.side m) F U * torusObs (Fl.side m) F' U) (Fl.law m hm)) ∧
      |Fl.βs m ^ 2 * covM Fl m hm F F' - ∑ i ∈ Finset.range (q + 1), vbar m i * Fl.βs m ^ (-(i : ℤ))| ≤
        C * Fl.βs m ^ (-((q : ℤ) + 1))

/-- `IsCovExpansion` (Paper/Defs/Coupling.lean, (e.covexp) 05:12-16) for the exit data of `θ`, its bound
written through `CovBoundTh` (the same proposition; `isCovExpansionTh_51`). -/
def IsCovExpansionTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) (F F' : Field ℤ (SU N) → ℝ) (q : ℕ)
    (vbar : ℕ → ℕ → ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ IsLocalObs F ∧ IsLocalObs F' ∧
  (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => vbar m i) Filter.atTop (nhds lim)) ∧
  ∃ C : ℝ, K.CovBoundTh θ δ j βbar F F' q vbar C

/-- `FlowAt` for `θ`. -/
def FlowAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ K.IsNormalisingTh θ δ j cs cs' ∧
  ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      |F.gInv cs cs' 0 (hdef 0 (Nat.zero_le M)) - β| ≤ C * β ^ (-2 : ℤ) ∧
      ∀ m (hm : m < M),
        |F.gInv cs cs' (m + 1) (hdef (m + 1) hm) - F.gInv cs cs' m (hdef m hm.le) +
            kappa N * Real.log K.b + θ * kappa N ^ 2 * Real.log K.b * F.gm cs cs' m (hdef m hm.le)| ≤
          C * F.gm cs cs' m (hdef m hm.le) ^ 2

/-- `ClockAt` for `θ`. -/
def ClockAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ K.IsNormalisingTh θ δ j cs cs' ∧
  ∃ C gl gu : ℝ, 0 < C ∧ 0 < gl ∧ gl ≤ gu ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ K.CouplingDomain F M hdef cs cs' ∧
      (∀ m (hM : m ≤ M),
        |1 / (kappa N * F.gm cs cs' m (hdef m hM)) - θ * Real.log (1 / F.gm cs cs' m (hdef m hM)) -
            Real.log (exitRadiusTh N θ δ β / (δ * (K.b : ℝ) ^ m))| ≤ C * F.gm cs cs' m (hdef m hM)) ∧
      gl ≤ F.gm cs cs' M (hdef M le_rfl) ∧ F.gm cs cs' M (hdef M le_rfl) ≤ gu

/-- `ExpansionAt` for `θ`. -/
def ExpansionAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) (cs cs' : ℕ → ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ K.IsNormalisingTh θ δ j cs cs' ∧
  ∀ (q : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    DependsOn F' (X' : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X' → GaugeInv F' →
    ∃ v : ℕ → ℕ → ℝ,
      (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => v m i) Filter.atTop (nhds lim)) ∧
      (∀ m, v m 0 = K.quadCov m F F' X X') ∧
      ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
        ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → Fl.Def m,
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

/-! ## The number θ -/

/-- **The two-loop number of the construction** (03:98-101 with `θ` for `51/121`; Proposition 3.1(iv) and
03:87 for its meaning): a perturbative flow with `q ≥ 2` exists, and for every such flow (every `q ≥ 2`,
all constants `c'`, `C_j` of its local actions) `a_{m,2} → -θκ² log b`. Since `κ² log b > 0`, at most one
`θ` has the property (`IsTwoLoopNumber.unique`); M2 proves that one exists (p.perturbative: existence,
uniqueness of the numbers `a_{m,h}` and their independence of `q`, and the convergence of (iv)); M3 proves
that it is `51/121` (Proposition p.twoloop). -/
def IsTwoLoopNumber (θ : ℝ) : Prop :=
  (∃ (q : ℕ) (c' : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c' Cj),
    2 ≤ q ∧ IsPerturbativeFlow K q a W) ∧
  ∀ (q : ℕ) (c' : ℝ) (Cj : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c' Cj),
    2 ≤ q → IsPerturbativeFlow K q a W →
      Filter.Tendsto (fun m => a m 2) Filter.atTop (nhds (-(θ * kappa N ^ 2 * Real.log K.b)))

/-! ## The parts and the root -/

/-- Theorems A, B, C, F and Corollary 1.1 (c.clock) at the exit data `δ`, `j`, `β̄`, for `θ`, with one pair of
normalising sequences for C, c.clock and F (as in `CoreMain`). -/
def PartsTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.TheoremAAtTh θ δ j βbar ∧ K.MaxwellFlowAtTh θ δ j βbar ∧
  ∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧
    K.FlowAtTh θ δ j βbar cs cs' ∧ K.ClockAtTh θ δ j βbar cs cs' ∧ K.ExpansionAtTh θ δ j βbar cs cs'

/-- The modular target of M2 for `θ`: the constant `C` of Corollary c.exit, c.exit itself (for every floor
`β_**` there are exit data, 04:271), and a floor `β₁` above which the parts hold for *every* exit data with
the conclusions of c.exit. -/
def CoreM2Th (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∀ βss : ℝ, ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitAtTh θ C βss δ j βbar) ∧
    ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss → ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ),
      K.ExitAtTh θ C βss δ j βbar → K.PartsTh θ δ j βbar

end Construction
namespace M2

/-- **The root of M2** (`YMFlow.M2.Root.Stmt`, shape `N ε K` as in M1): a two-loop number exists, and for
every two-loop number `θ` the modular target holds. -/
def Root.Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∃ θ : ℝ, K.IsTwoLoopNumber θ) ∧ ∀ θ : ℝ, K.IsTwoLoopNumber θ → K.CoreM2Th θ

/-- The modular form in which M5 and M6 are to deliver Theorems D and E (the predicates at `51/121`):
for every constant `C > 0` of c.exit a floor above which the part holds at every exit data with the
conclusions of c.exit. -/
def ModularPart {N : ℕ} {ε : ℝ} (K : Construction N ε) (P : ℝ → ℕ → ℝ → Prop) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss → ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAt C βss δ j βbar → P δ j βbar

/-- The modular form of an M2 part at `θ`: for every constant `C > 0` of c.exit a floor `β₁` above which
the part holds at every exit data with the conclusions of c.exit for `θ`. -/
def ModularPartTh {N : ℕ} {ε : ℝ} (K : Construction N ε) (θ : ℝ) (P : ℝ → ℕ → ℝ → Prop) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss → ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAtTh θ C βss δ j βbar → P δ j βbar

/-! ## The perturbative flow (M2DA finding 1) -/

/-- **A perturbative flow of order `q` with its limits** (Proposition p.perturbative (i)-(iv),
03:74-88; the limits of (iv) named, Step 7 of its proof, 08:390-398; Lemma l.flowseries "is stated for the
actions `W_{m,h}` and `W_{∞,h}` constructed in this proof", 08:400). The constants `c`, `C_j` of part (i)
of d.admissible are fields: every action `W m h` and every limit `Winf h` has them (its type); the bound of
part (ii) for `K_m`, the exponential rates and the constants of (e.alllimits) are those of `isFlow` and
`isLimit`. The numbers `a m h` matter for `1 ≤ h ≤ q` only. Downstream statements quantify over every
`Fd : PertFlow K q` with constants chosen after `Fd` (they may depend on its bounds and rates; M2DA
finding 1: a universal bound depending on `N` and `q` alone is false, since a bump vanishing near the flat
field can be added to an action), and the composition uses one witness of p.perturbative for all of them. -/
structure PertFlow (K : Construction N ε) (q : ℕ) where
  /-- The rate `c` of part (i) of d.admissible for all the actions. -/
  c : ℝ
  /-- The constants `C_j` of part (i) of d.admissible for all the actions. -/
  Cj : ℕ → ℝ
  /-- The numbers `a_{m,h}`, `1 ≤ h ≤ q`. -/
  a : ℕ → ℕ → ℝ
  /-- The actions `W_{m,h}`, `0 ≤ h ≤ q`. -/
  W : ℕ → Fin (q + 1) → LocalAction N c Cj
  /-- The limit actions `W_{∞,h}` (of these only the derivatives at the flat field are determined). -/
  Winf : Fin (q + 1) → LocalAction N c Cj
  /-- The limits `a_{∞,h}`, `1 ≤ h ≤ q`. -/
  ainf : ℕ → ℝ
  /-- (i)-(iv) of p.perturbative. -/
  isFlow : IsPerturbativeFlow K q a W
  /-- The named limits, at an exponential rate (e.alllimits). -/
  isLimit : IsLimitActions a W Winf ainf

/-- **Uniqueness of the numbers and of the determined jets** (03:87, "The numbers $a_{m,h}$ are determined
by these properties and do not depend on~$q$. Of the actions $W_{m,h}$, only the derivatives at the flat
field which enter in~(iii) are determined"; Step 3 of the proof, 08:336-339), for *any* two perturbative
flows, of orders `q`, `q'` and with any constants: `a_{m,h} = a'_{m,h}` for `1 ≤ h ≤ min q q'` (the
numbers `a m 0` and `a m h`, `h > q`, are not constrained by `IsPerturbativeFlow`; M2DA finding 1), and
`D^l W_{m,h}(1) = D^l W'_{m,h}(1)` (M1 `coverForm`) for the pairs `(h, l)`, `l ≥ 1`, of weight
`l - 2 + 2h ≤ 2 min q q' + 1` (08:305; for `l = 1` both vanish). -/
def FlowUnique (K : Construction N ε) : Prop :=
  ∀ (q q' : ℕ) (c c' : ℝ) (Cj Cj' : ℕ → ℝ) (a a' : ℕ → ℕ → ℝ)
    (W : ℕ → Fin (q + 1) → LocalAction N c Cj) (W' : ℕ → Fin (q' + 1) → LocalAction N c' Cj'),
    IsPerturbativeFlow K q a W → IsPerturbativeFlow K q' a' W' →
      (∀ m h, 1 ≤ h → h ≤ min q q' → a m h = a' m h) ∧
      ∀ m (h : ℕ) (hq : h < q + 1) (hq' : h < q' + 1) (l : ℕ) (hl : 1 ≤ l),
        l + 2 * h ≤ 2 * min q q' + 3 →
          coverForm (W m ⟨h, hq⟩).a l hl = coverForm (W' m ⟨h, hq'⟩).a l hl

/-- **The form of Proposition p.perturbative** (`YMFlow.M2.Perturbative.Stmt` unfolds to it): for every
`q ≥ 1` a perturbative flow with named limits exists (existence with fixed action bounds and rates), and
the numbers and determined jets of any two flows agree. -/
def PerturbativeForm (K : Construction N ε) : Prop :=
  (∀ q : ℕ, 1 ≤ q → Nonempty (PertFlow K q)) ∧ FlowUnique K

/-- The laws and transition energies up to every defined level are those of the subsection s.hs
(`ObservedUpTo`, Paper/Defs/Main.lean; 02:162, 02:186, 02:219): the clause of p.composed which Theorems
B, C, F and c.clock read (M2DA finding 6). -/
def ObservedAll (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (M : ℕ) (hdef : ∀ m, m ≤ M → F.Def m), K.ObservedUpTo F M hdef

/-! ## General data of Section 9 (M2DA finding 2) -/

/-- **Data of order `u`** (Definition d.order, 04:63-66) for the data of Section 9 (09:13-16, "Let $q\ge0$,
and let $W_0,\ldots,W_q$ be local actions, which may depend on the number of steps and on $L$, $\beta$
and~$m$"): actions `W F m hm h`, `0 ≤ h ≤ q`, for every `q ≥ 0` (the case `q = 0`, `W_0 = W̃_m`, of the
proof of l.start, 09:424, included), depending on the flow and the level, with common constants `c`, `C_j`
(their type); the functions `𝓡 = S̄_m - Σ_h β_m^{1-h} W_h` (Paper `Flow.remTerm`, which covers `q ≥ 0`) are
of order `u`: for all `D ≥ 1`, `ε₁ > 0` there is `C`, chosen before the flow and the level, with the
summability and smoothness of `RemaindersOfOrder` at the fields of the norm and `‖𝓡‖_D ≤ C β_m^{-u+ε₁}`.
`RemaindersOfOrder` (`q ≥ 1`, actions indexed by `m`) is the special case
(`dataOfOrder_of_remainders`). -/
def DataOfOrder (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      (∀ i, SmoothSlicesAt 3 (F.remTerm m hm q (W F m hm) i) A) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        Summable fun i => |dirDeriv (F.remTerm m hm q (W F m hm) i) A es Xs|) ∧
    F.remNormD m hm q (W F m hm) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- **The data of Section 9** (09:13-20): data of order `u ≥ 1/2` whose form `K = D²W_0(1)` has the bounds
of part (ii) of d.admissible with one constant for all flows and levels. The interface of l.gaussaverage,
l.byparts, l.hsequation, l.polynomials, l.onevent and p.comparison. -/
def OneStepData (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) (u : ℝ) : Prop :=
  1 / 2 ≤ u ∧ (∃ C : ℝ, 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    SecondDerivBounds (W F m hm 0).toLocalTerms C) ∧ DataOfOrder K q W u

/-- **Data of order `u` with named constants**: the body
of `DataOfOrder` with the constants of Definition d.order given as a function `CR D ε₁` of `D` and `ε₁`
instead of `∃ C`. The constants of Section 9 "depend only on `N`, on `q` and on the constants in Definition
d.order for the functions `𝓡`" (09:15-16), so the statements of Section 9 quantify `CR` before their own
constants and take the data afterwards (`DataOfOrder K q W u ↔ ∃ CR, DataOfOrderWith K q W u CR`,
`dataOfOrder_iff`). -/
def DataOfOrderWith (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) (u : ℝ)
    (CR : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      (∀ i, SmoothSlicesAt 3 (F.remTerm m hm q (W F m hm) i) A) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        Summable fun i => |dirDeriv (F.remTerm m hm q (W F m hm) i) A es Xs|) ∧
    F.remNormD m hm q (W F m hm) D ≤ ENNReal.ofReal (CR D ε₁ * F.βs m ^ (-u + ε₁))

/-- **The data of Section 9 with named constants** (09:13-20):
  `u ≥ 1/2`, the bounds of part (ii) of d.admissible for `K = D²W_0(1)` with the constant `CW`, and data
of order `u` with the constants `CR`. The interface of l.gaussaverage, l.byparts, l.hsequation, l.polynomials,
l.onevent and p.comparison: they quantify `c`, `C_j`, `q`, `u`, `CW`, `CR` before their constants and the
actions `W` after them (`OneStepData K q W u ↔ ∃ CW CR, OneStepDataWith K q W u CW CR`, `oneStepData_iff`). -/
def OneStepDataWith (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) (u CW : ℝ)
    (CR : ℝ → ℝ → ℝ) : Prop :=
  1 / 2 ≤ u ∧ 0 < CW ∧ (∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    SecondDerivBounds (W F m hm 0).toLocalTerms CW) ∧ DataOfOrderWith K q W u CR

/-! ## Definitions shared by two statement files -/

/-- **`J^*F : (B_1,…,B_l) ↦ F(JB_1,…,JB_l)`** for a kernel `J` from coarse to fine links (06:450,
"$J_{m,j}^*F(B_1,\ldots,B_l)\coloneqq F(J_{m,j}B_1,\ldots,J_{m,j}B_l)$"; 08:194): the coefficients
`Σ_{e} (Π_s J(e_s, f_s)) F(e)`; M1 `Form.pullJ p m j F` is `formPullK (Jmulti p m j) F`. A `tsum`; the
paper's form where the series converges absolutely, which l.scaling (`ScalingAll.AbsConv`) and l.graphs (iii)
assert. One definition for P1 (`ScalingAll.pullBy`) and P2 (`formPullK`), which had the same body. -/
def formPullK (J : Kern) {l : ℕ} (F : Form N l) : Form N l := fun fs =>
  ∑' es : Fin l → Link ℤ, (∏ s, J (es s) (fs s)) • F es

/-- **Parity of a polynomial** (12:13, "It has the \emph{parity of}~$j$ if $P^{(l)}=0$ whenever $l-j$ is
odd"): the kernel of degree `l` of `P` vanishes whenever `l + j` is odd (`l - j` odd for `l, j ∈ ℕ`). One
predicate for x.formalz (P2), l.localcoeff (P3) and l.treepoly (P7). -/
def ZPolyParity (P : ZPoly N) (j : ℕ) : Prop := ∀ l : ℕ, Odd (l + j) → P l = 0

section Onestep

variable {K : Construction N ε}

/-- **The derivatives of the function (e.onestep)** (04:180-183) of order `l ≥ 1` on `ℤ⁴`, for a flow's
remainders of order `q` (the actions `W m h`, the numbers `a m h`):
`B ↦ 𝓡_{m+1}((β_{m+1}/β_m)^{1/2}B) - E[𝓡_m(J_mB+Z_m)] + (λ_m/2)⟨B,K_{m+1}B⟩`, "only the derivatives of
order at least one are used, and the expectation is taken of these derivatives" (04:185). The first term has
the derivative `(β_{m+1}/β_m)^{l/2}` times the termwise derivative of `𝓡_{m+1}` (`Flow.remTerm` at `m+1`) at
the rescaled field; the second is `remGaussTerm` with `J_m = Jseq`, the Gaussian field `Z_m`
realised by `(P, Z)`; the third is `quadDeriv` of `K_{m+1} = Kseq` with `λ_m = Flow.lambdaSeq` (e.lambdam).
The same convention as S10 `onestepDeriv` (which is for `WeaklyLocal` actions) and `PsiDerivZ`. The paper's
derivatives under `OnestepSummable`. (P4 `onestepDerivZ` = P5 `flowOnestepDeriv`, the same body.) -/
def onestepDerivZ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (a : ℕ → ℕ → ℝ) (W : ℕ → Fin (q + 1) → LocalAction N c Cj) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  (F.βs (m + 1) / F.βs m) ^ ((l : ℝ) / 2) *
      ∑' i, dirDeriv (F.remTerm (m + 1) hm1 q (W (m + 1)) i)
        ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) es Xs -
    ∑' p : F.RemIdx m q × (Fin l → Link ℤ),
      remGaussTerm F m hm1.prev (W m) P Z (Jseq K.params m) B es Xs p.1 p.2 +
    F.lambdaSeq q a m / 2 * quadDeriv (Kseq K.params (m + 1)) B l es Xs

/-- The sums in `onestepDerivZ` are the paper's at `(B, e, X)`: the terms of `𝓡_{m+1}` have three continuous
derivatives along the slices at the rescaled field and their derivatives are absolutely summable; the rows of
`J_m` and `K_{m+1}` are absolutely summable against `B`; the terms of `𝓡_m` are `C³` along the slices at every
field `J_mB + Z(ω)`, their derivatives are integrable, and the double sum of `remGaussTerm` converges
absolutely (as S10 `PsiDerivSummable`); and the integrals of the absolute values of the summands are summable
("the expectation is taken of these derivatives", 04:185, is the expectation of
the sum; with this clause the sum of the expectations `remGaussTerm` is the expectation of the sum). (P4 `OnestepSummable`; P5's `FlowOnestepSummable` is the same
without the two smoothness clauses, which make the derivatives the paper's.) -/
def OnestepSummable (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ)
    (W : ℕ → Fin (q + 1) → LocalAction N c Cj) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : Prop :=
  (∀ i, SmoothSlicesAt 3 (F.remTerm (m + 1) hm1 q (W (m + 1)) i)
      ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B)) ∧
  (Summable fun i => |dirDeriv (F.remTerm (m + 1) hm1 q (W (m + 1)) i)
      ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) es Xs|) ∧
  (∀ e, Summable fun f => ‖Jseq K.params m e f • B f‖) ∧
  (∀ e, Summable fun f => (|Kseq K.params (m + 1) e f| + |Kseq K.params (m + 1) f e|) * ‖B f‖) ∧
  (∀ (i : F.RemIdx m q) (ω : Ω₀),
    SmoothSlicesAt 3 (F.remTerm m hm1.prev q (W m) i) ((Jseq K.params m).act B + Z ω)) ∧
  (∀ (i : F.RemIdx m q) (e' : Fin l → Link ℤ), Integrable (fun ω =>
      dirDeriv (F.remTerm m hm1.prev q (W m) i) ((Jseq K.params m).act B + Z ω) e' Xs) P) ∧
  (Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
    |remGaussTerm F m hm1.prev (W m) P Z (Jseq K.params m) B es Xs p.1 p.2|) ∧
  Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
    ∫ ω, |(∏ r, Jseq K.params m (p.2 r) (es r)) *
      dirDeriv (F.remTerm m hm1.prev q (W m) p.1) ((Jseq K.params m).act B + Z ω) p.2 Xs| ∂P

end Onestep

/-- **The functions (e.onestep) are of order `v`** (04:180-183 with d.order 04:63-66, "Let $u\ge0$ …
For functions of the fields at scale~$\ell_{m+1}$ we use the same words if this holds whenever $U_{m+1}$ is
defined"): `v ≥ 0`, and for all `D ≥ 1` and `ε₁ > 0` there is `C`, chosen before the flow, the level and the
realisation, such that whenever `U_{m+1}` is defined, for every realisation `(P, Z)` of the Gaussian field
`Z_m` (covariance `Γ_m = Gseq` on each component, M1 `IsCentredGaussianField`, which makes `P` a
probability measure), the sums of the derivatives are the paper's at the fields of the norm, and the norm
(e.norm) of (e.onestep), "taken with `β_m`" (04:66, 10:33), is at most `C β_m^{-v+ε₁}`. The size of a
derivative is its largest coefficient in the basis (`coordDerivMax`, 04:61). The conclusion of p.onestep
with `v = u + 1/2` and the second hypothesis of p.contraction (04:213-216). One definition for P4
(`OnestepOfOrder`) and P5 (`FlowOnestepOfOrder`): P4's sums with their smoothness clauses, P5's `0 ≤ v`
(d.order); P5's hypothesis `IsProbabilityMeasure P` is implied by `IsCentredGaussianField` and dropped. -/
def OnestepOfOrder (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (q : ℕ) (a : ℕ → ℕ → ℝ)
    (W : ℕ → Fin (q + 1) → LocalAction N c Cj) (v : ℝ) : Prop :=
  0 ≤ v ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsCentredGaussianField P Z (scalarCov (Gseq K.params m)) →
    (∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) →
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        OnestepSummable F m hm1 q W P Z B es Xs) ∧
    normDOf (fun _ B es => coordDerivMax fun Xs => onestepDerivZ F m hm1 q a W P Z B es Xs)
      (F.βs m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-v + ε₁))

/-! ## Covariances and the normalising numbers (M2DA finding 3) -/

/-- **Shared coefficients of (e.covexp)** (05:12-31): `v̄_{m,0}` is the covariance of the quadratic parts
((e.covleading) 05:17-21, `quadCov`), the coefficients `v̄_{m,i}`, `i ≤ q`, converge, and for every
constant `C_x > 0` of c.exit there is an error constant `C` such that the bound holds with `C` at every exit
data with the conclusions of c.exit, for every floor `β_**`: the coefficients and the constant are chosen
before `β_**` and `δ` (05:27, "the constant does not depend on the choice of $\beta_{**}$ and~$\delta$").
No floor `β₁`: Theorem F (t.expansion, 01:213-218) holds for every `q`,
`F`, `F'` at one exit data, whose floor `β_**` depends only on `N` (05:8-10), so a floor chosen after `q`,
`F`, `F'` cannot serve it; for bounded `β_m` the bound holds with a larger `C`. Its domain is asserted (M2-LATE 1, M2DA2 check 3): `K_m`
is in the domain of the linear model (`KmDomain`, read by `quadCov`), and `F`, `F'` are smooth gauge
invariant functions of the links of `X`, `X'` (05:10-12, "smooth gauge invariant functions of finitely many
links"), so that `quadCov m F F' X X'` reads their supports. -/
def SharedCovExp (K : Construction N ε) (θ : ℝ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ))
    (q : ℕ) (vbar : ℕ → ℕ → ℝ) : Prop :=
  (K.KmDomain ∧
    DependsOn F (X : Set (Link ℤ)) ∧ IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X ∧ GaugeInv F ∧
    DependsOn F' (X' : Set (Link ℤ)) ∧ IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X' ∧ GaugeInv F') ∧
  (∀ m, vbar m 0 = K.quadCov m F F' X X') ∧
  (∀ i, i ≤ q → ∃ lim : ℝ, Filter.Tendsto (fun m => vbar m i) Filter.atTop (nhds lim)) ∧
  ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, ∀ (βss δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAtTh θ Cx βss δ j βbar → K.CovBoundTh θ δ j βbar F F' q vbar C

/-- **The form of x.covexp** (05:12-31): `K_m` is in the domain of the linear model (`KmDomain`, read by
`quadCov`), and every pair of smooth gauge invariant functions of the finite sets `X`, `X'` has shared
coefficients for every order `q`. The node is `∀ θ, K.IsTwoLoopNumber θ → CovExpForm K θ`. -/
def CovExpForm (K : Construction N ε) (θ : ℝ) : Prop :=
  K.KmDomain ∧ (∀ (q : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    DependsOn F' (X' : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X' → GaugeInv F' →
      ∃ vbar : ℕ → ℕ → ℝ, SharedCovExp K θ F F' X X' q vbar) ∧
  ∀ (q q' : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ)) (vbar vbar' : ℕ → ℕ → ℝ),
    SharedCovExp K θ F F' X X' q vbar → SharedCovExp K θ F F' X X' q' vbar' →
      ∀ m i, i ≤ min q q' → vbar m i = vbar' m i

/-- **The support of the plaquette observable** `ρ(U(p))`, `p` the plaquette at the origin in the plane of
`e_1`, `e_2` (05:115, "for $F=F'=\rho(U(p))$"; M1 `plaqFn 0` reads the four links of `plaqJ 0`): the
finite set `X = X'` with which x.sigma, x.gy, x.normalising and Theorem C read the shared coefficients of the
plaquette (M2-LATE 1: the support is fixed, so that `X = ∅` with `v̄ = 0` is excluded). -/
def plaqSupport : Finset (Link ℤ) := Finset.univ.image (plaqJ 0).links

/-- **The form of x.sigma** (05:115-134; the rates of p.perturbative (iv), 03:85, the limits of p.coefficients,
03:98-101, and `s_m`, `s'_m` of 03:103-107): for a flow
with `q ≥ 2` and the shared coefficients of the plaquette `ρ(U(p))` to order two (support `plaqSupport`), `v̄_{m,0}` has positive
bounds independent of `m`, `σ_m = v̄_{m,0}^{1/2}` ((e.covleading) with (e.sigma)), the numbers `σ_m` and
`c_m`, `c'_m` of the formulas (e.normalising) (`normalisingC`, `normalisingC'Th` of the flow's numbers)
converge, and the first two coefficients of the flow approach their limits `-κ log b`, `-θκ² log b`
exponentially (so `s_m`, `s'_m` converge). The node is `∀ θ, K.IsTwoLoopNumber θ → SigmaForm K θ`. -/
def SigmaForm (K : Construction N ε) (θ : ℝ) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q), 2 ≤ q → ∀ vbar : ℕ → ℕ → ℝ,
    SharedCovExp K θ plaqRhoZ plaqRhoZ plaqSupport plaqSupport 2 vbar →
      (∃ v₀ V₀ : ℝ, 0 < v₀ ∧ ∀ m, v₀ ≤ vbar m 0 ∧ vbar m 0 ≤ V₀) ∧
      (∀ m, K.sigma m = Real.sqrt (vbar m 0)) ∧
      K.CouplingNumbersConverge (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) ∧
      ∃ r C : ℝ, 0 < r ∧ ∀ m : ℕ,
        |Fd.a m 1 + kappa N * Real.log K.b| ≤ C * Real.exp (-(r * m)) ∧
        |Fd.a m 2 + θ * kappa N ^ 2 * Real.log K.b| ≤ C * Real.exp (-(r * m))

/-- **The form of x.normalising** (01:138-142, "the only ones for which"; 05:178-190, with Theorem C,
(e.responsevalue) and Theorem B): above a floor, at every exit data with the conclusions of c.exit, every
normalising pair is the pair of formulas (e.normalising) for the numbers of any flow with `q ≥ 2` and the
shared coefficients of the plaquette; so the pair does not depend on the exit data, and c.clock and
t.expansion, stated for every normalising pair, read the sequences of Theorem C. The node is
`∀ θ, K.IsTwoLoopNumber θ → NormalisingForm K θ`. -/
def NormalisingForm (K : Construction N ε) (θ : ℝ) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K q), 2 ≤ q → ∀ vbar : ℕ → ℕ → ℝ,
    SharedCovExp K θ plaqRhoZ plaqRhoZ plaqSupport plaqSupport 2 vbar →
      ModularPartTh K θ fun δ j _ => ∀ cs cs' : ℕ → ℝ, K.IsNormalisingTh θ δ j cs cs' →
        cs = normalisingC N K.b Fd.a vbar ∧ cs' = normalisingC'Th N K.b θ Fd.a vbar

end M2
/-! ## Checks: θ is determined and exists; the joint form; the copies at `51/121` are the original definitions -/

namespace Construction

variable {K : Construction N ε}

/-- `κ² log b > 0` (`N ≥ 2`, `b ≥ 3`). -/
theorem kappaSqLog_pos (K : Construction N ε) : 0 < kappa N ^ 2 * Real.log K.b := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have hN : (0 : ℝ) < kappa N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast K.two_le_N
    unfold kappa
    positivity
  exact mul_pos (pow_pos hN 2) (Real.log_pos hb)

theorem IsTwoLoopNumber.unique {θ θ' : ℝ} (h : K.IsTwoLoopNumber θ) (h' : K.IsTwoLoopNumber θ') :
    θ = θ' := by
  obtain ⟨⟨q, c', Cj, a, W, hq, hF⟩, hlim⟩ := h
  have e := tendsto_nhds_unique (hlim q c' Cj a W hq hF) (h'.2 q c' Cj a W hq hF)
  have hk := K.kappaSqLog_pos
  have : θ * (kappa N ^ 2 * Real.log K.b) = θ' * (kappa N ^ 2 * Real.log K.b) := by linarith
  exact mul_right_cancel₀ hk.ne' this

/-- The joint form J of M2 (`CoreMain` without Theorems D and E) for `θ`. -/
def CoreJointTh (K : Construction N ε) (θ : ℝ) : Prop :=
  ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitSettingTh θ δ j βbar ∧
    (∃ C βss : ℝ, K.ExitAtTh θ C βss δ j βbar) ∧ K.PartsTh θ δ j βbar

/-- The modular target gives the joint form: take the floor `β₁` for `β_**`. -/
theorem CoreM2Th.joint {θ : ℝ} (h : K.CoreM2Th θ) : K.CoreJointTh θ := by
  obtain ⟨C, -, hexit, β₁, hparts⟩ := h
  obtain ⟨δ, j, βbar, hX⟩ := hexit β₁
  exact ⟨δ, j, βbar, hX.1, ⟨C, β₁, hX⟩, hparts β₁ le_rfl δ j βbar hX⟩

/-! ### At `θ = 51/121` every copy is the original definition -/

theorem _root_.YMFlow.exitRadiusTh_51 (δ β : ℝ) : exitRadiusTh N (51 / 121) δ β = exitRadius N δ β := by
  simp only [exitRadiusTh, exitRadius, neg_div]

theorem _root_.YMFlow.exitPhiTh_51 (x : ℝ) : exitPhiTh N (51 / 121) x = exitPhi N x := rfl

theorem exitStepsTh_51 (β : ℝ) : K.exitStepsTh (51 / 121) β = K.exitSteps β := rfl

theorem isExitLevelTh_51 (δ β : ℝ) (M : ℕ) : K.IsExitLevelTh (51 / 121) δ β M = K.IsExitLevel δ β M := by
  simp only [IsExitLevelTh, IsExitLevel, exitRadiusTh_51]

theorem _root_.YMFlow.Flow.isExitFlowTh_51 (F : Flow K) (j : ℕ) (β : ℝ) (M : ℕ) :
    F.IsExitFlowTh (51 / 121) j β M = F.IsExitFlow j β M := rfl

theorem _root_.YMFlow.Flow.ySeqTh_51 (F : Flow K) (a : ℕ → ℕ → ℝ) (m : ℕ) :
    F.ySeqTh (51 / 121) a m = F.ySeq a m := rfl

theorem exitSettingTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.ExitSettingTh (51 / 121) δ j βbar = K.ExitSetting δ j βbar := by
  simp only [ExitSettingTh, ExitSetting, isExitLevelTh_51, exitStepsTh_51]

theorem exitAtTh_51 (C βss δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.ExitAtTh (51 / 121) C βss δ j βbar = K.ExitAt C βss δ j βbar := by
  simp only [ExitAtTh, ExitAt, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51,
    Flow.ySeqTh_51, exitPhiTh_51]

theorem theoremAAtTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.TheoremAAtTh (51 / 121) δ j βbar = K.TheoremAAt δ j βbar := by
  simp only [TheoremAAtTh, TheoremAAt, exitSettingTh_51, isExitLevelTh_51, neg_div]

theorem maxwellFlowAtTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.MaxwellFlowAtTh (51 / 121) δ j βbar = K.MaxwellFlowAt δ j βbar := by
  simp only [MaxwellFlowAtTh, MaxwellFlowAt, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51]

theorem isNormalisingTh_51 (δ : ℝ) (j : ℕ) (cs cs' : ℕ → ℝ) :
    K.IsNormalisingTh (51 / 121) δ j cs cs' = K.IsNormalising δ j cs cs' := by
  simp only [IsNormalisingTh, IsNormalising, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51]

theorem _root_.YMFlow.normalisingC'Th_51 (b : ℕ) (a vbar : ℕ → ℕ → ℝ) (m : ℕ) :
    normalisingC'Th N b (51 / 121) a vbar m = normalisingC' N b a vbar m := rfl

theorem isCovExpansionTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) (F F' : Field ℤ (SU N) → ℝ) (q : ℕ)
    (vbar : ℕ → ℕ → ℝ) :
    K.IsCovExpansionTh (51 / 121) δ j βbar F F' q vbar = K.IsCovExpansion δ j βbar F F' q vbar := by
  simp only [IsCovExpansionTh, CovBoundTh, IsCovExpansion, exitSettingTh_51, isExitLevelTh_51,
    Flow.isExitFlowTh_51]

theorem partsTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.PartsTh (51 / 121) δ j βbar =
      (K.TheoremAAt δ j βbar ∧ K.MaxwellFlowAt δ j βbar ∧
        ∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧
          K.FlowAt δ j βbar cs cs' ∧ K.ClockAt δ j βbar cs cs' ∧ K.ExpansionAt δ j βbar cs cs') := by
  simp only [PartsTh, theoremAAtTh_51, maxwellFlowAtTh_51, FlowAtTh, FlowAt, ClockAtTh, ClockAt,
    ExpansionAtTh, ExpansionAt, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51,
    isNormalisingTh_51, exitRadiusTh_51]

end Construction

namespace M2

/-! ### The perturbative flow gives θ (M2DA finding 1: the proof of `hθ` from p.perturbative's form) -/

/-- The limits of (e.alllimits) are limits: `a_{m,i} → a_{∞,i}` for `1 ≤ i ≤ q`. -/
theorem tendsto_of_isLimitActions {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {a : ℕ → ℕ → ℝ}
    {W : ℕ → Fin (q + 1) → LocalAction N c Cj} {Winf : Fin (q + 1) → LocalAction N c Cj}
    {ainf : ℕ → ℝ} (h : IsLimitActions a W Winf ainf) {i : ℕ} (h1 : 1 ≤ i) (hq : i ≤ q) :
    Filter.Tendsto (fun m => a m i) Filter.atTop (nhds (ainf i)) := by
  obtain ⟨c', -, hc', -, ⟨C, hC⟩, -⟩ := h
  have hlin : Filter.Tendsto (fun m : ℕ => -(c' * (m : ℝ))) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hc' tendsto_natCast_atTop_atTop)
  have hexp : Filter.Tendsto (fun m : ℕ => C * Real.exp (-(c' * m))) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_exp_atBot.comp hlin).const_mul C
    simpa [Function.comp_def] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun m => by simpa only [Real.norm_eq_abs] using hC m i h1 hq) hexp

/-- Every perturbative flow is the flow of a `PertFlow` (its limits are those of part (iv)): statements
quantified over `Fd : PertFlow K q` cover every flow with `IsPerturbativeFlow`. The bundle keeps the
constants, the numbers and the actions (`W` up to the dependent equality of its type; M2-LATE 1). -/
theorem PertFlow.nonempty_of {K : Construction N ε} {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    {W : ℕ → Fin (q + 1) → LocalAction N c Cj} (hF : IsPerturbativeFlow K q a W) :
    ∃ Fd : PertFlow K q, Fd.c = c ∧ Fd.Cj = Cj ∧ Fd.a = a ∧ HEq Fd.W W := by
  obtain ⟨-, -, -, -, -, -, Winf, ainf, hL⟩ := id hF
  exact ⟨⟨c, Cj, a, W, Winf, ainf, hF, hL⟩, rfl, rfl, rfl, HEq.rfl⟩

/-- For a two-loop number `θ`, the limit `a_{∞,2}` of every flow of order `q ≥ 2` is `-θκ² log b`. -/
theorem _root_.YMFlow.Construction.IsTwoLoopNumber.ainf_eq {K : Construction N ε} {θ : ℝ}
    (h : K.IsTwoLoopNumber θ) {q : ℕ} (Fd : PertFlow K q) (hq : 2 ≤ q) :
    Fd.ainf 2 = -(θ * kappa N ^ 2 * Real.log K.b) :=
  tendsto_nhds_unique (tendsto_of_isLimitActions Fd.isLimit (by norm_num) hq)
    (h.2 q Fd.c Fd.Cj Fd.a Fd.W hq Fd.isFlow)

/-- **`hθ` of the root from the form of p.perturbative**: the flow of order two, the convergence of its
`a_{m,2}` (IsLimitActions, part (iv)), and the uniqueness of the numbers across orders and constants
(03:87) give a two-loop number, `θ = -a_{∞,2}/(κ² log b)`. -/
theorem twoLoop_of_perturbative (K : Construction N ε) (hP : PerturbativeForm K) :
    ∃ θ : ℝ, K.IsTwoLoopNumber θ := by
  obtain ⟨hex, huniq⟩ := hP
  obtain ⟨Fd⟩ := hex 2 (by norm_num)
  have hk := K.kappaSqLog_pos
  refine ⟨-Fd.ainf 2 / (kappa N ^ 2 * Real.log K.b), ⟨2, Fd.c, Fd.Cj, Fd.a, Fd.W, le_rfl, Fd.isFlow⟩, ?_⟩
  intro q c' Cj a W hq hF
  have hlim := tendsto_of_isLimitActions Fd.isLimit (by norm_num) le_rfl
  have heq : (fun m => a m 2) = fun m => Fd.a m 2 := by
    funext m
    exact (huniq q 2 c' Fd.c Cj Fd.Cj a Fd.a W Fd.W hF Fd.isFlow).1 m 2 (by norm_num)
      (le_min hq le_rfl)
  have hval : -(-Fd.ainf 2 / (kappa N ^ 2 * Real.log K.b) * kappa N ^ 2 * Real.log K.b) = Fd.ainf 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hk.ne', neg_neg]
  rw [heq, hval]
  exact hlim

/-- `RemaindersOfOrder` (`q ≥ 1`, actions of the level) is a case of the
general-data predicate. -/
theorem dataOfOrder_of_remainders {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    {W : ℕ → Fin (q + 1) → LocalAction N c Cj} {u : ℝ} (h : RemaindersOfOrder K q W u) :
    DataOfOrder K q (fun _ m _ => W m) u :=
  h.2

/-- `DataOfOrder` is `DataOfOrderWith` for some function of constants (the constants chosen by `D`, `ε₁`). -/
theorem dataOfOrder_iff {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj} {u : ℝ} :
    DataOfOrder K q W u ↔ ∃ CR : ℝ → ℝ → ℝ, DataOfOrderWith K q W u CR := by
  constructor
  · rintro ⟨hu, h⟩
    classical
    refine ⟨fun D ε₁ => if hD : 1 ≤ D ∧ 0 < ε₁ then Classical.choose (h D hD.1 ε₁ hD.2) else 0, hu,
      fun D hD ε₁ hε F m hm => ?_⟩
    have hc := Classical.choose_spec (h D hD ε₁ hε) F m hm
    simp only [dif_pos (And.intro hD hε)]
    exact hc
  · rintro ⟨CR, hu, h⟩
    exact ⟨hu, fun D hD ε₁ hε => ⟨CR D ε₁, h D hD ε₁ hε⟩⟩

/-- `OneStepData` is `OneStepDataWith` for some constants `CW`, `CR`. -/
theorem oneStepData_iff {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj} {u : ℝ} :
    OneStepData K q W u ↔ ∃ (CW : ℝ) (CR : ℝ → ℝ → ℝ), OneStepDataWith K q W u CW CR := by
  constructor
  · rintro ⟨hu, ⟨CW, hCW, hK⟩, hD⟩
    obtain ⟨CR, hCR⟩ := dataOfOrder_iff.1 hD
    exact ⟨CW, CR, hu, hCW, hK, hCR⟩
  · rintro ⟨CW, CR, hu, hCW, hK, hCR⟩
    exact ⟨hu, ⟨CW, hCW, hK⟩, dataOfOrder_iff.2 ⟨CR, hCR⟩⟩

/-- The shared coefficients give `IsCovExpansionTh`, of the shape of `IsCovExpansion`, at every exit data (every floor
`β_**`: no floor). -/
theorem SharedCovExp.isCovExpansionTh {K : Construction N ε} {θ : ℝ} {F F' : Field ℤ (SU N) → ℝ}
    {X X' : Finset (Link ℤ)} {q : ℕ} {vbar : ℕ → ℕ → ℝ} (h : SharedCovExp K θ F F' X X' q vbar)
    (hF : IsLocalObs F) (hF' : IsLocalObs F') {Cx : ℝ} (hCx : 0 < Cx) :
    ∀ (βss δ : ℝ) (j : ℕ) (βbar : ℝ), K.ExitAtTh θ Cx βss δ j βbar →
      K.IsCovExpansionTh θ δ j βbar F F' q vbar := by
  obtain ⟨-, -, hlim, hb⟩ := h
  obtain ⟨C, hC⟩ := hb Cx hCx
  exact fun βss δ j βbar hE => ⟨hE.1, hF, hF', hlim, C, hC βss δ j βbar hE⟩

end M2

/-- **What M3, M5 and M6 must add.** The root of M2, the two-loop number `51/121` (M3: Proposition
p.twoloop with p.perturbative(iv)), and Theorems D and E in the modular form (M5, M6) give the joint
statement `CoreMain K` (Paper/Defs/Main.lean). -/
theorem coreMain_of_M2 (K : Construction N ε) (hR : M2.Root.Stmt N ε K)
    (h51 : K.IsTwoLoopNumber (51 / 121)) (hD : M2.ModularPart K K.TypicalAt)
    (hE : M2.ModularPart K K.CubeEnergyAt) : CoreMain K := by
  obtain ⟨C, hC, hexit, β₁, hparts⟩ := hR.2 _ h51
  obtain ⟨βD, hD'⟩ := hD C hC
  obtain ⟨βE, hE'⟩ := hE C hC
  obtain ⟨δ, j, βbar, hX⟩ := hexit (max β₁ (max βD βE))
  have hP := hparts _ (le_max_left _ _) δ j βbar hX
  rw [Construction.exitAtTh_51] at hX
  rw [Construction.partsTh_51] at hP
  obtain ⟨hA, hB, cs, cs', hconv, hCf, hclock, hF⟩ := hP
  exact ⟨δ, j, βbar, hX.1, ⟨C, _, hX⟩, hA, hB, ⟨cs, cs', hconv, hCf, hclock, hF⟩,
    hD' _ ((le_max_left _ _).trans (le_max_right _ _)) δ j βbar hX,
    hE' _ ((le_max_right _ _).trans (le_max_right _ _)) δ j βbar hX⟩

/-- **The composition of the root from its nodes**, from the revised forms: `hP` is the form of
p.perturbative (`M2.PerturbativeForm`: existence with named limits, uniqueness of the numbers and of the
determined jets), from which the two-loop number is derived here (`M2.twoLoop_of_perturbative`); `hX`
(c.exit; `∃ C` before `∀ β_**`, 04:269-273), `hA` (t.xi), `hB` (t.maxwellflow), `hC` (t.flow: the numbers
`c_m`, `c'_m` of (e.normalising) converge, are normalising and give Theorem C), `hK` (c.clock) and `hF`
(t.expansion), the last two for *every* normalising pair (x.normalising: `M2.NormalisingForm`, the pair is
that of the formulas), with no premise of convergence (the numbers are
characterised by the normalising property alone, 01:138-142; their convergence is a consequence, x.sigma). -/
theorem root_of_nodes (K : Construction N ε) (hP : M2.PerturbativeForm K)
    (hX : ∀ θ, K.IsTwoLoopNumber θ →
      ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ, ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitAtTh θ C βss δ j βbar)
    (hA : ∀ θ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ (K.TheoremAAtTh θ))
    (hB : ∀ θ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ (K.MaxwellFlowAtTh θ))
    (hC : ∀ θ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ fun δ j βbar =>
      ∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧ K.FlowAtTh θ δ j βbar cs cs')
    (hK : ∀ θ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ fun δ j βbar => ∀ cs cs' : ℕ → ℝ,
      K.IsNormalisingTh θ δ j cs cs' → K.ClockAtTh θ δ j βbar cs cs')
    (hF : ∀ θ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ fun δ j βbar => ∀ cs cs' : ℕ → ℝ,
      K.IsNormalisingTh θ δ j cs cs' → K.ExpansionAtTh θ δ j βbar cs cs') :
    M2.Root.Stmt N ε K := by
  refine ⟨M2.twoLoop_of_perturbative K hP, fun θ h => ?_⟩
  obtain ⟨C, hC0, hex⟩ := hX θ h
  obtain ⟨b₁, h₁⟩ := hA θ h C hC0
  obtain ⟨b₂, h₂⟩ := hB θ h C hC0
  obtain ⟨b₃, h₃⟩ := hC θ h C hC0
  obtain ⟨b₄, h₄⟩ := hK θ h C hC0
  obtain ⟨b₅, h₅⟩ := hF θ h C hC0
  refine ⟨C, hC0, hex, max b₁ (max b₂ (max b₃ (max b₄ b₅))), fun βss hβ δ j βbar hE => ?_⟩
  simp only [max_le_iff] at hβ
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := hβ
  obtain ⟨cs, cs', hconv, hflow⟩ := h₃ βss l₃ δ j βbar hE
  exact ⟨h₁ βss l₁ δ j βbar hE, h₂ βss l₂ δ j βbar hE, cs, cs', hconv, hflow,
    h₄ βss l₄ δ j βbar hE cs cs' hflow.2.1, h₅ βss l₅ δ j βbar hE cs cs' hflow.2.1⟩

/-- M2 alone closes a theorem: some number `θ` with the joint statement of A, B, C, F and c.clock. -/
theorem exists_joint_of_M2 (K : Construction N ε) (hR : M2.Root.Stmt N ε K) :
    ∃ θ : ℝ, K.IsTwoLoopNumber θ ∧ K.CoreJointTh θ := by
  obtain ⟨⟨θ, hθ⟩, h⟩ := hR
  exact ⟨θ, hθ, (h θ hθ).joint⟩

end YMFlow
