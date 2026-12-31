module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.Unique
public import KPZ.Proofs.SHF.Polymer.Construct.Assemble
public import KPZ.Proofs.SHF.Polymer.Construct.TightLaw
public import KPZ.Proofs.SHF.Polymer.Construct.Dilate
public import KPZ.Proofs.SHF.Polymer.Construct.Reference

/-!
# The polymer of a limit point: uniqueness, and existence from an approximating sequence

Target: `KPZ.SHF.PolymerExists.Stmt` (`lean/KPZ/Statements/SHF/Polymer.lean:39`;
`paper-shf/sections/07-polymer.tex:5-17`, `07-polymer.tex:47-64`).

* `KPZ.SHF.polymerExists_unique`: the second conjunct of `PolymerExists.Stmt` (two polymers of a
  θ-limit point are almost surely equal), proved unconditionally (for every flow, not only limit
  points): `Polymer/Unique.lean`.
* `KPZ.SHF.polymerExists_of_approx`: `PolymerExists.Stmt`, assuming `PolymerApprox` at every
  θ-limit point. `PolymerApprox P Z b T h` says:
  1. (CM1), in ratio form: for every test `q = (t, ψ)` on `[b, T - b]`, `N^ς(ψ)/N^ς(1)` converges
     in probability as `ς → 0⁺` to some `R_q` (`07-polymer.tex:13`; it follows from
     (CM1) for `ψ` and for `1` and from `N^*(1) > 0` a.s. by `PolymerConstruct.tendstoInMeasure_div`);
  2. an approximating sequence (`ApproxSeq`): random probability measures `Q_k` on
     `C([b, T - b], ℝ²)`, tight in law, whose integrals of tests converge in finite-dimensional law
     to `R`. For the polymers of the mollified equation this is Steps 1-3 of the proof of
     Theorem E(a) (`07-polymer.tex:48-58`); Step 3 (tightness in law from tightness of the means)
     is `PolymerConstruct.tight_law_of_tight_mean`.
  `PolymerApprox` is not a statement of the paper; it is the part of the construction that remains
  after that step.
* `KPZ.SHF.polymerExists_of_ref`: `PolymerExists.Stmt` from the existence of polymers at every
  reference limit point `Z₀`, for every `b > 0` and `T > 2b`: a θ-limit point is `dilate R Z₀`,
  and the image of a polymer of `Z₀` at `(b, T)` under `X ↦ (s ↦ R X_{s/R²})` is a polymer of
  `dilate R Z₀` at `(R² b, R² T)` (`PolymerConstruct.isPolymerOf_dilate`, `07-polymer.tex:126`).
* `KPZ.SHF.polymerExists_of_pos_approx`: `PolymerExists.Stmt` from `LimitMassPos` (the limit of
  `N^{*,ς}(1)` is a.s. positive) and `RefApprox` (an approximating sequence at every reference
  limit point, for any limits of the ratios). (CM1) is not a hypothesis: it is
  `gapCauchy_partLimit` and `gapCauchy_partMeasurable`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

open PolymerConstruct

/-- **Uniqueness of the polymer** (second conjunct of `PolymerExists.Stmt`). For every θ-limit
point `Z`, `b > 0` and `T > 2b`, two polymers of `Z` are almost surely equal. -/
theorem polymerExists_unique :
    ∀ (η : Mollifier) (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Flow Ω), IsLimitPoint η θ P Z →
    ∀ (b T : ℝ) (h : b ≤ T - b), 0 < b → 2 * b < T →
      ∀ Pol Pol' : Ω → ProbabilityMeasure (PathOn b (T - b)),
        IsPolymerOf P Z b T h Pol → IsPolymerOf P Z b T h Pol' → Pol =ᵐ[P] Pol' := by
  intro η θ Ω _ P _ Z _ b T h _ hbT Pol Pol' hPol hPol'
  exact PolymerUnique.ae_eq_of_isPolymerOf h (by linarith) hPol hPol'

/-- An approximating sequence of random path measures for the limits `R`: random probability
measures `Q_k` on `C([b, T - b], ℝ²)` on probability spaces `(Ω_k, P_k)`, tight in law, whose
integrals of finitely many tests converge in law to the values of `R`. -/
structure ApproxSeq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b T : ℝ) (h : b ≤ T - b) (R : FddTest b (T - b) → Ω → ℝ) where
  /-- The sample spaces. -/
  Ωk : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ωk k)
  /-- The probability measures. -/
  Pk : ∀ k, Measure (Ωk k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (Pk k)
  /-- The random path measures. -/
  Q : ∀ k, Ωk k → ProbabilityMeasure (PathOn b (T - b))
  /-- Tightness in law. -/
  tight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure (PathOn b (T - b))),
    IsCompact K ∧ ∀ k, Pk k {ω | Q k ω ∉ K} ≤ ε
  /-- Convergence in finite-dimensional law of the integrals of tests to `R`. -/
  fdd : ∀ (n : ℕ) (q : Fin n → FddTest b (T - b)),
    TendstoInDistribution (fun k ω (j : Fin n) => ∫ X, (q j).fn h X ∂(Q k ω : Measure _))
      atTop (fun ω j => R (q j) ω) Pk P

attribute [instance] ApproxSeq.m ApproxSeq.prob

/-- The remaining hypothesis of the construction of the polymer of `Z` at `b, T`: (CM1) in ratio
form, with limits `R`, and an approximating sequence for `R`. -/
def PolymerApprox {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω) (b T : ℝ) (h : b ≤ T - b) : Prop :=
  ∃ R : FddTest b (T - b) → Ω → ℝ,
    (∀ q, TendstoInMeasure P (gapRatio Z b q) (𝓝[>] 0) (R q)) ∧ Nonempty (ApproxSeq P b T h R)

/-- **The polymer of a limit point exists and is unique** (`PolymerExists.Stmt`), assuming
`PolymerApprox` at every θ-limit point (see the module docstring). -/
theorem polymerExists_of_approx
    (hA : ∀ (η : Mollifier) (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Flow Ω), IsLimitPoint η θ P Z →
      ∀ (b T : ℝ) (h : b ≤ T - b), 0 < b → 2 * b < T → PolymerApprox P Z b T h) :
    PolymerExists.Stmt := by
  intro η θ Ω _ P _ Z hZ b T h hb hbT
  refine ⟨?_, polymerExists_unique η θ Ω P Z hZ b T h hb hbT⟩
  obtain ⟨R, hR, ⟨S⟩⟩ := hA η θ Ω P Z hZ b T h hb hbT
  exact exists_isPolymerOf_of_approx Z h (by linarith) R hR S.Pk S.Q S.tight S.fdd

/-- **Reduction to reference limit points.** If every reference limit point has a polymer for
every `b > 0` and `T > 2b`, then `PolymerExists.Stmt` holds. -/
theorem polymerExists_of_ref
    (hE : ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
      ∀ (b T : ℝ) (h : b ≤ T - b), 0 < b → 2 * b < T →
        ∃ Pol : Ω → ProbabilityMeasure (PathOn b (T - b)), IsPolymerOf P Z₀ b T h Pol) :
    PolymerExists.Stmt := by
  intro η θ Ω _ P _ Z hZ b T h hb hbT
  refine ⟨?_, polymerExists_unique η θ Ω P Z hZ b T h hb hbT⟩
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  set R := unitLength η θ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨b', rfl⟩ : ∃ b', b = R ^ 2 * b' := ⟨b / R ^ 2, by field_simp⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = R ^ 2 * T' := ⟨T / R ^ 2, by field_simp⟩
  have hb' : 0 < b' := pos_of_mul_pos_right hb hR2.le
  have hbT' : 2 * b' < T' := by nlinarith
  have h' : b' ≤ T' - b' := by linarith
  obtain ⟨Pol₀, hPol₀⟩ := hE η Ω P Z₀ hZ₀ b' T' h' hb' hbT'
  exact ⟨_, isPolymerOf_dilate hZ₀.1 hR h' h hPol₀⟩

/-- Approximating sequences at reference limit points: for every reference limit point `Z₀`,
`b > 0`, `T > 2b` and limits `R` in probability of the ratios `N^{*,ς}(ψ)/N^{*,ς}(1)` of the tests
on `[b, T - b]`, there is an `ApproxSeq` for `R` (for the polymers of the mollified equation: Steps
1-3 of the proof of Theorem E(a), `07-polymer.tex:48-58`). Not a statement of the library. -/
def RefApprox : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ (b T : ℝ) (h : b ≤ T - b), 0 < b → 2 * b < T →
  ∀ R : FddTest b (T - b) → Ω → ℝ,
    (∀ q, TendstoInMeasure P (gapRatio Z₀ b q) (𝓝[>] 0) (R q)) → Nonempty (ApproxSeq P b T h R)

/-- **The polymer of a limit point exists and is unique** (`PolymerExists.Stmt`), from
`LimitMassPos` and `RefApprox`; (CM1) is `gapCauchy_partLimit` and `gapCauchy_partMeasurable`. -/
theorem polymerExists_of_pos_approx (hpos : LimitMassPos) (hAP : RefApprox) :
    PolymerExists.Stmt := by
  refine polymerExists_of_ref fun η Ω _ P _ Z₀ hZ₀ b T h hb hbT => ?_
  obtain ⟨R, hR⟩ := exists_ratio_limits gapCauchy_partLimit gapCauchy_partMeasurable hpos hZ₀ hb
    (T - b)
  obtain ⟨S⟩ := hAP η Ω P Z₀ hZ₀ b T h hb hbT R hR
  exact exists_isPolymerOf_of_approx Z₀ h (by linarith) R hR S.Pk S.Q S.tight S.fdd

end KPZ.SHF
