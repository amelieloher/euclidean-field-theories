module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Proofs.SHF.TheoremA.Dilation
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The observables of Theorem A in another unit of length

`obsUnit hR` maps an observable of Theorem A(iii) in the unit `1` to the observable in the unit
`R` that has the same value on the dilated data: times `t ↦ t / R²`, tests `g ↦ R² g(R ·)`,
heat masses `(b, y) ↦ (b / R², y / R)` (`stationaryObs_dilate`). Convergence in
finite-dimensional law and equality of finite-dimensional laws move along such reindexings
(`fddTendsto_reindex`, `sameFddLaw_reindex`), and along equality of the prelimit laws
(`fddTendsto_of_sameFddLaw`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.TheoremAProof

/-- The time `t / R²`. -/
@[expose] noncomputable def tdiv (R : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨(t : ℝ) / R ^ 2, div_nonneg t.2 (sq_nonneg R)⟩

theorem coe_tdiv (R : ℝ) (t : ℝ≥0) : (tdiv R t : ℝ) = (t : ℝ) / R ^ 2 := rfl

theorem tdiv_zero (R : ℝ) : tdiv R 0 = 0 := by
  ext
  simp [coe_tdiv]

theorem tdiv_add (R : ℝ) (s t : ℝ≥0) : tdiv R (s + t) = tdiv R s + tdiv R t := by
  ext
  simp [coe_tdiv, add_div]

theorem tdiv_mono (R : ℝ) {s t : ℝ≥0} (h : s ≤ t) : tdiv R s ≤ tdiv R t := by
  change (s : ℝ) / R ^ 2 ≤ (t : ℝ) / R ^ 2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg R)

theorem tdiv_lt {R : ℝ} (hR : R ≠ 0) {s t : ℝ≥0} (h : s < t) : tdiv R s < tdiv R t := by
  change (s : ℝ) / R ^ 2 < (t : ℝ) / R ^ 2
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (pow_pos (abs_pos.2 hR) 2 |>.trans_eq
    (sq_abs R))

/-- The flow test in the unit `R`: times `/ R²`, test `R² f(R ·, R ·)`. -/
@[expose] noncomputable def flowTestUnit {R : ℝ} (hR : R ≠ 0) (q : FlowTest) : FlowTest :=
  ⟨(q.1.1 / R ^ 2, q.1.2.1 / R ^ 2, dilatePairTest hR q.1.2.2),
    div_lt_div_of_pos_right q.2 (pow_pos (abs_pos.2 hR) 2 |>.trans_eq (sq_abs R))⟩

theorem flowPairings_dilate {Ω : Type*} {R : ℝ} (hR : R ≠ 0) (Z : Flow Ω) (q : FlowTest)
    (ω : Ω) : flowPairings (dilate R Z) q ω = flowPairings Z (flowTestUnit hR q) ω := by
  simp only [flowPairings, pairing, dilate_eq_dilatePair]
  exact pairing_dilatePair hR _ _

theorem flowTestUnit_inv {R : ℝ} (hR : R ≠ 0) (q : FlowTest) :
    flowTestUnit hR (flowTestUnit (inv_ne_zero hR) q) = q := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  obtain ⟨⟨s, t, f⟩, hq⟩ := q
  apply Subtype.ext
  simp only [flowTestUnit, inv_pow, div_inv_eq_mul, mul_div_cancel_right₀ _ h2]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext z
  simp only [dilatePairTest_apply, smul_smul, inv_mul_cancel₀ hR, one_smul, ← mul_assoc,
    mul_inv_cancel₀ h2, one_mul, inv_pow]

/-- The observables of Theorem A in the unit `R`. -/
@[expose] noncomputable def obsUnit {R : ℝ} (hR : R ≠ 0) : StationaryObs → StationaryObs :=
  Sum.elim (fun q => Sum.inl (tdiv R q.1, dilateTest hR q.2))
    (Sum.elim (fun q => Sum.inr (Sum.inl (tdiv R q.1, q.2.1 / R ^ 2, R⁻¹ • q.2.2)))
      (fun q => Sum.inr (Sum.inr ⟨flowTestUnit hR q.1,
        div_nonneg q.2 (sq_nonneg R)⟩)))

/-- **The observables of dilated data.** -/
theorem stationaryObs_dilate {Ω : Type*} {R : ℝ} (hR : R ≠ 0) {ν ν' : ℝ≥0 → Ω → Measure Plane}
    {Z Z' : Flow Ω} (hν : ∀ t ω, ν t ω = dilateMeasure R (ν' (tdiv R t) ω))
    (hZ : Z = dilate R Z') (j : StationaryObs) (ω : Ω) :
    stationaryObs ν Z j ω = stationaryObs ν' Z' (obsUnit hR j) ω := by
  subst hZ
  rcases j with q | q | q
  · simp only [stationaryObs, obsUnit, Sum.elim_inl, hν, measurePairing_dilateMeasure hR]
  · simp only [stationaryObs, obsUnit, Sum.elim_inl, Sum.elim_inr, hν,
      heatMass_dilateMeasure hR]
  · simp only [stationaryObs, obsUnit, Sum.elim_inr]
    exact flowPairings_dilate hR Z' q.1 ω

/-- Convergence in finite-dimensional law along a reindexing. -/
theorem fddTendsto_reindex {J J' : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) (σ : J' → J) {X₂ : ∀ k, J' → Ω k → ℝ} {Y₂ : J' → Ω' → ℝ}
    (hX : ∀ k j ω, X₂ k j ω = X k (σ j) ω) (hY : ∀ j ω, Y₂ j ω = Y (σ j) ω) :
    FddTendsto P X₂ P' Y₂ := by
  intro n j
  have e₁ : (fun k ω (i : Fin n) => X₂ k (j i) ω) = fun k ω i => X k ((σ ∘ j) i) ω := by
    funext k ω i
    exact hX k (j i) ω
  have e₂ : (fun ω (i : Fin n) => Y₂ (j i) ω) = fun ω i => Y ((σ ∘ j) i) ω := by
    funext ω i
    exact hY (j i) ω
  rw [e₁, e₂]
  exact h n (σ ∘ j)

/-- Equality of finite-dimensional laws along a reindexing. -/
theorem sameFddLaw_reindex {J J' : Type*} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : J → Ω₁ → ℝ}
    {X₂ : J → Ω₂ → ℝ} (h : SameFddLaw P₁ X₁ P₂ X₂) (σ : J' → J) {Y₁ : J' → Ω₁ → ℝ}
    {Y₂ : J' → Ω₂ → ℝ} (h₁ : ∀ j ω, Y₁ j ω = X₁ (σ j) ω) (h₂ : ∀ j ω, Y₂ j ω = X₂ (σ j) ω) :
    SameFddLaw P₁ Y₁ P₂ Y₂ := by
  intro n j
  have e₁ : (fun ω (i : Fin n) => Y₁ (j i) ω) = fun ω i => X₁ ((σ ∘ j) i) ω := by
    funext ω i
    exact h₁ (j i) ω
  have e₂ : (fun ω (i : Fin n) => Y₂ (j i) ω) = fun ω i => X₂ ((σ ∘ j) i) ω := by
    funext ω i
    exact h₂ (j i) ω
  rw [e₁, e₂]
  exact h n (σ ∘ j)

/-- Convergence in finite-dimensional law only sees the prelimit laws. -/
theorem fddTendsto_of_sameFddLaw {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X X₂ : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) (hm : ∀ k j, Measurable (X₂ k j))
    (hL : ∀ k, SameFddLaw (P k) (X₂ k) (P k) (X k)) :
    FddTendsto P X₂ P' Y := by
  intro n j
  have hT := h n j
  have hm' : ∀ k, AEMeasurable (fun ω (i : Fin n) => X₂ k (j i) ω) (P k) := fun k =>
    (Measurable.of_eval fun i => hm k (j i)).aemeasurable
  refine ⟨hm', hT.aemeasurable_limit, ?_⟩
  have e : (fun k => (⟨(P k).map (fun ω (i : Fin n) => X₂ k (j i) ω), inferInstance⟩ :
      ProbabilityMeasure (Fin n → ℝ))) =
      fun k => ⟨(P k).map (fun ω (i : Fin n) => X k (j i) ω), inferInstance⟩ := by
    funext k
    exact Subtype.ext (hL k n j)
  rw [e]
  exact hT.tendsto

end KPZ.SHF.TheoremAProof
