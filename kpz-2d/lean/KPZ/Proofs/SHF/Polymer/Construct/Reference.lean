module

public import KPZ.Proofs.SHF.Polymer.Construct.Assemble
public import KPZ.Proofs.SHF.Polymer.CM1.Limit
public import KPZ.Proofs.SHF.Polymer.CM1.LimitExists

/-!
# The ratios `N^{*,ς}(ψ)/N^{*,ς}(1)` at reference limit points

Source: `paper-shf/sections/07-polymer.tex:13` ((CM1)), `07-polymer.tex:17` ("the numerator of
the polymer (e.polymer) has the total mass `∬ p_b(x) p_b(y) Z^θ_{b,T-b}(dx,dy) = K^{θ,b}_{0,T}(0,0)`,
which is positive and finite almost surely by Lemma 2.3(c)").

* `tendstoInMeasure_div_of_eventually`: the quotient of two families converging in probability
  converges in probability, if the families are eventually a.e. measurable and the limit of the
  denominator is a.s. nonzero;
* `LimitMassPos`: the limit in probability of `N^{*,ς}(1)` as `ς → 0⁺` is a.s. positive, at every
  reference limit point. This is the part of `07-polymer.tex:17` used here; it is **not** proved in
  this file (it is a hypothesis of the theorems below);
* `exists_tendstoInMeasure_gapRatio`: at a reference limit point, given (CM1) in the form
  `GapCauchy.partLimit.Stmt` and `GapCauchy.partMeasurable.Stmt` (proved:
  `gapCauchy_partLimit`, `gapCauchy_partMeasurable`) and `LimitMassPos`, the ratios
  `N^{*,ς}(ψ)/N^{*,ς}(1)` of every test converge in probability as `ς → 0⁺`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerConstruct

/-- Quotients of families converging in probability, with eventually a.e. measurable families. -/
theorem tendstoInMeasure_div_of_eventually {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated] {f g : ι → α → ℝ} {F G : α → ℝ}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hg : ∀ᶠ i in l, AEMeasurable (g i) μ)
    (hfF : TendstoInMeasure μ f l F) (hgG : TendstoInMeasure μ g l G)
    (hG : ∀ᵐ x ∂μ, G x ≠ 0) :
    TendstoInMeasure μ (fun i x => f i x / g i x) l (fun x => F x / G x) := by
  classical
  set f' : ι → α → ℝ := fun i => if AEMeasurable (f i) μ then f i else 0 with hf'
  set g' : ι → α → ℝ := fun i => if AEMeasurable (g i) μ then g i else 0 with hg'
  have hmf : ∀ i, AEMeasurable (f' i) μ := fun i => by
    by_cases h : AEMeasurable (f i) μ
    · simp [hf', h]
    · simp only [hf', h, ite_false]
      exact aemeasurable_const
  have hmg : ∀ i, AEMeasurable (g' i) μ := fun i => by
    by_cases h : AEMeasurable (g i) μ
    · simp [hg', h]
    · simp only [hg', h, ite_false]
      exact aemeasurable_const
  have hff : ∀ᶠ i in l, f i = f' i := hf.mono fun i h => by simp [hf', h]
  have hgg : ∀ᶠ i in l, g i = g' i := hg.mono fun i h => by simp [hg', h]
  have h1 : TendstoInMeasure μ f' l F :=
    hfF.congr' (hff.mono fun i h => by rw [h]) EventuallyEq.rfl
  have h2 : TendstoInMeasure μ g' l G :=
    hgG.congr' (hgg.mono fun i h => by rw [h]) EventuallyEq.rfl
  refine (tendstoInMeasure_div hmf hmg h1 h2 hG).congr' ?_ EventuallyEq.rfl
  filter_upwards [hff, hgg] with i hi hi'
  rw [hi, hi']

/-- **The limit of `N^{*,ς}(1)` is positive**: at every reference limit point `Z₀`, for `b > 0`
and strictly increasing times `t`, every limit in probability `N` of `N^{*,ς}(1) =`
`gapIntegral Z₀ b ς t 1` as `ς → 0⁺` is a.s. positive. (`07-polymer.tex:17`, where the limit is
identified with `K^{θ,b}_{0,T}(0,0)` by (CM2) and (CM3); not a statement of the library.) -/
def LimitMassPos : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t →
  ∀ N : Ω → ℝ, TendstoInMeasure P (fun ς => gapIntegral Z₀ b ς t (fun _ => 1)) (𝓝[>] 0) N →
    ∀ᵐ ω ∂P, 0 < N ω

/-- Eventually as `ς → 0⁺`, `ς` is a positive gap smaller than the gaps of `t`. -/
theorem eventually_small_gap {m : ℕ} {t : Fin (m + 2) → ℝ} (ht : StrictMono t) :
    ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς ∧ ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := by
  refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_all.2 fun i => ?_)
  exact nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (ht (Fin.castSucc_lt_succ (i := i)))))

/-- **(CM1) in ratio form at reference limit points.** -/
theorem exists_tendstoInMeasure_gapRatio (hCM1 : GapCauchy.partLimit.Stmt)
    (hmeas : GapCauchy.partMeasurable.Stmt) (hpos : LimitMassPos) {η : Mollifier} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hZ₀ : IsRefLimitPoint η P Z₀) {b : ℝ} (hb : 0 < b) {c : ℝ} (q : FddTest b c) :
    ∃ R : Ω → ℝ, TendstoInMeasure P (gapRatio Z₀ b q) (𝓝[>] 0) R := by
  obtain ⟨N, -, -, hN⟩ := hCM1 η Ω P Z₀ hZ₀ b hb q.m q.t q.strictMono q.ψ
  obtain ⟨N₁, -, -, hN₁⟩ := hCM1 η Ω P Z₀ hZ₀ b hb q.m q.t q.strictMono
    (BoundedContinuousFunction.const _ 1)
  have hone : (⇑(BoundedContinuousFunction.const (Fin (q.m + 2) → Plane) (1 : ℝ))) =
      fun _ => 1 := rfl
  rw [hone] at hN₁
  have hgap := eventually_small_gap q.strictMono
  have hm : ∀ ψ : (Fin (q.m + 2) → Plane) →ᵇ ℝ,
      ∀ᶠ ς in 𝓝[>] (0 : ℝ), AEMeasurable (gapIntegral Z₀ b ς q.t ψ) P := fun ψ =>
    hgap.mono fun ς hς => hmeas η Ω P Z₀ hZ₀ b hb q.m q.t q.strictMono ς hς.1 hς.2 ψ
  have hm₁ : ∀ᶠ ς in 𝓝[>] (0 : ℝ), AEMeasurable (gapIntegral Z₀ b ς q.t (fun _ => 1)) P := by
    have := hm (BoundedContinuousFunction.const _ 1)
    rwa [hone] at this
  refine ⟨fun ω => N ω / N₁ ω, ?_⟩
  exact tendstoInMeasure_div_of_eventually (hm q.ψ) hm₁ hN hN₁
    ((hpos η Ω P Z₀ hZ₀ b hb q.m q.t q.strictMono N₁ hN₁).mono fun ω h => h.ne')

/-- The limits of the ratios of all tests on `[b, c]` at a reference limit point. -/
theorem exists_ratio_limits (hCM1 : GapCauchy.partLimit.Stmt)
    (hmeas : GapCauchy.partMeasurable.Stmt) (hpos : LimitMassPos) {η : Mollifier} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hZ₀ : IsRefLimitPoint η P Z₀) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∃ R : FddTest b c → Ω → ℝ, ∀ q, TendstoInMeasure P (gapRatio Z₀ b q) (𝓝[>] 0) (R q) := by
  choose R hR using fun q : FddTest b c =>
    exists_tendstoInMeasure_gapRatio hCM1 hmeas hpos hZ₀ hb q
  exact ⟨R, hR⟩

end KPZ.SHF.PolymerConstruct
