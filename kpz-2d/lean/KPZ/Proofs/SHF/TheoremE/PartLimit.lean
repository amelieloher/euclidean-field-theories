module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.TheoremE.StepOneRatio
import KPZ.Proofs.SHF.TheoremE.BorelGiry
import KPZ.Proofs.SHF.TheoremE.LawLimit
import KPZ.Proofs.SHF.TheoremE.MeanTight
import KPZ.Proofs.SHF.TheoremE.GrowthBound
import KPZ.Proofs.SHF.Polymer.Construct.TightPaths
import KPZ.Proofs.SHF.Polymer.Construct.TightLaw
import KPZ.Proofs.SHF.Polymer.Unique
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorem E(a): the polymers of the mollified equation converge in law

Source: `paper-shf/sections/07-polymer.tex:47-65` (proof of Theorem E(a)), statement
`01-introduction.tex:274-281`; `TheoremE.partLimit.Stmt`.

* Step 1 (`fddTendsto_stepOne`, `StepOneRatio.lean`): the coordinates `(∫ g_q d𝐏^{v_k}_T)_q` and
  `K^1_{0,T}(0,0)` converge jointly in finite-dimensional law to those of `(𝐏_T, K^{Z₀})`.
* Steps 2–3 (`tight_mollified`): the means `𝐏̄^{v_k}_T` are tight (Kolmogorov–Chentsov,
  `meanPolymer_criterion`), hence the laws of the `𝐏^{v_k}_T` on `𝒫(𝒞)` are tight
  (`tight_law_of_tight_mean`). The limit `𝐏_T` is tight in law because its mean is a finite
  measure on the Polish space `𝒞` (`tight_polymer`), and the kernels are tight because they
  converge in law (`tight_real_of_tendsto`).
* Step 4 (`theoremE_partLimit`): the coordinates separate the points of `𝒫(𝒞) × ℝ`
  (`coord_separates`, from the monomials of `PolymerUnique`), so convergence in law follows from
  `tendstoInDistribution_of_separating` (Stone–Weierstrass on compact sets). The random variables
  are Borel measurable because the Borel sets of `𝒫(𝒞)` are Giry measurable (`BorelGiry.lean`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

variable {T : ℝ}

/-! ### Tightness -/

/-- **Steps 2 and 3 of Theorem E(a)**: the laws of the polymers `𝐏^{v_k}_T` are tight. -/
theorem tight_mollified (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hflow : IsRandomFlow Z₀)
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure (PathOn 1 (T - 1))), IsCompact K ∧
      ∀ k, N.P k {ω | mollifiedPolymer η (v k) (N.ξ k) T ω ∉ K} ≤ ε := by
  obtain ⟨A, hA⟩ := exists_growthSize_le η v hv hv0 N hflow hconv hT.le
  obtain ⟨h0, K, hK⟩ := meanPolymer_criterion η h N v hv hA
  have ht := PolymerConstruct.isTightMeasureSet_of_moment (by linarith) h h0 hK
  exact PolymerConstruct.tight_law_of_tight_mean (fun k => mollifiedPolymer η (v k) (N.ξ k) T)
    (fun k => measurable_mollifiedPolymer (hv k) (N.white k).toIsWhiteNoise hT.le)
    (exists_isCompact_lintegral_compl_le η hT.le N v hv ht)

/-- The law of a random probability measure on `𝒞` is tight. -/
theorem tight_polymer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1))} (hm : Measurable Pol) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure (PathOn 1 (T - 1))), IsCompact K ∧
      P {ω | Pol ω ∉ K} ≤ ε := by
  have hκ : Measurable fun ω => (Pol ω : Measure (PathOn 1 (T - 1))) :=
    measurable_subtype_coe.comp hm
  set mean := P.bind fun ω => (Pol ω : Measure (PathOn 1 (T - 1))) with hmean
  have : IsFiniteMeasure mean := ⟨by
    rw [hmean, Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    simp⟩
  have ht : IsTightMeasureSet {mean} := isTightMeasureSet_singleton
  intro ε hε
  obtain ⟨K, hK, hle⟩ := PolymerConstruct.tight_law_of_tight_mean (Ωk := fun _ : ℕ => Ω)
    (Pk := fun _ => P) (fun _ => Pol) (fun _ => hm) (fun δ hδ => by
      obtain ⟨C, hC, hCle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht δ hδ
      refine ⟨C, hC, fun _ => ?_⟩
      have := hCle mean rfl
      rwa [hmean, Measure.bind_apply hC.isClosed.isOpen_compl.measurableSet hκ.aemeasurable]
        at this) ε hε
  exact ⟨K, hK, hle 0⟩

/-- Real random variables that converge in law are tight, together with their limit. -/
theorem tight_real_of_tendsto {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ k, Ωk k → ℝ} {Y : Ω → ℝ}
    (hconv : TendstoInDistribution X atTop Y Pk P) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set ℝ, IsCompact C ∧ (∀ k, Pk k (X k ⁻¹' Cᶜ) ≤ ε) ∧
      P (Y ⁻¹' Cᶜ) ≤ ε := by
  set μ : ℕ → Measure ℝ := fun k => (Pk k).map (X k) with hμdef
  set ν : Measure ℝ := P.map Y with hνdef
  have hν : IsTightMeasureSet {ν} := isTightMeasureSet_singleton
  have hμ : IsTightMeasureSet (range μ) := by
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    have hνt := tendsto_measure_norm_gt_of_isTightMeasureSet hν
    simp only [mem_singleton_iff, iSup_iSup_eq_left] at hνt
    have hup := hνt.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
      fun r => ?_
    have hF : IsClosed {x : ℝ | r ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
    have hport := TendstoInDistribution.limsup_measure_preimage_closed_le hconv hF
    calc limsup (fun n => μ n {x | r < ‖x‖}) atTop
        ≤ limsup (fun n => Pk n (X n ⁻¹' {x : ℝ | r ≤ ‖x‖})) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
          rw [hμdef, Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable n)
            (isOpen_lt continuous_const continuous_norm).measurableSet]
          exact measure_mono fun ω hω => le_of_lt hω
      _ ≤ P (Y ⁻¹' {x : ℝ | r ≤ ‖x‖}) := hport
      _ ≤ ν {x | (id r + -1) < ‖x‖} := by
          rw [hνdef, Measure.map_apply_of_aemeasurable hconv.aemeasurable_limit
            (isOpen_lt continuous_const continuous_norm).measurableSet]
          refine measure_mono fun ω hω => ?_
          simp only [mem_preimage, mem_ofPred_eq, id] at hω ⊢
          linarith
  intro ε hε
  obtain ⟨C, hC, hle⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hμ.union hν) ε hε
  have hCm : MeasurableSet Cᶜ := hC.isClosed.isOpen_compl.measurableSet
  refine ⟨C, hC, fun k => ?_, ?_⟩
  · have := hle (μ k) (Or.inl ⟨k, rfl⟩)
    rwa [hμdef, Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable k) hCm] at this
  · have := hle ν (Or.inr rfl)
    rwa [hνdef, Measure.map_apply_of_aemeasurable hconv.aemeasurable_limit hCm] at this

/-! ### The coordinates -/

theorem continuous_coord (h : (1 : ℝ) ≤ T - 1) (j : Option (CylTest T)) :
    Continuous (coord h j) := by
  cases j with
  | none => exact continuous_snd
  | some q =>
    have hF := ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 continuous_id
      (q.ψ.compContinuous ⟨fun X i => evalPath h X (q.t i),
        continuous_pi fun _ => continuous_eval_const _⟩)
    exact hF.comp continuous_fst

/-- The test of the grid function `ψ ∘ evalGrid M`: the grid `2M + 1` and `ψ + ‖ψ‖ ≥ 0`. -/
noncomputable def gridTest (hT : 2 < T) (M : ℕ) (ψ : (Fin (M + 2) → Plane) →ᵇ ℝ) : CylTest T where
  m := M * 1 + M + 1
  one_le := by omega
  t := PolymerUnique.gridTime 1 (T - 1) (M * 1 + M + 1)
  mono := PolymerUnique.gridTime_strictMono (by linarith) _
  t0 := PolymerUnique.gridTime_zero _ _ _
  tl := PolymerUnique.gridTime_last _ _ _
  ψ := ψ.compContinuous ⟨fun x i => x (PolymerUnique.embL M 1 i), by fun_prop⟩ +
    BoundedContinuousFunction.const _ ‖ψ‖
  nonneg := by
    intro z
    have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ ψ.norm_coe_le_norm
      (fun i => z (PolymerUnique.embL M 1 i)))).1
    show (0 : ℝ) ≤ ψ (fun i => z (PolymerUnique.embL M 1 i)) + ‖ψ‖
    linarith

theorem gridTest_eval (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) (M : ℕ) (ψ : (Fin (M + 2) → Plane) →ᵇ ℝ)
    (X : PathOn 1 (T - 1)) :
    (gridTest hT M ψ).eval h X = ψ (PolymerUnique.evalGrid h M X) + ‖ψ‖ := by
  show ψ (fun i => evalPath h X (PolymerUnique.gridTime 1 (T - 1) (M * 1 + M + 1)
    (PolymerUnique.embL M 1 i))) + ‖ψ‖ = _
  simp only [PolymerUnique.gridTime_embL]
  rfl

/-- **The coordinates separate the points of `𝒫(𝒞) × ℝ`.** -/
theorem coord_separates (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1)
    (x y : ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) (hxy : x ≠ y) :
    ∃ j, coord h j x ≠ coord h j y := by
  by_contra hcon
  push Not at hcon
  apply hxy
  refine Prod.ext (Subtype.ext ?_) (hcon none)
  have := x.1.2
  have := y.1.2
  refine PolymerUnique.eq_of_forall_mono h (by linarith) fun l => ?_
  obtain ⟨M, ψ, hψ⟩ := PolymerUnique.isGridFun_mono h l
  have h1 := hcon (some (gridTest hT M ψ))
  simp only [coord, cylInt, gridTest_eval] at h1
  have hi : ∀ μ : ProbabilityMeasure (PathOn 1 (T - 1)),
      ∫ X, (ψ (PolymerUnique.evalGrid h M X) + ‖ψ‖) ∂(μ : Measure (PathOn 1 (T - 1))) =
        ∫ X, PolymerUnique.mono h l X ∂(μ : Measure (PathOn 1 (T - 1))) + ‖ψ‖ := by
    intro μ
    have hint : Integrable (fun X => ψ (PolymerUnique.evalGrid h M X))
        (μ : Measure (PathOn 1 (T - 1))) :=
      (ψ.compContinuous (PolymerUnique.evalGrid h M)).integrable _
    rw [integral_add hint (integrable_const _), integral_const]
    simp [hψ]
  rw [hi, hi] at h1
  exact add_right_cancel h1

/-! ### Measurability for the Borel σ-algebra of `𝒫(𝒞) × ℝ` -/

theorem measurable_pair_borel {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → ProbabilityMeasure (PathOn 1 (T - 1))} {K : Ω → ℝ} (hQ : Measurable Q)
    (hK : Measurable K) :
    @Measurable Ω (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) _ (borel _)
      fun ω => (Q ω, K ω) := by
  have := opensMeasurableSpace_probabilityMeasure (E := PathOn 1 (T - 1))
  exact (hQ.prodMk hK).mono le_rfl OpensMeasurableSpace.borel_le

/-! ### Theorem E(a) -/

/-- **Theorem E(a)** (`07-polymer.tex:47-65`): along strengths `v_k → 0` along which the kernels
converge to a reference limit point `Z₀`, `(𝐏^{v_k}_T, K^1_{0,T}(0,0)) → (𝐏_T, K^{Z₀,1}_{0,T}(0,0))`
in law, for the Borel σ-algebra of the weak topology on `𝒫(C([1, T-1], ℝ²)) × ℝ`. -/
public theorem theoremE_partLimit : TheoremE.partLimit.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z₀ hZ₀ hflow T h hT Pol hPol
  let mE : MeasurableSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := borel _
  have : BorelSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := ⟨rfl⟩
  have hS := fddTendsto_stepOne η v hv hv0 N hZ₀ hflow hT h hPol
  set Kk : ∀ k, N.Ω k → ℝ := fun k ω =>
    heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal with hKkdef
  set Kl : Ω → ℝ := fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal with hKldef
  -- the law of the kernels
  have hKlaw : TendstoInDistribution Kk atTop Kl N.P P :=
    (hS 1 fun _ => none).continuous_comp (continuous_apply 0)
  have hpolk : ∀ k, Measurable (mollifiedPolymer η (v k) (N.ξ k) T) := fun k =>
    measurable_mollifiedPolymer (hv k) (N.white k).toIsWhiteNoise hT.le
  have hKlm : Measurable Kl := measurable_flowKernel_toReal hZ₀.1 hT
  have hle : mE ≤ borel _ := le_rfl
  -- measurability
  have hX : ∀ k, AEMeasurable (fun ω => (mollifiedPolymer η (v k) (N.ξ k) T ω, Kk k ω))
      (N.P k) := by
    intro k
    obtain ⟨g, hg, hfg⟩ := hKlaw.forall_aemeasurable k
    exact ⟨fun ω => (mollifiedPolymer η (v k) (N.ξ k) T ω, g ω),
      (measurable_pair_borel (hpolk k) hg).mono le_rfl hle,
      (EventuallyEq.refl _ _).prodMk hfg⟩
  have hY : AEMeasurable (fun ω => (Pol ω, Kl ω)) P :=
    ((measurable_pair_borel hPol.1 hKlm).mono le_rfl hle).aemeasurable
  refine tendstoInDistribution_of_separating (coord h) (continuous_coord h)
    (coord_separates hT h) _ _ hX hY hS fun ε hε => ?_
  -- tightness
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨Ka, hKa, hKak⟩ := tight_mollified η v hv hv0 N hZ₀.1 hflow hT h _ he
  obtain ⟨Kb, hKb, hKbP⟩ := tight_polymer (T := T) (P := P) hPol.1 _ he
  obtain ⟨C, hC, hCk, hCP⟩ := tight_real_of_tendsto hKlaw _ he
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine ⟨(Ka ∪ Kb) ×ˢ C, (hKa.union hKb).prod hC, fun k => ?_, ?_⟩
  · refine le_trans (measure_mono fun ω hω => ?_)
      ((measure_union_le _ _).trans (hsum ▸ add_le_add (hKak k) (hCk k)))
    simp only [mem_preimage, mem_compl_iff, mem_prod, not_and_or, mem_union, not_or] at hω
    rcases hω with hω | hω
    · exact Or.inl hω.1
    · exact Or.inr hω
  · refine le_trans (measure_mono fun ω hω => ?_)
      ((measure_union_le _ _).trans (hsum ▸ add_le_add hKbP hCP))
    simp only [mem_preimage, mem_compl_iff, mem_prod, not_and_or, mem_union, not_or] at hω
    rcases hω with hω | hω
    · exact Or.inl hω.2
    · exact Or.inr hω

end KPZ.SHF.TheoremEProof
