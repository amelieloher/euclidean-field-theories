module

public import KPZ.Proofs.SHF.Polymer.Approx.StepOne
public import KPZ.Proofs.SHF.Polymer.Approx.Tight
import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.Sec10.BoundedRadii.Scale

/-!
# The polymer of a limit flow at the smoothing time `1`, from the mollified polymers

Source: `paper-shf/sections/07-polymer.tex:47-64` (proof of Theorem E(a)): end of Step 1
(`07:49-51`, "Since `N^0(1) = K^1_{0,T}(0,0)` and `N^*(1) = K^{θ_*,1}_{0,T}(0,0) > 0` almost surely,
the ratios converge jointly with the kernel") and Steps 2-3 (`07:52-58`), assembled by
`PolymerConstruct.exists_isPolymerOf_of_approx` (Step 4 as the existence of the limit).

* `fddTendsto_ratio`: from `fddTendsto_raw`, by the continuous maps `(x, y) ↦ y / max(x, δ)` and
  `δ → 0` (Billingsley, Theorem 3.2): `(∫ g_q d𝐏_k)_q → (L_q / K^Z)_q` jointly with `K_k → K^Z`
  (the argument of `TheoremE/StepOneRatio.lean`).
* `tendstoInMeasure_gapRatio`: `N^ς(ψ)/N^ς(1) → L_q / K^Z` in probability (`tendstoInMeasure_div`).
* `exists_isPolymerOf_one`: under `Hyp`, the limit flow `Z` has a polymer at `(1, T)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerApprox

open TheoremEProof PolymerConstruct

variable {T : ℝ}

/-- The coordinates: the kernel for `none`, `∫ g_q dμ` for a test `q`. -/
@[expose] public noncomputable def coordO (h : (1 : ℝ) ≤ T - 1) :
    Option (FddTest 1 (T - 1)) → ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ → ℝ
  | none, p => p.2
  | some q, p => fintO h p.1 (some q)

/-- The limits of the coordinates: `K^Z` for `none`, `L_q / K^Z` for a test `q`. -/
@[expose] public noncomputable def limR {Ω : Type*} (K : Ω → ℝ) (L : FddTest 1 (T - 1) → Ω → ℝ) :
    Option (FddTest 1 (T - 1)) → Ω → ℝ
  | none => K
  | some q => fun ω => L q ω / K ω

/-- The stage maps `(x, y) ↦ y / max(x, δ_M)` (and `x` for the kernel). -/
noncomputable def stageMapD (M : ℕ) (j : Option (FddTest 1 (T - 1))) (z : Fin 2 → ℝ) : ℝ :=
  j.elim (z 0) fun _ => z 1 / max (z 0) (1 / ((M : ℝ) + 1))

theorem continuous_stageMapD (M : ℕ) (j : Option (FddTest 1 (T - 1))) :
    Continuous (stageMapD M j) := by
  cases j with
  | none => exact continuous_apply 0
  | some q =>
    refine (continuous_apply 1).div ((continuous_apply 0).max continuous_const) fun z => ?_
    exact (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'

variable {η : Mollifier} {C₀ : ℝ} {N : NoiseSequence} {d v : ℕ → ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- **Step 1 of Theorem E(a), after normalisation**: the coordinates `(∫ g_q d𝐏_k)_q` and `K_k`
converge jointly in finite-dimensional law to `(L_q / K^Z)_q` and `K^Z`. -/
public theorem fddTendsto_ratio (H : Hyp η C₀ N d v P Z T) (h : (1 : ℝ) ≤ T - 1)
    {L : FddTest 1 (T - 1) → Ω → ℝ}
    (hL : ∀ q, TendstoInMeasure P (fun ς => gapIntegral Z 1 ς q.t q.ψ) (𝓝[>] 0) (L q)) :
    FddTendsto N.P
      (fun k j ω => coordO h j (molPolymer η (d k) (v k) (N.ξ k) T ω,
        heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal)) P
      (limR (fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal) L) := by
  have hT := H.two_lt
  set Kk : ∀ k, N.Ω k → ℝ := fun k ω =>
    heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal with hKkdef
  set Kl : Ω → ℝ := fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal with hKldef
  have hraw := fddTendsto_raw H h hL
  set R : ∀ k, Option (FddTest 1 (T - 1)) → N.Ω k → ℝ := fun k j ω =>
    Kk k ω * fintO h (molPolymer η (d k) (v k) (N.ξ k) T ω) j with hRdef
  set Rl : Option (FddTest 1 (T - 1)) → Ω → ℝ := limO Kl L with hRldef
  set q2 : Option (FddTest 1 (T - 1)) → Fin 2 → Option (FddTest 1 (T - 1)) :=
    fun j => ![none, j] with hq2
  have hKlm : Measurable Kl := measurable_flowKernel_toReal H.random hT
  have hpolk : ∀ k, Measurable (molPolymer η (d k) (v k) (N.ξ k) T) := fun k =>
    measurable_molPolymer (H.window k).d_pos (H.window k).v_pos.le (N.white k).toIsWhiteNoise
      hT.le
  have hKkm : ∀ k, AEMeasurable (Kk k) (N.P k) := fun k =>
    ((measurable_pi_apply 0).comp_aemeasurable
      ((hraw 1 fun _ => none).forall_aemeasurable k)).congr
      (ae_of_all _ fun ω => by simp [hRdef, fintO])
  have hRlm : ∀ j, AEMeasurable (Rl j) P := fun j =>
    (measurable_pi_apply 0).comp_aemeasurable ((hraw 1 fun _ => j).aemeasurable_limit)
  have hKlaw := hraw 1 fun _ => none
  have hKpos := H.kpos
  refine fddTendsto_of_approx (fun M k j ω => stageMapD M j fun l => R k (q2 j l) ω)
    (fun M j ω => stageMapD M j fun l => Rl (q2 j l) ω) _ _
    (fun M => PolymerProof.fddTendsto_of_repr hraw (fun _ => 2) q2 (stageMapD M)
      (continuous_stageMapD M)) ?_ ?_ ?_
  · -- the limits of the stages converge almost surely
    refine PolymerProof.fddTendsto_of_ae_tendsto (fun M j => ((continuous_stageMapD M j).comp
      (continuous_pi fun l => continuous_apply l)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun l => hRlm (q2 j l))) fun j => ?_
    cases j with
    | none =>
      refine ae_of_all _ fun ω => ?_
      simp [stageMapD, hq2, hRldef, limO, limR, Kl]
    | some q =>
      filter_upwards [hKpos] with ω hω
      have hev : ∀ᶠ M : ℕ in atTop, 1 / ((M : ℝ) + 1) < Kl ω :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with M hM
      simp only [stageMapD, hq2, hRldef, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
        limO, limR]
      rw [max_eq_left hM.le]
  · intro j δ hδ ε hε
    cases j with
    | none =>
      refine Eventually.of_forall fun M => Eventually.of_forall fun k => ?_
      have : {ω | δ ≤ |stageMapD (T := T) M none (fun l => R k (q2 none l) ω) -
          coordO h none (molPolymer η (d k) (v k) (N.ξ k) T ω, Kk k ω)|} = ∅ := by
        ext ω
        simp only [stageMapD, hq2, hRdef, Option.elim, Matrix.cons_val_zero, fintO, mul_one,
          coordO, sub_self, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      set S : ℕ → Set Ω := fun M => {ω | Kl ω ≤ 1 / ((M : ℝ) + 1)} with hSdef
      have hSm : ∀ M, MeasurableSet (S M) := fun M => measurableSet_le hKlm measurable_const
      have hSanti : Antitone S := by
        intro M M' hMM' ω hω
        simp only [hSdef, mem_ofPred_eq] at hω ⊢
        refine hω.trans ?_
        gcongr
      have hSinter : P (⋂ M, S M) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hKpos)
        simp only [mem_iInter, hSdef, mem_ofPred_eq] at hω
        simp only [mem_ofPred_eq, not_lt]
        exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hω
      have hSlim := tendsto_measure_iInter_atTop (μ := P) (fun M => (hSm M).nullMeasurableSet)
        hSanti ⟨0, measure_ne_top _ _⟩
      rw [hSinter] at hSlim
      filter_upwards [(tendsto_order.1 hSlim).2 _ (ENNReal.ofReal_pos.2 hε)] with M hM
      have hF : IsClosed {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)} :=
        isClosed_le (continuous_apply 0) continuous_const
      have hport := TendstoInDistribution.limsup_measure_preimage_closed_le hKlaw hF
      have hpre : (fun ω (i : Fin 1) =>
          limO Kl L ((fun _ : Fin 1 => (none : Option (FddTest 1 (T - 1)))) i) ω) ⁻¹'
          {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)} = S M := by
        ext ω
        simp [limO, hSdef]
      rw [hpre] at hport
      have hlt : limsup (fun k => N.P k ((fun ω (i : Fin 1) =>
          R k ((fun _ : Fin 1 => (none : Option (FddTest 1 (T - 1)))) i) ω) ⁻¹'
            {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)})) atTop < ENNReal.ofReal ε :=
        hport.trans_lt hM
      filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
      refine le_trans (measure_mono fun ω hω => ?_) hk.le
      have hω' : δ ≤ |stageMapD M (some q) (fun l => R k (q2 (some q) l) ω) -
          coordO h (some q) (molPolymer η (d k) (v k) (N.ξ k) T ω, Kk k ω)| := hω
      show R k none ω ≤ 1 / ((M : ℝ) + 1)
      by_contra hcon
      rw [not_le] at hcon
      have hRk : R k none ω = Kk k ω := by simp [hRdef, fintO]
      rw [hRk] at hcon
      have hK0 : 0 < Kk k ω := lt_trans (by positivity) hcon
      have : stageMapD M (some q) (fun l => R k (q2 (some q) l) ω) =
          coordO h (some q) (molPolymer η (d k) (v k) (N.ξ k) T ω, Kk k ω) := by
        simp only [stageMapD, hq2, hRdef, Option.elim, Matrix.cons_val_zero,
          Matrix.cons_val_one, fintO, mul_one, coordO]
        rw [max_eq_left hcon.le, mul_div_cancel_left₀ _ hK0.ne']
      rw [this, sub_self, abs_zero] at hω'
      exact absurd hω' (not_le.2 hδ)
  · intro k j
    cases j with
    | none => exact hKkm k
    | some q => exact (measurable_fintO h (hpolk k) (some q)).aemeasurable

omit [IsProbabilityMeasure P] in
/-- A family that converges in probability as `ς → 0⁺` and is almost everywhere measurable for
small `ς` agrees eventually with a family that is almost everywhere measurable for every `ς`. -/
theorem exists_aemeasurable_congr {f : ℝ → Ω → ℝ} {g : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ ς, 0 < ς → ς < c → AEMeasurable (f ς) P)
    (hfg : TendstoInMeasure P f (𝓝[>] 0) g) :
    ∃ f' : ℝ → Ω → ℝ, (∀ ς, AEMeasurable (f' ς) P) ∧ (∀ᶠ ς in 𝓝[>] 0, f' ς = f ς) ∧
      TendstoInMeasure P f' (𝓝[>] 0) g := by
  classical
  refine ⟨fun ς => if 0 < ς ∧ ς < c then f ς else 0, fun ς => ?_, ?_, ?_⟩
  · by_cases hς : 0 < ς ∧ ς < c
    · simp only [hς, and_self, ↓reduceIte]
      exact hf ς hς.1 hς.2
    · simp only [hς, ↓reduceIte]
      exact aemeasurable_const
  · have h1 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
    have h2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς < c := nhdsWithin_le_nhds (gt_mem_nhds hc)
    filter_upwards [h1, h2] with ς a b
    simp only [a, b, and_self, ↓reduceIte]
  · have h1 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
    have h2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς < c := nhdsWithin_le_nhds (gt_mem_nhds hc)
    refine hfg.congr' ?_ EventuallyEq.rfl
    filter_upwards [h1, h2] with ς a b
    simp only [a, b, and_self, ↓reduceIte]
    exact EventuallyEq.rfl

/-- **The ratios converge in probability**: `N^ς(ψ)/N^ς(1) → L_q / K^Z` as `ς → 0⁺`. -/
public theorem tendstoInMeasure_gapRatio (H : Hyp η C₀ N d v P Z T)
    {L : FddTest 1 (T - 1) → Ω → ℝ}
    (hL : ∀ q, TendstoInMeasure P (fun ς => gapIntegral Z 1 ς q.t q.ψ) (𝓝[>] 0) (L q))
    (q : FddTest 1 (T - 1)) :
    TendstoInMeasure P (gapRatio Z 1 q) (𝓝[>] 0)
      (fun ω => L q ω / (flowKernel Z 1 0 T 0 0 ω).toReal) := by
  have hgap : ∀ ς, ς < minGap q.t → ∀ i : Fin (q.m + 1), ς < q.t i.succ - q.t i.castSucc :=
    fun ς hς i => lt_of_lt_of_le hς (minGap_le q.t i)
  obtain ⟨f, hfm, hfe, hf⟩ := exists_aemeasurable_congr (minGap_pos q.strictMono)
    (fun ς hς hςc => aemeasurable_gapLimit H (gapIdx q.strictMono hς (hgap ς hςc) q.ψ)) (hL q)
  obtain ⟨g, hgm, hge, hg⟩ := exists_aemeasurable_congr (minGap_pos q.strictMono)
    (fun ς hς hςc => aemeasurable_gapLimit H (gapIdx q.strictMono hς (hgap ς hςc)
      (oneTest q.m)))
    (tendstoInMeasure_gap_kernel' H q.strictMono q.first q.last)
  have hdiv := tendstoInMeasure_div hfm hgm hf hg (H.kpos.mono fun ω hω => hω.ne')
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [hfe, hge] with ς h1 h2
  refine Eventually.of_forall fun ω => ?_
  simp only [h1, h2, gapRatio]
  rfl

/-- **The polymer of a limit flow at the smoothing time `1`**: under `Hyp`, `Z` has a polymer at
`(1, T)`. -/
public theorem exists_isPolymerOf_one (H : Hyp η C₀ N d v P Z T) (h : (1 : ℝ) ≤ T - 1) :
    ∃ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z 1 T h Pol := by
  have hT := H.two_lt
  choose L hL using H.cm1
  -- the growth sizes are bounded in the window
  obtain ⟨B, R, -, -, hB⟩ := BoundedRadiiProof.bounded_growth η C₀ (max 1 T) H.one_le
    (le_max_left _ _)
  have hA : ∀ k, twoEndedGrowthSize η (d k) (v k) (N.P k) (N.ξ k) T ≤ B := fun k =>
    (hB (N.white k) (H.window k) T ⟨hT.le, by
      have := le_max_right 1 T
      linarith⟩).1
  have htight := tight_molPolymer η N d v (fun k => (H.window k).d_pos)
    (fun k => (H.window k).v_pos) h hT hA
  have hratio := fddTendsto_ratio H h hL
  refine exists_isPolymerOf_of_approx Z h (by linarith)
    (fun q ω => L q ω / (flowKernel Z 1 0 T 0 0 ω).toReal) (tendstoInMeasure_gapRatio H hL)
    N.P (fun k => molPolymer η (d k) (v k) (N.ξ k) T) htight ?_
  intro n q
  exact hratio n fun i => some (q i)

end KPZ.SHF.PolymerApprox
