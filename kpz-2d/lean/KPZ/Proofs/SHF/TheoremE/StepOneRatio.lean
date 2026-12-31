module

public import KPZ.Proofs.SHF.TheoremE.StepOne
import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Theorem E(a), Step 1 after normalisation: `(∫ g_j d𝐏^{v_k}_T, K_k) → (∫ g_j d𝐏_T, K)` in fdd law

Source: `paper-shf/sections/07-polymer.tex:49-51` (end of Step 1): "Since `N^0(1) = K^1_{0,T}(0,0)`
and `N^*(1) = K^{Z₀,1}_{0,T}(0,0) > 0` almost surely, the ratios converge jointly with the kernel."

From `fddTendsto_stepOne_raw` (the products `K_k ∫ g_j d𝐏^{v_k}_T`) we pass to the ratios by the
continuous maps `(x, y) ↦ y / max(x, δ)` and let `δ → 0` (Billingsley, Theorem 3.2,
`fddTendsto_of_approx`): the error is at most `P_k[K_k ≤ δ]`, whose `limsup` is at most
`P[K^{Z₀} ≤ δ]` (portmanteau), and this tends to zero since `K^{Z₀} > 0` almost surely.

The coordinates `coord h j (μ, y)` are `y` for `j = none` and `∫ g_q dμ` for `j = some q`; they are
the coordinates of the Stone–Weierstrass argument of Step 4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof

variable {T : ℝ}

/-- The coordinates of Step 4 on `𝒫(𝒞) × ℝ`: the second component for `none`, `∫ g_q dμ` for a
test `q`. -/
@[expose] public noncomputable def coord (h : (1 : ℝ) ≤ T - 1) :
    Option (CylTest T) → ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ → ℝ
  | none, p => p.2
  | some q, p => cylInt h p.1 (some q)

/-- The stage maps `(x, y) ↦ y / max(x, δ_M)` (and `x` for the kernel). -/
noncomputable def stageMap (M : ℕ) (j : Option (CylTest T)) (z : Fin 2 → ℝ) : ℝ :=
  j.elim (z 0) fun _ => z 1 / max (z 0) (1 / ((M : ℝ) + 1))

theorem continuous_stageMap (M : ℕ) (j : Option (CylTest T)) : Continuous (stageMap M j) := by
  cases j with
  | none => exact continuous_apply 0
  | some q =>
    refine (continuous_apply 1).div ((continuous_apply 0).max continuous_const) fun z => ?_
    exact (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'

/-- **Step 1 of Theorem E(a)**: along the sequence of a reference limit point `Z₀` with a polymer
`𝐏_T`, the coordinates `(∫ g_j d𝐏^{v_k}_T)_j` and `K^1_{0,T}(0,0)` converge jointly in
finite-dimensional law to `(∫ g_j d𝐏_T)_j` and `K^{Z₀,1}_{0,T}(0,0)`. -/
public theorem fddTendsto_stepOne (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀)
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1))}
    (hPol : IsPolymerOf P Z₀ 1 T h Pol) :
    FddTendsto N.P
      (fun k j ω => coord h j (mollifiedPolymer η (v k) (N.ξ k) T ω,
        heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal)) P
      (fun j ω => coord h j (Pol ω, (flowKernel Z₀ 1 0 T 0 0 ω).toReal)) := by
  set Kk : ∀ k, N.Ω k → ℝ := fun k ω =>
    heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal with hKkdef
  set Kl : Ω → ℝ := fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal with hKldef
  have hraw := fddTendsto_stepOne_raw η v hv hv0 N hZ₀ hflow hT h hPol
  set R : ∀ k, Option (CylTest T) → N.Ω k → ℝ := fun k j ω =>
    Kk k ω * cylInt h (mollifiedPolymer η (v k) (N.ξ k) T ω) j with hRdef
  set Rl : Option (CylTest T) → Ω → ℝ := fun j ω => Kl ω * cylInt h (Pol ω) j with hRldef
  set q2 : Option (CylTest T) → Fin 2 → Option (CylTest T) := fun j => ![none, j] with hq2
  have hKlm : Measurable Kl := measurable_flowKernel_toReal hZ₀.1 hT
  have hpolk : ∀ k, Measurable (mollifiedPolymer η (v k) (N.ξ k) T) := fun k =>
    measurable_mollifiedPolymer (hv k) (N.white k).toIsWhiteNoise hT.le
  have hKkm : ∀ k, AEMeasurable (Kk k) (N.P k) := fun k =>
    ((measurable_pi_apply 0).comp_aemeasurable
      ((hraw 1 fun _ => none).forall_aemeasurable k)).congr
      (ae_of_all _ fun ω => by simp [hRdef, cylInt])
  have hRlm : ∀ j, Measurable (Rl j) := fun j => hKlm.mul (measurable_cylInt h hPol.1 j)
  -- the law of the kernels
  have hKlaw := hraw 1 fun _ => none
  have hKpos := ae_flowKernel_pos hv hv0 hZ₀ hflow hT
  refine fddTendsto_of_approx (fun M k j ω => stageMap M j fun l => R k (q2 j l) ω)
    (fun M j ω => stageMap M j fun l => Rl (q2 j l) ω) _ _
    (fun M => fddTendsto_of_repr hraw (fun _ => 2) q2 (stageMap M)
      (continuous_stageMap M)) ?_ ?_ ?_
  · -- the limits of the stages converge almost surely
    refine fddTendsto_of_ae_tendsto (fun M j => ((continuous_stageMap M j).measurable.comp
      (Measurable.of_eval fun l => hRlm (q2 j l))).aemeasurable) fun j => ?_
    cases j with
    | none =>
      refine ae_of_all _ fun ω => ?_
      simp [stageMap, hq2, hRldef, cylInt, coord, Kl]
    | some q =>
      filter_upwards [hKpos] with ω hω
      have hev : ∀ᶠ M : ℕ in atTop, 1 / ((M : ℝ) + 1) < Kl ω :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with M hM
      simp only [stageMap, hq2, hRldef, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
        cylInt, mul_one, coord]
      rw [max_eq_left hM.le, mul_div_cancel_left₀ _ hω.ne']
  · intro j δ hδ ε hε
    cases j with
    | none =>
      refine Eventually.of_forall fun M => Eventually.of_forall fun k => ?_
      have : {ω | δ ≤ |stageMap (T := T) M none (fun l => R k (q2 none l) ω) -
          coord h none (mollifiedPolymer η (v k) (N.ξ k) T ω, Kk k ω)|} = ∅ := by
        ext ω
        simp only [stageMap, hq2, hRdef, Option.elim, Matrix.cons_val_zero, cylInt, mul_one,
          coord, sub_self, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      -- the sets `{K ≤ δ_M}` and their probabilities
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
      -- portmanteau for the closed set `{x ≤ δ_M}`
      have hF : IsClosed {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)} :=
        isClosed_le (continuous_apply 0) continuous_const
      have hport := TendstoInDistribution.limsup_measure_preimage_closed_le hKlaw hF
      have hpre : (fun ω (i : Fin 1) => Rl ((fun _ : Fin 1 => (none : Option (CylTest T))) i) ω) ⁻¹'
          {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)} = S M := by
        ext ω
        simp [hRldef, cylInt, hSdef]
      rw [hpre] at hport
      have hlt : limsup (fun k => N.P k ((fun ω (i : Fin 1) =>
          R k ((fun _ : Fin 1 => (none : Option (CylTest T))) i) ω) ⁻¹'
            {z : Fin 1 → ℝ | z 0 ≤ 1 / ((M : ℝ) + 1)})) atTop < ENNReal.ofReal ε :=
        hport.trans_lt hM
      filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
      refine le_trans (measure_mono fun ω hω => ?_) hk.le
      have hω' : δ ≤ |stageMap M (some q) (fun l => R k (q2 (some q) l) ω) -
          coord h (some q) (mollifiedPolymer η (v k) (N.ξ k) T ω, Kk k ω)| := hω
      show R k none ω ≤ 1 / ((M : ℝ) + 1)
      by_contra hcon
      rw [not_le] at hcon
      have hRk : R k none ω = Kk k ω := by simp [hRdef, cylInt]
      rw [hRk] at hcon
      have hK0 : 0 < Kk k ω := lt_trans (by positivity) hcon
      have : stageMap M (some q) (fun l => R k (q2 (some q) l) ω) =
          coord h (some q) (mollifiedPolymer η (v k) (N.ξ k) T ω, Kk k ω) := by
        simp only [stageMap, hq2, hRdef, Option.elim, Matrix.cons_val_zero,
          Matrix.cons_val_one, cylInt, mul_one, coord]
        rw [max_eq_left hcon.le, mul_div_cancel_left₀ _ hK0.ne']
      rw [this, sub_self, abs_zero] at hω'
      exact absurd hω' (not_le.2 hδ)
  · intro k j
    cases j with
    | none => exact hKkm k
    | some q => exact (measurable_cylInt h (hpolk k) (some q)).aemeasurable

end KPZ.SHF.TheoremEProof
