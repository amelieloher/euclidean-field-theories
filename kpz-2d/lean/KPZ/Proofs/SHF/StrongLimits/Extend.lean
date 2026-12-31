module

public import KPZ.Statements.SHF.StrongLimits
public import KPZ.Statements.Sec11.LimitInstances
public import KPZ.Proofs.SHF.StrongLimits.Diagonal
import KPZ.Proofs.SHF.StrongLimits.Modulus
import KPZ.Proofs.SHF.Tools.ApproxInLaw
public import KPZ.Proofs.Foundations.LimitExtraction.WeightedCompactOpenMetric
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Theorem F(a) of the SHF paper: from rational lists to all lists

Source: `paper-shf/sections/07-polymer.tex:162-166` (proof of Theorem F(a)): "Let now `𝐭` be any
finite list, and `𝐭^j` lists of dyadic times of the same length that converge to `𝐭`. By Lemma
7.4 with `x = x'` and `y = y'`, for every `q`,
`lim_j limsup_k E[min{1, sup_{B_q × B_q} |𝓛^{*,T_k}_𝐭 - 𝓛^{*,T_k}_{𝐭^j}|}] = 0`, and
`𝓛_{𝐭^j} → 𝓛_𝐭` almost surely, since `𝓛` is continuous in `(s,t,x,y)`. By [Billingsley, Theorem
3.2], `𝓛^{*,T_k}_𝐭 → 𝓛_𝐭` in law."

Lean form. The metric on `C(ℝ⁴)` is the weighted compact-open metric of
`Foundations.weightedCompactOpenMetric` (its uniformity is that of compact convergence, which is
all that is used: `kmetric_lt`). The approximating lists are rational (`ratPair`), with
`s^j_i < s_i < t_i < t^j_i` and `|s^j_i - s_i|, |t^j_i - t_i| < 1/(j+1)`. The Billingsley
condition is checked in the form `P[δ ≤ dist] ≤ ε` with Markov's inequality for the `L¹` bound of
Lemma 7.4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal Uniformity

namespace KPZ.SHF.StrongLimitsProof

/-- A metric on `C(ℝ⁴)` for the compact-open topology (with the uniformity of compact
convergence). -/
@[reducible, expose] public noncomputable def kmetric : PseudoMetricSpace KernelSlice :=
  let h := Foundations.weightedCompactOpenMetric (Plane × Plane)
    (CompactExhaustion.choice (Plane × Plane))
  (Classical.choose h).toPseudoMetricSpace.replaceUniformity
    (congrArg (@uniformity KernelSlice) (Classical.choose_spec h).1).symm

/-- Closeness on a large ball gives closeness for `kmetric`. -/
public theorem kmetric_lt {δ : ℝ} (hδ : 0 < δ) : ∃ R ε : ℝ, 0 < ε ∧ ∀ f g : KernelSlice,
    (∀ z : Plane × Plane, ‖z‖ ≤ R → |f z - g z| < ε) → @dist _ kmetric.toDist f g < δ := by
  let _ : PseudoMetricSpace KernelSlice := kmetric
  have hU : {p : KernelSlice × KernelSlice | dist p.1 p.2 < δ} ∈ 𝓤 KernelSlice :=
    Metric.dist_mem_uniformity hδ
  obtain ⟨⟨K, U⟩, ⟨hK, hU'⟩, hsub⟩ :=
    (ContinuousMap.hasBasis_compactConvergenceUniformity (α := Plane × Plane) (β := ℝ)).mem_iff.1 hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU'
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, ε, hε, fun f g hfg => ?_⟩
  refine (show (f, g) ∈ {p : KernelSlice × KernelSlice | dist p.1 p.2 < δ} from
    hsub (fun x hx => hεU ?_))
  change dist (f x) (g x) < ε
  rw [Real.dist_eq]
  exact hfg x (by simpa using hR hx)

/-- `𝓛_{s,t}` is continuous in `(s,t)`. -/
public theorem continuous_kernelSlice_times (L : Landscape) :
    Continuous fun st : OrderedTimes => kernelSlice L st := by
  have he : (fun st : OrderedTimes => kernelSlice L st) = ⇑(ContinuousMap.curry L) := by
    funext st
    ext z
    rfl
  rw [he]
  exact (ContinuousMap.curry L).continuous

/-- `𝓛 ↦ 𝓛_{s,t}` is continuous. -/
public theorem continuous_kernelSlice (st : OrderedTimes) :
    Continuous fun L : Landscape => kernelSlice L st :=
  ContinuousMap.continuous_precomp _

/-- **Theorem F(a), all lists**: convergence at rational lists and Lemma 7.4 give convergence at
every list. -/
public theorem flow_tendsto_of_rational (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → Landscape × LimitHeight}
    (hW : Measurable W)
    (hrat : ∀ m : ℕ, TendstoInDistribution
      (fun k ω (i : Fin m) => flowLandscape P Z₀ (T k) (ratPair i) ω) atTop
      (fun ω i => kernelSlice (W ω).1 (ratPair i)) (fun _ => P) P')
    (n : ℕ) (st : Fin n → OrderedTimes) :
    TendstoInDistribution (fun k ω i => flowLandscape P Z₀ (T k) (st i) ω) atTop
      (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P' := by
  -- rational lists
  have hcode : ∀ c : Fin n → ℕ, TendstoInDistribution
      (fun k ω i => flowLandscape P Z₀ (T k) (ratPair (c i)) ω) atTop
      (fun ω i => kernelSlice (W ω).1 (ratPair (c i))) (fun _ => P) P' := by
    intro c
    have hc : ∀ i, c i < Finset.univ.sup c + 1 := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    exact (hrat (Finset.univ.sup c + 1)).continuous_comp
      (g := fun (f : Fin (Finset.univ.sup c + 1) → KernelSlice) i => f ⟨c i, hc i⟩)
      (continuous_pi fun i => continuous_apply _)
  -- the rational approximations
  have hq : ∀ (M : ℕ) (i : Fin n), ∃ a b : ℚ, (st i).1.1 - 1 / ((M : ℝ) + 1) < a ∧
      (a : ℝ) < (st i).1.1 ∧ (st i).1.2 < b ∧ (b : ℝ) < (st i).1.2 + 1 / ((M : ℝ) + 1) := by
    intro M i
    have hM : 0 < 1 / ((M : ℝ) + 1) := by positivity
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (st i).1.1 - 1 / ((M : ℝ) + 1) < (st i).1.1
      by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show (st i).1.2 < (st i).1.2 + 1 / ((M : ℝ) + 1)
      by linarith)
    exact ⟨a, b, ha1, ha2, hb1, hb2⟩
  choose a b ha1 ha2 hb1 hb2 using hq
  have hab : ∀ M i, (a M i : ℝ) < b M i := fun M i => (ha2 M i).trans ((st i).2.trans (hb1 M i))
  let c : ℕ → Fin n → ℕ := fun M i => Encodable.encode (a M i, b M i)
  have hcst : ∀ M i, ratPair (c M i) = ⟨((a M i : ℝ), (b M i : ℝ)), hab M i⟩ :=
    fun M i => ratPair_encode _ _ _
  let _ : PseudoMetricSpace KernelSlice := kmetric
  -- the limit is measurable
  have hZm : AEMeasurable (fun ω (i : Fin n) => kernelSlice (W ω).1 (st i)) P' :=
    (Measurable.of_eval fun i =>
      (continuous_kernelSlice (st i)).measurable.comp (measurable_fst.comp hW)).aemeasurable
  -- `𝓛_{𝐭^M} → 𝓛_𝐭` everywhere
  have hX' : TendstoInDistribution (fun M ω (i : Fin n) => kernelSlice (W ω).1 (ratPair (c M i)))
      atTop (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P') P' := by
    refine tendstoInDistribution_of_ae_tendsto (fun M => (hcode (c M)).aemeasurable_limit) hZm
      (Eventually.of_forall fun ω => tendsto_pi_nhds.2 fun i => ?_)
    refine ((continuous_kernelSlice_times (W ω).1).tendsto (st i)).comp ?_
    rw [show (fun M => ratPair (c M i)) = fun M => ⟨((a M i : ℝ), (b M i : ℝ)), hab M i⟩ from
      funext fun M => hcst M i]
    refine tendsto_subtype_rng.2 ?_
    have h0 : Tendsto (fun M : ℕ => 1 / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine Prod.tendsto_iff _ _ |>.2 ⟨?_, ?_⟩
    · have hl : Tendsto (fun M : ℕ => (st i).1.1 - 1 / ((M : ℝ) + 1)) atTop (𝓝 (st i).1.1) := by
        simpa using (tendsto_const_nhds (x := (st i).1.1)).sub h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun M => (ha1 M i).le) (fun M => (ha2 M i).le)
    · have hu : Tendsto (fun M : ℕ => (st i).1.2 + 1 / ((M : ℝ) + 1)) atTop (𝓝 (st i).1.2) := by
        simpa using (tendsto_const_nhds (x := (st i).1.2)).add h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun M => (hb1 M i).le) (fun M => (hb2 M i).le)
  refine tendstoInDistribution_of_approx
    (fun M k ω (i : Fin n) => flowLandscape P Z₀ (T k) (ratPair (c M i)) ω)
    (fun M ω (i : Fin n) => kernelSlice (W ω).1 (ratPair (c M i)))
    (fun k ω (i : Fin n) => flowLandscape P Z₀ (T k) (st i) ω)
    (fun ω (i : Fin n) => kernelSlice (W ω).1 (st i)) (fun M => hcode (c M)) hX' ?_
    (fun k => aemeasurable_flowList η hZ (T k) st)
  -- the condition of Billingsley's theorem, from Lemma 7.4
  intro δ hδ εt hεt
  obtain ⟨R, ε, hε, hRε⟩ := kmetric_lt hδ
  set q := max R 1 with hqdef
  have hq1 : 1 ≤ q := le_max_right _ _
  obtain ⟨δ₀, hδ₀, -, C, hC, hmod⟩ := KPZ.SHF.modulus η
  have hN : ∀ i, ∃ N : ℕ, 1 ≤ N ∧ 1 / (N : ℝ) ≤ (st i).1.2 - (st i).1.1 ∧
      (st i).1.2 - (st i).1.1 ≤ N := by
    intro i
    have hgap : 0 < (st i).1.2 - (st i).1.1 := sub_pos.2 (st i).2
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((st i).1.2 - (st i).1.1)
      (1 / ((st i).1.2 - (st i).1.1)))
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (le_max_of_le_left hgap.le) hN
    refine ⟨N, by exact_mod_cast hN0, ?_, (le_max_left _ _).trans hN.le⟩
    rw [div_le_iff₀ hN0]
    have := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ hgap] at this
    linarith
  choose N hN1 hN2 hN3 using hN
  let τ : ℕ → ℝ := fun M => 2 / ((M : ℝ) + 1)
  have hτpos : ∀ M, 0 < τ M := fun M => by positivity
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun M => ?_
    simp only [τ]
    ring
  have hτst : ∀ M i, |(st i).1.1 - (ratPair (c M i)).1.1| +
      |(st i).1.2 - (ratPair (c M i)).1.2| ≤ τ M := by
    intro M i
    rw [hcst M i]
    change |(st i).1.1 - a M i| + |(st i).1.2 - b M i| ≤ 2 / ((M : ℝ) + 1)
    rw [abs_of_pos (sub_pos.2 (ha2 M i)), abs_of_neg (sub_neg.2 (hb1 M i))]
    have h1 := ha1 M i
    have h2 := hb2 M i
    have : 2 / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := by ring
    linarith
  set ε' : ℝ := ε * εt / (2 * ((n : ℝ) + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  -- eventually in `M`: `τ_M ≤ 1/(2N)` and the bound of Lemma 7.4 is small
  have hsmall : ∀ i, ∀ᶠ M in atTop, τ M ≤ 1 / (2 * (N i : ℝ)) ∧
      C 1 (N i) * q ^ 2 * τ M ^ (δ₀ / 4) ≤ ε' := by
    intro i
    have hN0 : (0 : ℝ) < N i := by exact_mod_cast hN1 i
    have hp : Tendsto (fun M => C 1 (N i) * q ^ 2 * τ M ^ (δ₀ / 4)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (δ₀ / 4) (Or.inr (by positivity))).tendsto.comp
        hτ0).const_mul (C 1 (N i) * q ^ 2)
      rw [Real.zero_rpow (by positivity), mul_zero] at this
      exact this
    exact (hτ0.eventually (ge_mem_nhds (by positivity))).and
      (hp.eventually (ge_mem_nhds hε'))
  filter_upwards [eventually_all.2 hsmall] with M hM
  -- Lemma 7.4 for each coordinate
  have hlem : ∀ i, ∀ᶠ k in atTop, ∃ Mf : Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ x y x' y' : Plane, ‖x‖ ≤ q → ‖y‖ ≤ q → ‖x'‖ ≤ q → ‖y'‖ ≤ q →
        ‖x - x'‖ + ‖y - y'‖ ≤ τ M →
        |flowLandscape P Z₀ (T k) (st i) ω (x, y) -
          flowLandscape P Z₀ (T k) (ratPair (c M i)) ω (x', y')| ≤ Mf ω) ∧
      eLpNorm Mf (ENNReal.ofReal 1) P ≤
        ENNReal.ofReal (C 1 (N i) * q ^ 2 * τ M ^ (δ₀ / 4) + ε') := fun i =>
    hT.eventually (hmod Ω P Z₀ hZ (N i) q 1 (τ M) (hN1 i) hq1 le_rfl (hτpos M) (hM i).1 (st i)
      (ratPair (c M i)) (hN2 i) (hN3 i) (hτst M i) ε' hε')
  filter_upwards [eventually_all.2 hlem] with k hk
  choose Mf hMf hMfn using hk
  rw [ENNReal.ofReal_one] at hMfn
  have hMm : ∀ i, AEStronglyMeasurable (Mf i) P := fun i =>
    aestronglyMeasurable_of_eLpNorm_ne_top ((hMfn i).trans_lt ENNReal.ofReal_lt_top).ne
  -- Markov's inequality
  have hmk : ∀ i, P {ω | ε ≤ Mf i ω} ≤ ENNReal.ofReal (εt / ((n : ℝ) + 1)) := by
    intro i
    have hint : ∫⁻ ω, ‖Mf i ω‖ₑ ∂P ≤ ENNReal.ofReal (ε * (εt / ((n : ℝ) + 1))) := by
      rw [← eLpNorm_one_eq_lintegral_enorm (hMm i)]
      refine (hMfn i).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := (hM i).2
      have : ε * (εt / ((n : ℝ) + 1)) = 2 * ε' := by
        rw [hε'def]
        field_simp
      linarith
    have hmark := mul_meas_ge_le_lintegral₀ (hMm i).aemeasurable.enorm (ENNReal.ofReal ε)
    have hsub : {ω | ε ≤ Mf i ω} ⊆ {ω | ENNReal.ofReal ε ≤ ‖Mf i ω‖ₑ} := fun ω hω => by
      change ε ≤ Mf i ω at hω
      change ENNReal.ofReal ε ≤ ‖Mf i ω‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
    have h2 : ENNReal.ofReal ε * P {ω | ε ≤ Mf i ω} ≤
        ENNReal.ofReal ε * ENNReal.ofReal (εt / ((n : ℝ) + 1)) := by
      refine le_trans ?_ ((hmark.trans hint).trans (le_of_eq (ENNReal.ofReal_mul hε.le)))
      gcongr
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hε).ne'
      ENNReal.ofReal_ne_top).1 h2
  -- the event of a large distance
  have hincl : {ω | δ ≤ dist (fun i => flowLandscape P Z₀ (T k) (ratPair (c M i)) ω)
      (fun i => flowLandscape P Z₀ (T k) (st i) ω)} ≤ᵐ[P] ⋃ i, {ω | ε ≤ Mf i ω} := by
    filter_upwards [ae_all_iff.2 hMf] with ω hω hδω
    change δ ≤ dist _ _ at hδω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    refine (not_lt.2 hδω) ((dist_pi_lt_iff hδ).2 fun i => hRε _ _ fun z hz => ?_)
    have hx : ‖z.1‖ ≤ q := (norm_fst_le z).trans (hz.trans (le_max_left _ _))
    have hy : ‖z.2‖ ≤ q := (norm_snd_le z).trans (hz.trans (le_max_left _ _))
    have h := hω i z.1 z.2 z.1 z.2 hx hy hx hy (by simpa using (hτpos M).le)
    rw [abs_sub_comm]
    exact h.trans_lt (hnot i)
  refine (measure_mono_ae hincl).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hmk i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end KPZ.SHF.StrongLimitsProof
