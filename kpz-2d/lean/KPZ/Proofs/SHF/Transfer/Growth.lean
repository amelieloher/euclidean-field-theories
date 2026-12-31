module

public import KPZ.Proofs.SHF.Transfer.Sequence
public import KPZ.Proofs.SHF.Transfer.Limits
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Strong.TheoremA
import KPZ.Proofs.Strong.Velocity
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Proposition 2.4(ii), (iii), (v) of the SHF paper

Source: `paper-shf/sections/02-setting.tex:185-193` (Proposition 2.4(ii), (iii), (v)), proof at
`02-setting.tex:199-209`:

"For the equation in units of `R_*`, (iii) is [ALstrong, Theorem A], ..., (v) is
[ALstrong, Corollary 5.21] ... We pass to the limit `v → 0`.
(ii) ... The bound by `CA_*(T)` is the limit of `|E[G_T] - γ(v)T| ≤ CA_v(T)` [ALstrong,
Corollary 5.21], and `-C ≤ γ(v) ≤ -c` by [ALstrong, Corollary 5.22].
(iii) By (i) the inequalities for `A_v` pass to the limit for `T ≥ S ≥ 2`, and `A_v(S) = A_*(S) = 1`
for `1 ≤ S < 2`.
(v) Let `λ > 0`. By (i) and (ii), `γ(v)T + zA_v(T) ≥ γ_*T + zA_*(T) - λ` for small `v`, so that
`P[G_T ≥ γ_*T + zA_*(T) - λ] ≥ e^{-C(1+z)²}`. This event is closed, so the bound holds for `G^*_T`,
and we let `λ → 0`."

Lean inputs, all in units of `R_*` for `0 < v ≤ 1` (`Strong.starWindow`):
[ALstrong, Lemma 5.2] = `exists_deficit_bound` (Lemma 9.3 of the original paper); [ALstrong, Corollary 5.21] =
`KPZ.meanAndHighValues` (Corollary 9.18 of the original paper); [ALstrong, Corollary 5.22] =
`Strong.negativeVelocity`; [ALstrong, Theorem A] = `Strong.theoremA`. The limits along the
sequence are Proposition 2.4(i) (`tendsto_meanHeight`, `tendsto_twoEndedGrowthSize`,
`tendsto_velocity`), which need Lemma 2.3(d) (`KernelLimit.partMoments.Stmt`, hypothesis).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.Transfer

/-- Continuity from above: if `a ≤ P[c - λ ≤ Y]` for every `λ > 0`, then `a ≤ P[c ≤ Y]`. -/
public theorem le_measure_of_forall_pos {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsFiniteMeasure Q] {V : W → ℝ} (hV : Measurable V) {a : ℝ≥0∞} {c : ℝ}
    (h : ∀ lam : ℝ, 0 < lam → a ≤ Q {ω | c - lam ≤ V ω}) : a ≤ Q {ω | c ≤ V ω} := by
  set s : ℕ → Set W := fun n => {ω | c - 1 / ((n : ℝ) + 1) ≤ V ω}
  have hs : ∀ n, NullMeasurableSet (s n) Q := fun n =>
    (measurableSet_le measurable_const hV).nullMeasurableSet
  have hanti : Antitone s := by
    intro n m hnm ω (hω : c - 1 / ((m : ℝ) + 1) ≤ V ω)
    show c - 1 / ((n : ℝ) + 1) ≤ V ω
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    linarith
  have hlim := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top _ _⟩
  have hinter : (⋂ n, s n) = {ω | c ≤ V ω} := by
    ext ω
    simp only [s, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hω
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      linarith [hω n]
    · intro hω n
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hinter] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => h _ (by positivity))

/-- The size `A(T)` of paper 2 converges to `A_*(T)` for every `T`. -/
public theorem tendsto_size (hd : KernelLimit.partMoments.Stmt) {η : Mollifier} {v : ℕ → ℝ}
    {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Flow Ω} (h : RefSeqLimit η v N P Z) (T : ℝ) :
    Tendsto (fun k => Strong.size η (v k) (N.P k) (N.ξ k) T) atTop (𝓝 (flowSize P Z 1 T)) := by
  rcases lt_or_ge T 2 with hT2 | hT2
  · rw [flowSize_of_le_two P Z hT2.le]
    have : ∀ k, Strong.size η (v k) (N.P k) (N.ξ k) T = 1 := fun k => by
      unfold Strong.size
      rw [ite_eq_left hT2]
    simp only [this]
    exact tendsto_const_nhds
  · refine (tendsto_twoEndedGrowthSize hd h T hT2).congr fun k => ?_
    rw [Strong.size_eq_twoEndedGrowthSize (N.white k).toIsWhiteNoise]
    rfl

/-- **Proposition 2.4(ii), (iii), (v)** for every reference limit point, given Lemma 2.3(d). -/
public theorem transfer_growth_of (hd : KernelLimit.partMoments.Stmt) (η : Mollifier) :
    ∃ δ T₀ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 2 ≤ T₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
      IsRefLimitPoint η P Z →
      (Tendsto (fun T : ℝ => (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P) / T) atTop
          (𝓝 (flowFreeEnergy P Z 1)) ∧
        -C ≤ flowFreeEnergy P Z 1 ∧ flowFreeEnergy P Z 1 ≤ -c ∧
        (∀ T : ℝ, 2 ≤ T →
          -C ≤ flowFreeEnergy P Z 1 * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ∧
          flowFreeEnergy P Z 1 * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ≤
            C * min (flowSize P Z 1 T) (T ^ (3 / 5 : ℝ)))) ∧
      (∀ S T : ℝ, 1 ≤ S → S ≤ T →
        C⁻¹ * (T / S) ^ δ ≤ flowSize P Z 1 T / flowSize P Z 1 S ∧
        flowSize P Z 1 T / flowSize P Z 1 S ≤ C * (T / S) ^ (1 / 2 - δ)) ∧
      (∀ T z : ℝ, T₀ ≤ T → 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
          P {ω | flowFreeEnergy P Z 1 * T + z * flowSize P Z 1 T ≤
            flowGain Z 1 0 T 0 0 ω}) := by
  obtain ⟨CD, hCD, hdef⟩ := exists_deficit_bound η
  obtain ⟨CM, TM, hCM, hmhv⟩ := KPZ.meanAndHighValues η (max 1 1) (le_max_left _ _)
  obtain ⟨CN, cN, hCN, hcN, hneg⟩ := Strong.NegativeVelocity.proof η 1 one_pos
  obtain ⟨δ, CA, hδ, hδ4, hCA, hthA⟩ := Strong.TheoremA.proof η 1 one_pos
  set C := max (max CD CM) (max CN CA) with hCdef
  have hCD' : CD ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM' : CM ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCN' : CN ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCA' : CA ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := hCD.trans_le hCD'
  refine ⟨δ, max TM 3, C, cN, hδ, hδ4, by linarith [le_max_right TM 3], hC, hcN, ?_⟩
  intro Ω _ P _ Z hZ
  obtain ⟨v, N, h⟩ := exists_refSeqLimit hZ
  have hγ := (tendsto_velocity hd h).1
  have hv1 := h.eventually_le_one
  -- the notation of the sequence
  set γk := fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) with hγk
  set γ := flowFreeEnergy P Z 1
  -- (ii)
  have hii : -C ≤ γ ∧ γ ≤ -cN := by
    have hb : ∀ᶠ k in atTop, -CN ≤ γk k ∧ γk k ≤ -cN := by
      filter_upwards [hv1] with k hk
      exact (hneg (N.Ω k) (N.P k) (N.ξ k) (N.white k).toIsWhiteNoise (v k) (h.1 k) hk).2
    exact ⟨(neg_le_neg hCN').trans (ge_of_tendsto hγ (hb.mono fun k hk => hk.1)),
      le_of_tendsto hγ (hb.mono fun k hk => hk.2)⟩
  have hiiT : ∀ T : ℝ, 2 ≤ T →
      -C ≤ γ * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ∧
      γ * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ≤ C * min (flowSize P Z 1 T) (T ^ (3 / 5 : ℝ)) := by
    intro T hT
    have hlim : Tendsto (fun k => γk k * T - meanHeight η (refCutoff (v k)) (v k) (N.P k)
        (N.ξ k) T) atTop (𝓝 (γ * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P)) :=
      (hγ.mul_const T).sub (tendsto_meanHeight hd h T hT)
    have hAlim := tendsto_twoEndedGrowthSize hd h T hT
    have hb : ∀ᶠ k in atTop,
        -CD ≤ γk k * T - meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T ∧
        γk k * T - meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T ≤
          CD * T ^ (3 / 5 : ℝ) ∧
        γk k * T - meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T ≤
          CM * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T := by
      filter_upwards [hv1] with k hk
      obtain ⟨h1, h2, -⟩ := (hdef (N.Ω k) (N.P k) (N.ξ k) (N.white k) (v k) (h.1 k) hk).2 T hT
      have h3 := (hmhv (N.Ω k) (N.P k) (N.ξ k) (N.white k) (refCutoff (v k)) (v k)
        (Strong.starWindow 1 (v k) (h.1 k) hk).2.1 T hT).1
      exact ⟨h1, h2, (le_abs_self _).trans h3⟩
    have l1 := ge_of_tendsto hlim (hb.mono fun k hk => hk.1)
    have l2 := le_of_tendsto hlim (hb.mono fun k hk => hk.2.1)
    have l3 := le_of_tendsto_of_tendsto hlim (hAlim.const_mul CM) (hb.mono fun k hk => hk.2.2)
    have hT1 : 0 ≤ T ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hA1 := one_le_flowSize P Z 1 T
    refine ⟨(neg_le_neg hCD').trans l1, ?_⟩
    rw [mul_min_of_nonneg _ _ hC.le]
    exact le_min (l3.trans (mul_le_mul_of_nonneg_right hCM' (by linarith)))
      (l2.trans (mul_le_mul_of_nonneg_right hCD' hT1))
  -- (iii)
  have hiii : ∀ S T : ℝ, 1 ≤ S → S ≤ T →
      C⁻¹ * (T / S) ^ δ ≤ flowSize P Z 1 T / flowSize P Z 1 S ∧
      flowSize P Z 1 T / flowSize P Z 1 S ≤ C * (T / S) ^ (1 / 2 - δ) := by
    intro S T hS hST
    have hlim : Tendsto (fun k => Strong.size η (v k) (N.P k) (N.ξ k) T /
        Strong.size η (v k) (N.P k) (N.ξ k) S) atTop
        (𝓝 (flowSize P Z 1 T / flowSize P Z 1 S)) :=
      (tendsto_size hd h T).div (tendsto_size hd h S)
        (by linarith [one_le_flowSize P Z 1 S])
    have hb : ∀ᶠ k in atTop,
        CA⁻¹ * (T / S) ^ δ ≤ Strong.size η (v k) (N.P k) (N.ξ k) T /
          Strong.size η (v k) (N.P k) (N.ξ k) S ∧
        Strong.size η (v k) (N.P k) (N.ξ k) T / Strong.size η (v k) (N.P k) (N.ξ k) S ≤
          CA * (T / S) ^ (1 / 2 - δ) := by
      filter_upwards [hv1] with k hk
      exact hthA (N.Ω k) (N.P k) (N.ξ k) (N.white k).toIsWhiteNoise (v k) (h.1 k) hk S T hS hST
    have hTS : 0 ≤ T / S := div_nonneg (by linarith) (by linarith)
    have hCinv : C⁻¹ ≤ CA⁻¹ := inv_anti₀ (by linarith) hCA'
    refine ⟨le_trans (mul_le_mul_of_nonneg_right hCinv (Real.rpow_nonneg hTS _))
      (ge_of_tendsto hlim (hb.mono fun k hk => hk.1)), le_trans
      (le_of_tendsto hlim (hb.mono fun k hk => hk.2))
      (mul_le_mul_of_nonneg_right hCA' (Real.rpow_nonneg hTS _))⟩
  -- (v)
  have hvv : ∀ T z : ℝ, max TM 3 ≤ T → 0 ≤ z →
      ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
        P {ω | γ * T + z * flowSize P Z 1 T ≤ flowGain Z 1 0 T 0 0 ω} := by
    intro T z hT hz
    have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
    have hT2 : 2 < T := by linarith
    have hTM : TM ≤ T := (le_max_left _ _).trans hT
    set q := tripleOne T hT2
    -- the law of the gains converges
    have hL : LawConv N.P (fun k => twoEndedHeight η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0) P
        (flowGain Z 1 0 T 0 0) := by
      refine LawConv.congr_ae (X := fun k => smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
        q.1.1 q.1.2.1 q.1.2.2 0 0) (Y := flowGain Z q.1.1 q.1.2.1 q.1.2.2 0 0)
        (fun f hf ⟨B, hB⟩ => tendsto_integral_bdd hd h q 0 0 hf hB) (fun k => ?_)
        EventuallyEq.rfl
      exact (ae_smoothedGain_one_eq (show 0 < refCutoff (v k) from Real.exp_pos _) (h.1 k).le
        (N.white k).toIsWhiteNoise hT2.le).mono fun ω hω => hω 0 0
    have hXm : ∀ k, Measurable (twoEndedHeight η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0) :=
      fun k => (Foundations.twoEndedConvex η (refCutoff (v k)) (v k) ⊤ (Real.exp_pos _)
        (h.1 k).le le_top (N.Ω k) (N.P k) (N.ξ k) (N.white k).toIsWhiteNoise 0 T
        (by linarith)).2.1 0 0
    have hYm := measurable_flowGain h.2.2.1 1 0 T 0 0
    set c := γ * T + z * flowSize P Z 1 T
    have hclim : Tendsto (fun k => γk k * T + z * twoEndedGrowthSize η (refCutoff (v k)) (v k)
        (N.P k) (N.ξ k) T) atTop (𝓝 c) :=
      (hγ.mul_const T).add ((tendsto_twoEndedGrowthSize hd h T hT2.le).const_mul z)
    have hexp : Real.exp (-C * (1 + z) ^ 2) ≤ Real.exp (-(CM * (1 + z) ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hCM' (sq_nonneg (1 + z))
      linarith
    refine le_measure_of_forall_pos hYm fun lam hlam => ?_
    have hstep := hL.le_measure_Ici (fun k => (hXm k).aemeasurable) hYm.aemeasurable
      (c := c - lam / 2) (half_pos hlam) (a := ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2))) ?_
    · simpa only [sub_sub, add_halves] using hstep
    filter_upwards [hv1, hclim.eventually (lt_mem_nhds (by linarith : c - lam / 2 < c))]
      with k hk hck
    have h4 := (hmhv (N.Ω k) (N.P k) (N.ξ k) (N.white k) (refCutoff (v k)) (v k)
      (Strong.starWindow 1 (v k) (h.1 k) hk).2.1 T hT2.le).2 hTM z hz
    refine (ENNReal.ofReal_le_ofReal (hexp.trans h4)).trans ?_
    rw [ofReal_measureReal]
    exact measure_mono fun ω (hω : _ < _) => show c - lam / 2 ≤ _ by
      linarith
  exact ⟨⟨(tendsto_velocity hd h).2, hii.1.trans le_rfl, hii.2, hiiT⟩, hiii, hvv⟩

end KPZ.SHF.Transfer
