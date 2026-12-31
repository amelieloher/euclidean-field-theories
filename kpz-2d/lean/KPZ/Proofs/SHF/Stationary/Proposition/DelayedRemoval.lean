module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedClose
public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedLimit
import all KPZ.Proofs.SHF.Stationary.Proposition.DelayedClose
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedRemovalMoment
import KPZ.Proofs.SHF.Stationary.Proposition.CloseForm
import KPZ.Proofs.SHF.Stationary.Pieces
import KPZ.Proofs.SHF.Modulus.Kernel
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proposition 4.1 of the SHF paper, Step 6: the delayed-noise removal bound

`paper-shf/sections/04-stationary.tex:176-184` (the second bound of Step 6). For a stationary
solution, `0 < ς ≤ σ ≤ 1`, `3σ/2 ≤ t - s`, `g ≥ 0` in `C_c` and `0 < λ ≤ n`,
`P[|Γ_{0,ς} - Γ_{σ,ς+σ}| > λ] ≤ P[Γ_{σ,ς+σ} > n] + (n/λ)² C/(1 + log(2/σ))`
(`delayedRemovalBound`, the proposition `DelayedRemovalBound` of `DelayedClose.lean`): the
normalisation `e^{-F_{R²}(H_0,0)}` cancels in the ratio `Ξ = Γ_{0,ς}/Γ_{σ,ς+σ}`, whose mean
square distance to `1` is bounded by Theorem 3.1 for the delayed noise (`delay_moment`), and
`|Γ_{0,ς} - Γ_{σ,ς+σ}| = Γ_{σ,ς+σ} |Ξ - 1|` with Chebyshev's inequality (the argument of
`close_bound`).

`DelayedRemovalBound` is a `def` whose body is not exposed; this file imports `DelayedClose`
with `import all` to prove it.

With it, `second_limit`: the second limit of Proposition 4.1(iv), `ν_s •_ς Z_{s,t} → ν_t` vaguely
in probability as `ς → 0+` (`second_limit_of` with the bound discharged).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The integral of a nonnegative compactly supported continuous function which is not zero is
positive and finite (a copy of `lintegral_test_pos` of `Close.lean`, private there). -/
theorem delay_test_pos {g : C_c(Plane, ℝ)} (hg : ∀ x, 0 ≤ g x) (hg0 : g ≠ 0) :
    0 < ∫⁻ y, ENNReal.ofReal (g y) ∧ ∫⁻ y, ENNReal.ofReal (g y) < ⊤ := by
  have hi : Integrable g := (map_continuous g).integrable_of_hasCompactSupport g.hasCompactSupport
  refine ⟨?_, hi.lintegral_lt_top⟩
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (CompactlySupportedContinuousMap.ext h)
  have hpos := (map_continuous g).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) g.hasCompactSupport hg hx
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
    (map_continuous g).aestronglyMeasurable] at hpos
  exact pos_iff_ne_zero.2 fun h => by simp [h] at hpos

/-- The real inequality behind Chebyshev's step: if `0 < B ≤ n` and `λ < |A - B|`, then
`λ²/n² ≤ (A/B - 1)²` (a copy of `close_real` of `Close.lean`, private there). -/
theorem delay_close_real {A B lam n : ℝ} (hB : 0 < B) (hBn : B ≤ n) (hlam : 0 < lam)
    (h : lam < |A - B|) : lam ^ 2 / n ^ 2 ≤ (A / B - 1) ^ 2 := by
  have hn : 0 < n := hB.trans_le hBn
  have e : A / B - 1 = (A - B) / B := by field_simp
  have h2 : lam ^ 2 < (A - B) ^ 2 := by
    rw [← sq_abs (A - B)]
    exact pow_lt_pow_left₀ h hlam.le two_ne_zero
  rw [e, div_pow]
  calc lam ^ 2 / n ^ 2 ≤ (A - B) ^ 2 / n ^ 2 := by gcongr
    _ ≤ (A - B) ^ 2 / B ^ 2 := by gcongr

/-- **Chebyshev's step for values in `[0, ∞]`**: if `B ≤ n` and `λ < |A - B|` (real parts),
with `0 < λ ≤ n`, then `λ²/n² ≤ ((A/B) - 1)²`, where the degenerate cases (`A = ∞`, `B = 0`) give
`(0 - 1)² = 1`. -/
theorem delay_real_bound {A B : ℝ≥0∞} {lam n : ℝ} (hlam : 0 < lam) (hn : lam ≤ n)
    (hB : B ≤ ENNReal.ofReal n) (h : lam < |A.toReal - B.toReal|) :
    ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ ENNReal.ofReal (((A / B).toReal - 1) ^ 2) := by
  have hn0 : 0 < n := hlam.trans_le hn
  have hBt : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  by_cases h0 : (A / B).toReal = 0
  · rw [h0, zero_sub, neg_one_sq]
    refine ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).2 ?_)
    exact pow_le_pow_left₀ hlam.le hn 2
  have hAB : A / B ≠ ⊤ := fun h' => h0 (by rw [h', ENNReal.toReal_top])
  have hB0 : B ≠ 0 := by
    intro hB0
    rcases eq_or_ne A 0 with hA | hA
    · rw [hA, hB0, ENNReal.zero_div, ENNReal.toReal_zero] at h0
      exact h0 rfl
    · rw [hB0, ENNReal.div_zero hA] at hAB
      exact hAB rfl
  have hAt : A ≠ ⊤ := by
    intro hA
    rw [hA, ENNReal.top_div_of_ne_top hBt] at hAB
    exact hAB rfl
  rw [ENNReal.toReal_div]
  exact ENNReal.ofReal_le_ofReal (delay_close_real (ENNReal.toReal_pos hB0 hBt)
    (ENNReal.toReal_le_of_le_ofReal hn0.le hB) hlam h)

/-- **The second bound of Step 6** (`04-stationary.tex:176-184`). See the module docstring. -/
public theorem delayedRemovalBound (η : Mollifier) : DelayedRemovalBound η := by
  obtain ⟨C, hC, hmom⟩ := delay_moment η
  refine ⟨C, hC, ?_⟩
  intro v L hv hv1 hL Ω mΩ P _ ξ H hξ hH R s ς σ t hς hςσ hσ1 hσt g hg lam n hlam hn
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hd1 : refCutoff v < 1 := by
    rw [refCutoff, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos Real.two_pi_pos hv
  have hdl : ENNReal.ofReal (refCutoff v) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hσ : 0 < σ := hς.trans_le hςσ
  have hst : s < t := by linarith
  have hst' : s + σ < t := by linarith
  set Γ0 : Ω → ℝ≥0∞ := fun ω => joinInt (heightMeasure H R s ω) ς
    (kernelFlow η (refCutoff v) v ξ s t ω) g with hΓ0
  set Γ1 : Ω → ℝ≥0∞ := fun ω => joinInt (heightMeasure H R s ω) (σ + ς)
    (kernelFlow η (refCutoff v) v ξ (s + σ) t ω) g with hΓ1
  change P {ω | lam < |(Γ0 ω).toReal - (Γ1 ω).toReal|} ≤
    P {ω | ENNReal.ofReal n < Γ1 ω} + ENNReal.ofReal (n ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / σ))))
  -- the trivial case `g = 0`
  by_cases hg0 : g = 0
  · have : {ω | lam < |(Γ0 ω).toReal - (Γ1 ω).toReal|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      simp [hΓ0, hΓ1, hg0, joinInt_def, hlam.le]
    rw [this, measure_empty]
    exact bot_le
  obtain ⟨hgpos, hgtop⟩ := delay_test_pos hg hg0
  have hgm : Measurable fun y => ENNReal.ofReal (g y) :=
    ENNReal.measurable_ofReal.comp (map_continuous g).measurable
  have key := hmom v L hv hv1 hL Ω P ξ H hξ hH s ς σ t hς hςσ hσ1 hσt
    (fun y => ENNReal.ofReal (g y)) hgm hgpos hgtop
  -- the expressions in terms of `delayDen`
  have hK0 := ModulusProof.measurable_transitionKernel (η := η) (P := P) hd hv.le hdl
    hξ.toIsWhiteNoise (measurableSet_Icc (a := s) (b := t)) hst
  have hK1 := ModulusProof.measurable_transitionKernel (η := η) (P := P) hd hv.le hdl
    hξ.toIsWhiteNoise (measurableSet_Icc (a := s + σ) (b := t)) hst'
  set den0 := delayDen η (refCutoff v) v ξ H s ς s t (fun y => ENNReal.ofReal (g y)) with hden0
  set den1 := delayDen η (refCutoff v) v ξ H s (σ + ς) (s + σ) t (fun y => ENNReal.ofReal (g y))
    with hden1
  have hm0 : Measurable den0 := measurable_denominator hH.measurable s ς
    (K := fun x' y ω => transitionKernel η (refCutoff v) v ξ (Icc s t) s t x' y ω) hK0 hgm
  have hm1 : Measurable den1 := measurable_denominator hH.measurable s (σ + ς)
    (K := fun x' y ω => transitionKernel η (refCutoff v) v ξ (Icc (s + σ) t) (s + σ) t x' y ω)
    hK1 hgm
  set c : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0))
  have hc0 : ∀ ω, c ω ≠ 0 := fun ω => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hctop : ∀ ω, c ω ≠ ⊤ := fun ω => ENNReal.ofReal_ne_top
  have hb0 : ∀ ω, Γ0 ω = c ω * den0 ω := fun ω =>
    lintegral_heatJoin_heightMeasure H R s ω (ModulusProof.measurable_slice_three hK0 ω) hgm ς
  have hb1 : ∀ ω, Γ1 ω = c ω * den1 ω := fun ω =>
    lintegral_heatJoin_heightMeasure H R s ω (ModulusProof.measurable_slice_three hK1 ω) hgm
      (σ + ς)
  -- Chebyshev
  set X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (((den0 ω / den1 ω).toReal - 1) ^ 2)
  have hX : Measurable X :=
    ENNReal.measurable_ofReal.comp (((hm0.div hm1).ennreal_toReal.sub_const 1).pow_const 2)
  have hn0 : 0 < n := hlam.trans_le hn
  have hq : 0 < lam ^ 2 / n ^ 2 := by positivity
  have hsub : {ω | lam < |(Γ0 ω).toReal - (Γ1 ω).toReal|} ⊆
      {ω | ENNReal.ofReal n < Γ1 ω} ∪ {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_cases hbn : ENNReal.ofReal n < Γ1 ω
    · exact Or.inl hbn
    right
    push Not at hbn
    have hratio : den0 ω / den1 ω = Γ0 ω / Γ1 ω := by
      rw [hb0, hb1, ENNReal.mul_div_mul_left _ _ (hc0 ω) (hctop ω)]
    simp only [mem_ofPred_eq, X]
    rw [hratio]
    exact delay_real_bound hlam hn hbn hω
  have hmk := meas_ge_le_lintegral_div (μ := P) hX.aemeasurable (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top
  calc P {ω | lam < |(Γ0 ω).toReal - (Γ1 ω).toReal|}
      ≤ P ({ω | ENNReal.ofReal n < Γ1 ω} ∪ {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω}) :=
        measure_mono hsub
    _ ≤ P {ω | ENNReal.ofReal n < Γ1 ω} + P {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω} :=
        measure_union_le _ _
    _ ≤ P {ω | ENNReal.ofReal n < Γ1 ω} +
        ENNReal.ofReal (C / (1 + Real.log (2 / σ))) / ENNReal.ofReal (lam ^ 2 / n ^ 2) := by
        gcongr
        exact hmk.trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hq]
        congr 2
        field_simp

variable {η : Mollifier}
variable {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ} {F : Set ℝ≥0}
  {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- **The second limit of Proposition 4.1(iv)** (`04-stationary.tex:172-192`): under (e.hypH)
along `φ` for a set `F ∋ s, t`, `s < t`, and with `ν_t` locally finite,
`ν_s •_ς Z_{s,t} → ν_t` vaguely in probability as `ς → 0+`. -/
public theorem second_limit (hS : IsSeq S) (hφ : StrictMono φ) {s t : ℝ≥0} (hs : s ∈ F)
    (ht : t ∈ F) (hZ : IsRandomFlow Z)
    (hyp : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)))
    (hst : s < t) (hlf : ∀ ω, IsLocallyFiniteMeasure (ν t ω)) :
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z s t ω)) (𝓝[>] 0) (ν t) :=
  second_limit_of (delayedRemovalBound η) pieces hS hφ hs ht hZ hyp hst hlf

end KPZ.SHF.StationaryProof
