module

public import KPZ.Proofs.Sec09a.LongFlat.ObservationScales
public import KPZ.Proofs.Sec09a.LongFlat.SideForecast
public import KPZ.Proofs.Sec09a.LongFlat.SplitDeficit
public import KPZ.Defs.Sec09a.Information
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.DyadicEntropy
import KPZ.Proofs.Sec09a.LongFlat.ForecastEntropy
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import KPZ.Proofs.Sec09a.LongFlat.MeshForecast
import KPZ.Proofs.Sec09a.LongFlat.ObservationEntropy
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total information at the finest selected mesh

The entropy subtraction for the two forecast lists from
Step 4 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LongFlat

/-- The information of one side of the noise about the index at a given cut. -/
@[expose] noncomputable def meshSideInfo {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N : ℕ) (i : ℤ)
    (past : Bool) (k : ℕ) : ℝ≥0∞ :=
  condMutualInfo (heightSampledLaw η d v P ξ N) (fun p => squareIndex i (p.2 k))
    (pathNoiseSigma ξ (timeSlab (sideStart k past) (sideEnd N k past))) ⊥

/-- For sufficiently large observation factor `T`, either side contributes at most
`7δ log T` on average. The threshold absorbs the constant entropy error and the vanishing
forecast error. -/
theorem observationFinestInformation (hpaths : SampledPathTails.Stmt)
    (hfore₁ : Forecast.partI.Stmt) (hfore₂ : Forecast.partII.Stmt)
    (η : Mollifier) (Cw δ : ℝ) (hCw : 1 ≤ Cw) (hδ : 0 < δ) (hδ' : δ < 1 / 100) :
    ∃ T₀ : ℕ, 64 ≤ T₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T r i₀ : ℕ, T₀ ≤ T →
    ∀ h κ H : ℝ, ObservationBounds η d v P ξ δ κ H T r i₀ h →
    let N := r * T
    let a := centralStart N
    let n := centralLength N
    ∀ past : Bool,
      (∀ k ∈ Finset.Ico a (a + n), meshSideInfo η d v P ξ N i₀ past k ≠ ⊤) ∧
      runAverage a n (fun k => (meshSideInfo η d v P ξ N i₀ past k).toReal) ≤ 7 * δ * Real.log T := by
  obtain ⟨C, hC, hEnt⟩ := observationEntropyCap hpaths
  obtain ⟨D, T₁, hD, hFore⟩ := forecastAtObservationMesh hfore₁ hfore₂ η Cw δ δ hCw hδ hδ' hδ
  have htD : Tendsto (fun T : ℝ => D * T ^ (-δ / 2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity)).const_mul D
    simpa only [mul_zero, neg_div] using hh
  have hD' : ∀ᶠ T : ℝ in atTop, D * T ^ (-δ / 2) ≤ δ := htD.eventually (Iic_mem_nhds hδ)
  have hC' : ∀ᶠ T : ℝ in atTop, C ≤ δ * Real.log T :=
    (Tendsto.const_mul_atTop hδ Real.tendsto_log_atTop).eventually_ge_atTop C
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hD'.and hC')
  let T₀ := max 64 ⌈max T₁ T₂⌉₊
  refine ⟨T₀, le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ d v hw T r i₀ hT h κ H obs N a n past
  have hT₆₄ : 64 ≤ T := (le_max_left _ _).trans hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT₁ : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hTN : T ≤ N := by
    simpa only [N, one_mul] using Nat.mul_le_mul_right T obs.start_pos
  have hN₆₄ : 64 ≤ N := hT₆₄.trans hTN
  have hr : IsForecastRun N a n := centralForecastRun N hN₆₄
  have hT₁₂ : max T₁ T₂ ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  obtain ⟨hDT, hCT⟩ := hT₂ T ((le_max_right _ _).trans hT₁₂)
  let Q := heightSampledLaw η d v P ξ N
  have : IsProbabilityMeasure Q := (heightSampledLawProb (η := η) hw.d_pos hw.v_pos.le hξ
    (by exact_mod_cast (show 2 ≤ N by omega))).1
  let p := (T : ℝ) ^ (-1 + 3 * δ)
  let L := (1 - 3 * δ) * Real.log T
  let E := C + (1 + δ) * Real.log T
  have hp : 0 < p := by positivity
  have hp₁ : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT₁ (by linarith)
  have hinv : 1 / p = (T : ℝ) ^ (1 - 3 * δ) := by
    rw [one_div, ← Real.rpow_neg hTpos.le]
    congr 1
    ring
  have hlogp : -Real.log p = L := by
    dsimp only [p, L]
    rw [Real.log_rpow hTpos]
    ring
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT₁
  have hL : 0 ≤ L := mul_nonneg (by linarith) hlogT
  have hE : 0 ≤ E := add_nonneg hC (mul_nonneg (by linarith) hlogT)
  let R := Finset.Ico a (a + n)
  let Info (k : ℕ) := meshSideInfo η d v P ξ N i₀ past k
  let S (k : ℕ) := timeSlab (sideStart k past) (sideEnd N k past)
  let X (k : ℕ) (p : Ω × Path) := squareIndex (i₀ : ℤ) (p.2 k)
  have hf (k : ℕ) : ∃ K : Ω → Finset (Fin 2 → ℤ),
      (∀ ω, ((K ω).card : ℝ) ≤ (T : ℝ) ^ (1 - 3 * δ)) ∧
      (k ∈ R → IsRandomFinsetIn P (noiseSigma ξ (S k)) K ∧ Info k ≠ ⊤ ∧
        (Info k).toReal + L * (1 - Q.real {z | X k z ∈ K z.1}) ≤ E) := by
    by_cases hk : k ∈ R
    · have hkN : k ≤ N := by have := (mem_centralRun.1 hk).2; omega
      have hcap := hEnt η d v hw.d_pos hw.v_pos Ω P ξ hξ δ κ H T r i₀ h hδ
        (by omega) obs k hkN
      have hXm : Measurable (X k) :=
        (measurable_squareIndexLongFlat _).comp ((ContinuousMap.measurable_eval _).comp measurable_snd)
      obtain ⟨K, hK, hc, hi, he⟩ := forecastThresholdEntropy ξ (S k) Q P
        (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) (X k) hXm hp hp₁ hE hcap
      rw [hlogp] at he
      exact ⟨K, fun ω => (hc ω).trans_eq hinv, fun _ => ⟨hK, hi, he⟩⟩
    · exact ⟨fun _ => ∅, fun _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun hk' => (hk hk').elim⟩
  choose K hCard hK using hf
  have hRegional :
      (∀ k ∈ R, IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) ∨
      (∀ k ∈ R, IsRandomFinsetIn P (noiseSigma ξ (timeSlab k N)) (K k)) := by
    cases past
    · exact Or.inr fun k hk => (hK k hk).1
    · exact Or.inl fun k hk => (hK k hk).1
  have hFore' := hFore Ω P ξ hξ d v hw T r i₀ a n (by omega)
    ((le_max_left _ _).trans hT₁₂) h κ H obs hr K hCard hRegional
  let F (k : ℕ) := Q.real {z | X k z ∈ K k z.1}
  have hF : runAverage a n F ≤ 2 * δ := by
    change runAverage a n F ≤ δ + D * (T : ℝ) ^ (-δ / 2) at hFore'
    linarith only [hFore', hDT]
  have hn : 0 < n := by have := hr.2.1; omega
  have hrun : runAverage a n (fun k => (Info k).toReal + L * (1 - F k)) ≤ E :=
    (runAverage_mono_on fun k hk => (hK k hk).2.2).trans_eq (runAverage_const hn E)
  have hcalc : runAverage a n (fun k => L * (1 - F k)) = L * (1 - runAverage a n F) := by
    have hc := runAverage_const (a := a) hn (1 : ℝ)
    change (n : ℝ)⁻¹ * (∑ _k ∈ Finset.Ico a (a + n), (1 : ℝ)) = 1 at hc
    simp only [runAverage, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    calc
      _ = L * ((n : ℝ)⁻¹ * ∑ _k ∈ Finset.Ico a (a + n), (1 : ℝ)) -
        L * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), F k) := by ring
      _ = _ := by rw [hc]
  rw [runAverage_add, hcalc] at hrun
  have hfloor := mul_le_mul_of_nonneg_left (sub_le_sub_left hF 1) hL
  have hdelta : (1 + δ) - (1 - 3 * δ) * (1 - 2 * δ) ≤ 6 * δ := by nlinarith
  have hfin := mul_le_mul_of_nonneg_right hdelta hlogT
  dsimp only [L, E] at hrun hfloor
  refine ⟨fun k hk => (hK k hk).2.1, ?_⟩
  nlinarith only [hrun, hfloor, hfin, hCT]

end KPZ.LongFlat
