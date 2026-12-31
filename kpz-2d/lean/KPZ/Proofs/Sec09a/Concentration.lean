module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Tails
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.Concentration.Upper
import KPZ.Proofs.Sec09a.Concentration.Tail
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous

/-!
# Lemma 9.8: concentration

The confined crossing proof in Lemma 9.8 and the distributional argument
for the two-sided tail and standard deviation.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ

private theorem height_normal_score {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) {s : ℝ}
    (hs : 2 < s) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ univ g ∧
      ∀ x, P.real {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ≤ x} = cdf (gaussianReal 0 1) (g x) := by
  let I := Icc (1 : ℝ) (s - 1)
  have hI : I ∩ Icc 0 s = I := inter_eq_left.mpr
    (Icc_subset_Icc (by norm_num) (by linarith only [hs]))
  have hIpos : 0 < volume (I ∩ Icc 0 s) := by
    rw [hI, show I = Icc (1 : ℝ) (s - 1) from rfl, Real.volume_Icc, ENNReal.ofReal_pos]
    linarith only [hs]
  obtain ⟨_, _, g, hg, hgEq⟩ := concavityTails_partMax η d v ⊤ hd hv le_top
    Ω P ξ hξ 1 (by norm_num) (fun _ => 0) (fun _ => I) (fun _ => 0) (fun _ => s)
    (fun _ => bridge 0 s 0 0) (fun _ => by linarith only [hs]) (fun _ => measurableSet_Icc)
    (fun _ => hIpos) (fun _ => inferInstance)
  refine ⟨g, hg, fun x => ?_⟩
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    0 s (by linarith only [hs])).1
  refine Eq.trans ?_ (hgEq x)
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hm] with ω hω
  have he : lawMass η d v ξ I 0 s (bridge 0 s 0 0) ω = twoEndedMass η d v ξ 0 s 0 0 ω := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac, lawMass]
    simp only [zero_add, I]
  apply propext
  simp only [add_zero, he, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, ciSup_const]

private theorem median_of_score {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (he : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) :
    ∃ m : ℝ, 1 / 2 ≤ P.real {ω | Y ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ Y ω} := by
  let : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply hY MeasurableSet.univ,
    preimage_univ, measure_univ]⟩
  have hcdf (x : ℝ) : cdf (P.map Y) x = P.real {ω | Y ω ≤ x} := by
    rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
    rfl
  have hcont : Continuous (fun x => cdf (P.map Y) x) := by
    simp_rw [hcdf, he]
    exact KPZ.Ehrhard.EhrhardType.continuous_standardGaussian_cdf.comp
      (continuousOn_univ.mp (hg.continuousOn isOpen_univ))
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := P.map Y)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := P.map Y)).eventually_const_lt
    (show (1 / 2 : ℝ) < 1 by norm_num)).exists
  have hab : a ≤ b := by
    by_contra! h
    linarith only [monotone_cdf (μ := P.map Y) h.le, ha, hb]
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (cdf (P.map Y) a) (cdf (P.map Y) b) from ⟨ha.le, hb.le⟩)
  change cdf (P.map Y) m = _ at hm
  rw [hcdf] at hm
  refine ⟨m, hm.ge, ?_⟩
  have hmono : P.real {ω | Y ω < m} ≤ P.real {ω | Y ω ≤ m} := by
    exact measureReal_mono (fun ω (hω : Y ω < m) => show Y ω ≤ m from hω.le) (measure_ne_top P _)
  have hcomp : {ω | m ≤ Y ω} = {ω | Y ω < m}ᶜ := by
    ext ω
    change m ≤ Y ω ↔ ¬ Y ω < m
    exact not_lt.symm
  rw [hcomp, measureReal_compl (measurableSet_lt hY measurable_const), probReal_univ]
  linarith only [hm, hmono]

theorem concentration_of (h1 : JensenJoin.Stmt) (h2 : Deficit.Stmt)
    (h3 : NormalScore.partB.Stmt) (h4 : ExponentialTail.partB.Stmt)
    (h5 : ConcavityTails.partHeight.Stmt) (h6 : SampledPathTails.Stmt) : Concentration.Stmt := by
  intro η Cw hCw Λ hΛ
  obtain ⟨Cu, αu, hCu, hαu, hu⟩ := concentration_upper_tail h1 h2 h6 η Cw hCw Λ hΛ
  obtain ⟨_, _, _, _, hconc⟩ := h5
  let L := 5 * Λ + 2
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hΛ]
  let c := 1 / (2 * L ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K, hK, hsd⟩ := concentration_sd_bound hc
  let C := max Cu K
  let α₀ := max αu (4 * Real.log 2)
  have hC : 0 < C := by have := le_max_left Cu K; dsimp [C]; linarith only [hCu, this]
  have hα₀ : 0 < α₀ := by
    have := le_max_left αu (4 * Real.log 2)
    dsimp [α₀]; linarith only [hαu, this]
  refine ⟨C, c, α₀, hC, hc, hα₀, ?_⟩
  intro Ω _ P _ ξ hξ d v hwin s hs b α hb hα hαb hmax
  have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hb0 : 0 < b := by linarith only [hb]
  have hαu' : αu ≤ α := (le_max_left _ _).trans hα
  have hα4 : 4 ≤ α := hαu.trans hαu'
  have hC1 : 1 ≤ C := hCu.trans (le_max_left _ _)
  have hαb' : α ≤ b / Cu := hαb.trans
    (div_le_div_of_nonneg_left hb0.le (by linarith only [hCu]) (le_max_left _ _))
  have hαb1 : α ≤ b := hαb.trans (div_le_self hb0.le hC1)
  have hf := hu Ω P ξ hξ d v hwin s hs b α hb hαu' hαb' hmax
  refine ⟨hf, ?_⟩
  let Y := twoEndedHeight η d v ξ 0 s 0 0
  have hY := (Foundations.twoEndedConvex η d v ⊤ hwin.d_pos hwin.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 s (by linarith only [hs4])).2.1 0 0
  have hYp := Foundations.twoEndedIntegrable η d v ⊤ hwin.d_pos hwin.v_pos.le le_top
    Ω P ξ hξ.toIsWhiteNoise 0 s (by linarith only [hs4]) 0 0 2 (by simp)
  have hceil : 0 ≤ (⌈(s : ℝ) * Real.exp (3 * α)⌉ : ℝ) := by
    exact (by positivity : 0 ≤ (s : ℝ) * Real.exp (3 * α)).trans (Int.le_ceil _)
  have hGs := hmax s hs (by linarith only [hceil])
  have hA := (le_max_left _ _ : twoEndedGrowthSize η d v P ξ s ≤ hatGrowthSize η d v P ξ s).trans hGs
  have hD := (le_max_right _ _ : 1 + deficit η d v P ξ s ≤ hatGrowthSize η d v P ξ s).trans hGs
  obtain ⟨g, hg, hge⟩ := height_normal_score (η := η) hξ hwin.d_pos hwin.v_pos
    (by linarith only [hs4] : (2 : ℝ) < s)
  have hcv := (hconc η d v ⊤ hwin.d_pos hwin.v_pos le_top Ω P ξ hξ
    0 s (by linarith only [hs4]) 0 0).1
  have htails (m : ℝ) (hm₁ : 1 / 2 ≤ P.real {ω | Y ω ≤ m})
      (hm₂ : 1 / 2 ≤ P.real {ω | m ≤ Y ω}) :
      ∀ z : ℝ, 0 ≤ z → P.real {ω | z * b < |Y ω - m|} ≤
        2 * Real.exp (-(c * α * min (z ^ 2) z)) := by
    let B := (5 * Λ + 1) * b
    have hB : 0 < B := by dsimp [B]; positivity
    have hmed := KPZ.sub_two_sd_le_of_median P hYp hm₁
    change 1 + Real.sqrt (variance Y P) ≤ Λ * b at hA
    change 1 + (velocity η d v P ξ * s - ∫ ω, Y ω ∂P) ≤ Λ * b at hD
    have hth : velocity η d v P ξ * s + (2 * Λ + 1) * b ≤ m + B := by
      dsimp [B]
      nlinarith only [hmed, hA, hD]
    have htail : P.real {ω | m + B < Y ω} ≤ Real.exp (-α) :=
      (measureReal_mono (fun ω (hw : m + B < Y ω) =>
        show velocity η d v P ξ * s + (2 * Λ + 1) * b < Y ω from hth.trans_lt hw)
        (measure_ne_top P _)).trans hf
    exact concentration_two_sided h3 h4 hY hg hge hcv hm₁ hm₂ hB hb0 hL hα4
      ((le_max_right _ _).trans hα) (by dsimp [L, B]; nlinarith only [hαb1]) htail
  refine ⟨htails, ?_⟩
  obtain ⟨m, hm₁, hm₂⟩ := median_of_score hY hg hge
  have hsd' := hsd P hYp hb0 (by linarith only [hα4]) (htails m hm₁ hm₂)
  exact hsd'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right Cu K) hb0.le) (Real.sqrt_nonneg _))

end KPZ
