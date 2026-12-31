module

public import SigmaModel.Proofs.Range.BondDerivatives.LinearEstimates
public import SigmaModel.Proofs.Range.BondDerivatives.TailIntegration
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Range.BondDerivatives.Derivatives
public import SigmaModel.Proofs.Range.BondAverage.Proof
public import SigmaModel.Proofs.Range.LatticeKernel.Limit

/-! RelaxBondLinearLimit, P2:L6438–6443. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace SigmaModel

open BondDerivatives

theorem RelaxBondLinearLimit.proof : RelaxBondLinearLimit.Stmt := by
  have hmom := RelaxBondMoments.proof
  have havg := RelaxBondAverageTail.proof
  have hcompare := RelaxBondHeatCompare.proof
  have hder := RelaxBondDerivatives.proof
  have hlattice := RelaxBondLatticeLimit.proof
  intro n hn a ha ε hε
  obtain ⟨M₀, hM₀, hmom⟩ := hmom n hn a ha 4 (by omega)
  obtain ⟨bm, hbm, hmom⟩ := hmom 1 (by omega)
  let M := M₀ * √(Real.log 3)
  have hM : 0 < M := mul_pos hM₀ (Real.sqrt_pos.2 (Real.log_pos (by norm_num)))
  obtain ⟨Cc, bc, hCc, hbc, hcompare⟩ := hcompare n hn a ha
  obtain ⟨Cd, bd, hCd, hbd, hder⟩ := hder n hn a ha
  obtain ⟨_, _, _, hk, hi, hlat⟩ := hlattice
  let d : ℝ := (n : ℝ) - 1
  have hd : 0 < d := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  let δ := min 1 (ε / (8 * (M + 1)))
  have hδ : 0 < δ := lt_min_iff.mpr ⟨zero_lt_one, by positivity⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (8 * (M + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨Ta, hTa, havg⟩ := havg n hn a ha δ hδ
  have htend : Tendsto (fun T : ℝ => ∫ s in Ioi T, d * relaxBondKLimit s)
      atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
  refine ⟨max Ta T₁, hTa.trans_le (le_max_left _ _), ?_⟩
  intro T hT
  have hTTa := (le_max_left Ta T₁).trans hT
  have hTT₁ := (le_max_right Ta T₁).trans hT
  have hTpos := hTa.trans_le hTTa
  obtain ⟨ba, hba, havg⟩ := havg T hTTa
  let η := ε / (8 * d * T)
  have hη : 0 < η := by positivity
  obtain ⟨R₀, _, hlat⟩ := hlat T η hTpos.le hη
  have hr : ∀ᶠ β in atTop, (R₀ : ℝ) ≤ a * rBeta n β :=
    ((tendsto_rBeta hn).const_mul_atTop ha).eventually_ge_atTop _
  have hs : ∀ᶠ β in atTop, max (8 * Cd * T / ε) (4 * Cc * T / ε) ≤ √β :=
    Real.tendsto_sqrt_atTop.eventually_ge_atTop _
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hr.and hs)
  let β₀ := max 1 (max b (max bm (max bc (max bd ba))))
  refine ⟨β₀, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R _ hR hsize μ μinst
  have hβs : 1 ≤ β ∧ b ≤ β ∧ bm ≤ β ∧ bc ≤ β ∧ bd ≤ β ∧ ba ≤ β := by
    simpa [β₀, max_le_iff] using hβ
  obtain ⟨hβ1, hβb, hβm, hβc, hβd, hβa⟩ := hβs
  have hβpos : 0 < β := zero_lt_one.trans_le hβ1
  have hsqrt : 0 < √β := Real.sqrt_pos.2 hβpos
  obtain ⟨hR₀, hscale⟩ := hb β hβb
  have hR₀' : R₀ ≤ R := by exact_mod_cast hR₀.trans hsize
  have hdc : Cd / √β ≤ ε / (8 * T) := by
    have hh := (div_le_iff₀ hε).mp ((le_max_left _ _).trans hscale)
    apply (div_le_iff₀ hsqrt).2
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : 0 < 8 * T)).2 (by nlinarith)
  have hcc : Cc * T / √β ≤ ε / 4 := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hscale)
    apply (div_le_iff₀ hsqrt).2
    nlinarith
  have hg : eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 4 μ ≤
      ENNReal.ofReal M := by
    have he : relaxBondV (n := n) β (relaxBondG R) =
        fun q => √β • ((q (step R R 0) : Amb n) -
          (q (step R R 0 + step R R 1) : Amb n)) := by
      funext q
      exact bondV_translate β (step R R 0) q
    rw [he]
    have hh := hmom β hβm R hR hsize (step R R 0) 1
    norm_num at hh
    simpa [M] using hh
  have hf := havg β hβa R hR hsize
  obtain ⟨hc, _⟩ := hcompare β hβc R hR hsize
  obtain ⟨hA, _, hder⟩ := hder β hβd R hR hsize
  have hW := bondW_norm_le μ β (relaxBondHeat T (relaxBondF R)) hδ.le hf
  have hAT := bondA_abs_le μ β T M δ hM.le hδ.le hg hf
  have htail : |∫ s in Ioi T, d * relaxBondKLimit s| ≤ ε / 4 := by
    have hh := hT₁ T hTT₁
    rw [Real.dist_eq, sub_zero] at hh
    exact hh.le
  constructor
  · have ht := hc T hTpos.le
    have hnorm := norm_add_le
      (heat μ (T / β) (relaxBondW μ β (relaxBondF R)) -
        relaxBondW μ β (relaxBondHeat T (relaxBondF R)))
      (relaxBondW μ β (relaxBondHeat T (relaxBondF R)))
    rw [sub_add_cancel] at hnorm
    have hδsq : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have hδM := mul_nonneg hδ.le hM.le
    linarith [hnorm, ht, hW, hcc, hδsq, hδε]
  · intro t ht
    have herror : ∀ s ∈ Ioo 0 T, ∃ A', HasDerivAt (relaxBondA μ β) A' s ∧
        |A' + d * relaxBondKLimit s| ≤ ε / (4 * T) := by
      intro s hs
      obtain ⟨A', _, hA', _, hbound, _⟩ := hder s hs.1
      have hK := hlat R hR₀' s ⟨hs.1.le, hs.2.le⟩
      have he : A' + d * relaxBondKLimit s =
          -(-A' - d * relaxBondK R s) - d * (relaxBondK R s - relaxBondKLimit s) := by
        ring
      have hdη : d * η = ε / (8 * T) := by dsimp [η]; field_simp
      refine ⟨A', hA', ?_⟩
      rw [he]
      have hab := abs_sub (-(-A' - d * relaxBondK R s))
        (d * (relaxBondK R s - relaxBondKLimit s))
      rw [abs_neg, abs_mul, abs_of_pos hd] at hab
      change |-A' - d * relaxBondK R s| ≤ Cd / √β at hbound
      have hmul := mul_le_mul_of_nonneg_left hK hd.le
      rw [hdη] at hmul
      calc
        _ ≤ |-A' - d * relaxBondK R s| + d * |relaxBondK R s - relaxBondKLimit s| := hab
        _ ≤ ε / (8 * T) + ε / (8 * T) := add_le_add (hbound.trans hdc) hmul
        _ = _ := by ring
    have hres := tailIntegral_error hTpos (by positivity : 0 ≤ ε / (4 * T))
      hA (continuousOn_const.mul hk) (hi.const_mul d) herror t ht
    change |relaxBondA μ β t - (∫ s in Ioi t, d * relaxBondKLimit s)| ≤
      |relaxBondA μ β T| + |∫ s in Ioi T, d * relaxBondKLimit s| + ε / (4 * T) * T at hres
    simp only [integral_const_mul] at hres
    change |relaxBondA μ β t - d * (∫ s in Ioi t, relaxBondKLimit s)| ≤ ε
    have hlast : ε / (4 * T) * T = ε / 4 := by field_simp
    rw [hlast] at hres
    have htail' : |d * (∫ s in Ioi T, relaxBondKLimit s)| ≤ ε / 4 := by
      simpa only [integral_const_mul] using htail
    have hδnon : 0 ≤ δ := hδ.le
    linarith [hres, hAT, htail', hδε]

end SigmaModel
