module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Sec08.Tails
public import KPZ.Statements.SHF.Fluctuations
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Sec09a.Tails
import KPZ.Proofs.Sec09a.NewMax.Median
import KPZ.Proofs.Sec10.Comparison.MassMoments
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.SHF.Fluctuations.DiskMass.LowerLp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Theorem C(e): the Gaussian left tail of the mass of a disk, for the equation

Source: `paper-shf/sections/06-fluctuations.tex:166-176`: "By the first part of [ALstrong,
Lemma 4.1], `P[D ≤ z] = 𝒩(ϖ(z))` ... `ϖ` is concave ... Let `m = 3‖D - γ(v)T‖_2 ≤ C(d)A_v(T)`, by
Lemma 6.2(i). By Chebyshev's inequality `|z̄ - γ(v)T| ≤ m` ... so
`P[D ≤ γ(v)T - m - x] ≤ e^{-x²/(8m²)}`."

Lean route: the normal score of `D_T(q)` is concave (`disk_normalScore`, from Lemma 8.2 of paper 1,
`KPZ.concavityTails_partMax`, through `mass_const_eq_lawMass`); a median `m` exists
(`NewMax.exists_median_le`) and lies within `2σ` of `c` by Chebyshev, where `σ ≥ ‖D - c‖_2`;
then Lemma 9.1(b) of paper 1 (`KPZ.normalScore_partB`, with `B = 10σ`, `Q = 4`) gives
`P[D ≤ c - xσ] ≤ 100 e^{-x²/100}` (`gauss_left_tail`), instead of the supporting line of `ϖ`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.PartEProof

section Gauss

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Chebyshev's inequality. -/
theorem cheb (hY : Measurable Y) {c σ t : ℝ} (ht : 0 < t)
    (h2 : ∫⁻ ω, ENNReal.ofReal ((Y ω - c) ^ 2) ∂P ≤ ENNReal.ofReal (σ ^ 2)) :
    P.real {ω | t ≤ |Y ω - c|} ≤ σ ^ 2 / t ^ 2 := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal ((Y ω - c) ^ 2)) P :=
    (ENNReal.measurable_ofReal.comp ((hY.sub measurable_const).pow_const 2)).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal (t ^ 2))
  have hsub : {ω | t ≤ |Y ω - c|} ⊆
      {ω | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal ((Y ω - c) ^ 2)} := fun ω hω => by
    have hω : t ≤ |Y ω - c| := hω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (Y ω - c)]
    exact pow_le_pow_left₀ ht.le hω 2
  have h3 : ENNReal.ofReal (t ^ 2) * P {ω | t ≤ |Y ω - c|} ≤ ENNReal.ofReal (σ ^ 2) :=
    (le_trans (by gcongr) h1).trans h2
  have ht2 : 0 < t ^ 2 := by positivity
  have h4 : P {ω | t ≤ |Y ω - c|} ≤ ENNReal.ofReal (σ ^ 2 / t ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos ht2, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 ht2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

theorem exp_neg_four_ge : (1 : ℝ) / 64 ≤ Real.exp (-4) := by
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 4 < 64 := by
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
      _ < 64 := by norm_num
  rw [Real.exp_neg, h1, one_div]
  exact inv_anti₀ (by positivity) h2.le

/-- **The Gaussian left tail** from a concave normal score and a second moment. -/
theorem gauss_left_tail (hY : Measurable Y) {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ z, P.real {ω | Y ω ≤ z} = cdf (gaussianReal 0 1) (g z)) {c σ : ℝ} (hσ : 0 < σ)
    (h2 : ∫⁻ ω, ENNReal.ofReal ((Y ω - c) ^ 2) ∂P ≤ ENNReal.ofReal (σ ^ 2)) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | Y ω ≤ c - x * σ} ≤ ENNReal.ofReal (100 * Real.exp (-x ^ 2 / 100)) := by
  have hmeas : ∀ b : ℝ, MeasurableSet {ω | Y ω ≤ b} := fun b => measurableSet_le hY measurable_const
  have hcompl : ∀ b : ℝ, P.real {ω | Y ω ≤ b} + P.real {ω | b < Y ω} = 1 := fun b => by
    have := measureReal_add_measureReal_compl (μ := P) (hmeas b)
    rwa [show {ω | Y ω ≤ b}ᶜ = {ω | b < Y ω} by ext; simp [not_le], probReal_univ] at this
  -- a median within `2σ` of `c`
  have hb : 1 / 2 ≤ P.real {ω | Y ω ≤ c + 2 * σ} := by
    have h := cheb (P := P) hY (by positivity : 0 < 2 * σ) h2
    have hs : P.real {ω | c + 2 * σ < Y ω} ≤ P.real {ω | 2 * σ ≤ |Y ω - c|} :=
      measureReal_mono fun ω hω => by
        have hω : c + 2 * σ < Y ω := hω
        show 2 * σ ≤ |Y ω - c|
        rw [abs_of_pos (by linarith)]
        linarith
    have he : σ ^ 2 / (2 * σ) ^ 2 = 1 / 4 := by field_simp; ring
    linarith [hcompl (c + 2 * σ)]
  obtain ⟨m, -, hm1, hm2⟩ := NewMax.exists_median_le P hY hg hcdf hb
  have hmc : c - 2 * σ ≤ m := by
    by_contra hc
    have h := cheb (P := P) hY (by positivity : 0 < 2 * σ) h2
    have hs : P.real {ω | Y ω ≤ m} ≤ P.real {ω | 2 * σ ≤ |Y ω - c|} :=
      measureReal_mono fun ω hω => by
        have hω : Y ω ≤ m := hω
        show 2 * σ ≤ |Y ω - c|
        rw [abs_of_neg (by linarith)]
        linarith
    have he : σ ^ 2 / (2 * σ) ^ 2 = 1 / 4 := by field_simp; ring
    linarith
  -- the upper bound at `m + 10σ`
  have hupper : P.real {ω | m + 10 * σ < Y ω} ≤ Real.exp (-4) := by
    have h := cheb (P := P) hY (by positivity : 0 < 8 * σ) h2
    have hs : P.real {ω | m + 10 * σ < Y ω} ≤ P.real {ω | 8 * σ ≤ |Y ω - c|} :=
      measureReal_mono fun ω hω => by
        have hω : m + 10 * σ < Y ω := hω
        show 8 * σ ≤ |Y ω - c|
        rw [abs_of_pos (by linarith)]
        linarith
    have he : σ ^ 2 / (8 * σ) ^ 2 = 1 / 64 := by field_simp; ring
    linarith [exp_neg_four_ge]
  obtain ⟨hl, -⟩ := normalScore_partB Ω P Y hY g hg hcdf m hm1 hm2 (10 * σ) 4 (by positivity)
    le_rfl hupper
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt x 2 with hx2 | hx2
  · refine (measureReal_le_one).trans ?_
    have h := Real.add_one_le_exp (-x ^ 2 / 100)
    have : x ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have hz : 0 ≤ (x - 2) / 10 := by
      have : 0 ≤ x - 2 := by linarith
      positivity
    have hs : P.real {ω | Y ω ≤ c - x * σ} ≤ P.real {ω | Y ω ≤ m - (x - 2) / 10 * (10 * σ)} :=
      measureReal_mono fun ω hω => by
        have hω : Y ω ≤ c - x * σ := hω
        show Y ω ≤ m - (x - 2) / 10 * (10 * σ)
        have : (x - 2) / 10 * (10 * σ) = (x - 2) * σ := by field_simp
        rw [this]
        nlinarith
    refine hs.trans ((hl _ hz).trans ?_)
    have hexp : -(4 * ((x - 2) / 10) ^ 2) / 2 ≤ 8 / 100 + -x ^ 2 / 100 := by
      nlinarith [sq_nonneg (x - 4)]
    calc Real.exp (-(4 * ((x - 2) / 10) ^ 2) / 2)
        ≤ Real.exp (8 / 100 + -x ^ 2 / 100) := Real.exp_le_exp.2 hexp
      _ = Real.exp (8 / 100) * Real.exp (-x ^ 2 / 100) := Real.exp_add _ _
      _ ≤ 100 * Real.exp (-x ^ 2 / 100) := by
          gcongr
          calc Real.exp (8 / 100) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
            _ ≤ 100 := by linarith [Real.exp_one_lt_d9]

end Gauss

section Disk

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **The normal score of `D_T(q)` is concave** (Lemma 8.2 of paper 1). -/
theorem disk_normalScore (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) {T : ℝ}
    (hT : 0 < T) {q : ℝ} (hq : 0 < q) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ univ g ∧ ∀ z : ℝ,
      P.real {ω | diskLog (kernelFlow η d v ξ) T q ω ≤ z} = cdf (gaussianReal 0 1) (g z) := by
  have hwn := hξ.toIsWhiteNoise
  set μ := DiskMassProof.diskLaw q (T + 1)
  have hW : ∀ ω, Measurable fun X => weight η d v ξ (Icc 0 T ∩ Icc 0 (T + 1)) X ω := fun ω =>
    Foundations.Measurability.measurable_weight_path η hd hv.le ENNReal.zero_lt_top
      hwn.measurable_uncurry (measurableSet_Icc.inter measurableSet_Icc)
      ((Metric.isBounded_Icc 0 T).subset inter_subset_left) ω
  have hlaw := PeriodicComparison.mass_const_eq_lawMass (η := η) (d := d) (v := v)
    (ξ := ξ) (I := Icc 0 T) (s := 0) (t := T + 1) μ hW
  have hvol : 0 < volume (Icc (0 : ℝ) T ∩ Icc 0 (T + 1)) := by
    rw [inter_eq_left.2 (Icc_subset_Icc le_rfl (by linarith)), Real.volume_Icc]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hμ : IsProbabilityMeasure μ := DiskMassProof.diskLaw_isProb hq (by linarith)
  obtain ⟨-, -, g, hg, he⟩ := concavityTails_partMax η d v ⊤ hd hv le_top Ω P ξ hξ 1 one_pos
    (fun _ => 0) (fun _ => Icc 0 T) (fun _ => 0) (fun _ => T + 1)
    (fun _ => bridgeKernel 0 (T + 1) ∘ₘ μ) (fun _ => by linarith)
    (fun _ => measurableSet_Icc) (fun _ => hvol) (fun _ => inferInstance)
  refine ⟨g, hg, fun z => ?_⟩
  rw [← he z]
  congr 2
  ext ω
  simp only [ciSup_const, add_zero]
  rw [DiskMassProof.diskLog_eq_gain η hwn hd hv.le hT q ω, gainOf, hlaw]

end Disk

end KPZ.SHF.PartEProof
