module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.Parts
public import KPZ.Proofs.SHF.Fluctuations.TheoremC.FixedCenter
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDLower
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDVar
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartsAB
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Units
import KPZ.Proofs.SHF.Transfer
import KPZ.Proofs.SHF.KernelLimit.All
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem C(d) of the SHF paper: a fixed smoothing time

Source: `paper-shf/sections/06-fluctuations.tex:37-72` (proof of Theorem C(d)); statement
`01-introduction.tex:205-208`.

"Let `0 < b < 1/2` and `T = e^{θ-θ_*}`. By Lemma 2.2 with `R = √T`, the gain `G^{θ,b}_{0,1}(0,0)`
has the law of `G^{θ_*,bT}_{0,T}(0,0)`, which we call `G`."

Lean form. A θ-limit point is `dilate R_* Z₀` with `R_*² = 1/T`, and pathwise
`G^{θ,b}_{0,1}(0,0) = G^{Z₀,bT}_{0,T}(0,0)`, `A_θ(1) = A_*(T)`, `γ_0 e^θ = γ_* T`
(`flowGain_dilate`, `flowSize_dilate_one`, `gammaZero_dilate`). The estimates for the reference
limit point are `fixed_lp`, `fixed_upper`, `fixed_lower`; the threshold `θ₀ = θ_* + log T₁(b)`
makes `bT ≥ 2`, `(1-2b)T ≥ T₀` and `2 log T + C₀ ≤ 2C⁻¹((1-2b)T)^δ` (`exists_threshold`, from
`log T = o(T^δ)`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

/-- **The threshold `T₁(b)`.** -/
theorem exists_threshold {b C δ T₀ : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hC : 0 < C)
    (hδ : 0 < δ) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, T₁ ≤ T → 2 ≤ b * T ∧ T₀ ≤ (1 - 2 * b) * T ∧
      2 * Real.log T + centerConst ≤ 2 * C⁻¹ * ((1 - 2 * b) * T) ^ δ := by
  have h12 : 0 < 1 - 2 * b := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = C⁻¹ * (1 - 2 * b) ^ δ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have h1 : ∀ᶠ T in atTop, Real.log T ≤ κ / 2 * T ^ δ := by
    filter_upwards [(isLittleO_log_rpow_atTop hδ).bound (half_pos hκ0), eventually_ge_atTop 0]
      with T hT hT0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), Real.norm_eq_abs] at hT
    exact (le_abs_self _).trans hT
  have h2 : ∀ᶠ T in atTop, centerConst ≤ κ * T ^ δ :=
    ((tendsto_rpow_atTop hδ).const_mul_atTop hκ0).eventually_ge_atTop _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h1.and (h2.and ((eventually_ge_atTop (2 / b)).and
    ((eventually_ge_atTop (T₀ / (1 - 2 * b))).and (eventually_ge_atTop 0)))))
  refine ⟨max T₁ 1, by positivity, fun T hT => ?_⟩
  obtain ⟨ha, hc, hd, he, hf⟩ := hT₁ T (le_trans (le_max_left _ _) hT)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hb] at hd
    linarith
  · rw [div_le_iff₀ h12] at he
    linarith
  · rw [Real.mul_rpow h12.le hf]
    have : 2 * C⁻¹ * ((1 - 2 * b) ^ δ * T ^ δ) = 2 * (κ * T ^ δ) := by rw [hκ]; ring
    rw [this]
    linarith

/-- **Theorem C(d).** -/
theorem partD (η : Mollifier) : PartD η := by
  intro b hb hb2
  obtain ⟨-, hrest⟩ := transfer_partBounds_of kernelLimit_partFunctions kernelLimit_partMoments
  obtain ⟨δ, T₀, C, c, hδ, hδ4, -, hC, hc, Cpα, hCpα, hbd⟩ := hrest η
  obtain ⟨T₁, hT₁0, hT₁⟩ := exists_threshold (T₀ := T₀) hb hb2 hC hδ
  have hkp := kpConst_pos hC hCpα hb hb2
  refine ⟨thetaStar η + Real.log T₁, max (1 + kpConst C Cpα b 2) (lowConst C Cpα b),
    lt_max_of_lt_left (by linarith [hkp 2]), kpConst C Cpα b, hkp, ?_⟩
  intro θ Ω _ P _ Z hZ hθ
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  have hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα := fun Z hZ =>
    ⟨(hbd Ω P Z hZ).1, (hbd Ω P Z hZ).2.2.2.2.2.2⟩
  have hv : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → ∀ T z : ℝ, T₀ ≤ T → 0 ≤ z →
      ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
        P {ω | flowFreeEnergy P Z 1 * T + z * flowSize P Z 1 T ≤ flowGain Z 1 0 T 0 0 ω} :=
    fun Z hZ => (hbd Ω P Z hZ).2.2.2.2.2.1
  obtain ⟨hlim, hγ, hγc, -, hg, -, -⟩ := hbd Ω P Z₀ hZ₀
  have hR := unitLength_pos η θ
  obtain ⟨T, hTdef⟩ : ∃ T, T = 1 / unitLength η θ ^ 2 := ⟨_, rfl⟩
  have hTexp : T = Real.exp (θ - thetaStar η) := by
    rw [hTdef, unitLength_sq, one_div, ← Real.exp_neg, neg_sub]
  have hTT₁ : T₁ ≤ T := by
    rw [hTexp, ← Real.exp_log hT₁0]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨hB, hT₀, hlog⟩ := hT₁ T hTT₁
  have hG : flowGain (dilate (unitLength η θ) Z₀) b 0 1 0 0 = flowGain Z₀ (b * T) 0 T 0 0 := by
    rw [flowGain_dilate Z₀ hR hb, zero_div, smul_zero, ← hTdef]
    congr 1
    rw [hTdef]
    ring
  have hA : flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1 =
      flowSize P Z₀ 1 T := by
    rw [flowSize_dilate_one P Z₀ hR, ← hTdef]
  have hγ' : gammaZero η θ P (dilate (unitLength η θ) Z₀) * (1 - 2 * b) * Real.exp θ =
      flowFreeEnergy P Z₀ 1 * ((1 - 2 * b) * T) := by
    have h := gammaZero_dilate η θ P Z₀ hlim 1
    rw [← hTdef] at h
    calc _ = gammaZero η θ P (dilate (unitLength η θ) Z₀) * Real.exp θ * 1 * (1 - 2 * b) := by
          ring
      _ = _ := by rw [h]; ring
  have hγ0 : flowFreeEnergy P Z₀ 1 ≤ 0 := by linarith
  dsimp only
  rw [hG, hA, hγ']
  have hA0 : 0 ≤ flowSize P Z₀ 1 T := by linarith [Transfer.one_le_flowSize P Z₀ 1 T]
  refine ⟨?_, ?_, fun p hp => fixed_lp hδ hδ4 hC hCpα hsup hZ₀ hg hγ hγ0 hb hb2 hB hp⟩
  · refine le_trans ?_ (fixed_lower hδ hδ4 hC hCpα hsup hv hZ₀ hg hb hb2 hB hT₀ hlog)
    have hlc := lowConst_pos hC Cpα hb2
    gcongr
    exact le_max_right _ _
  · refine (fixed_upper hδ hδ4 hC hCpα hsup hZ₀ hg hγ hγ0 hb hb2 hB).trans ?_
    gcongr
    exact le_max_left _ _

end KPZ.SHF.TheoremCProof
