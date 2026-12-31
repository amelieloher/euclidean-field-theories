module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Bounds
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Rate
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Theorem D(a) of the SHF paper, given Theorem C

Source: `paper-shf/sections/06-fluctuations.tex:185-187` (proof of Theorem D(a)): "By Theorem
C(c), `‖G^{θ,b}_{0,T}(0,0) - G_θ(T)‖_p ≤ C(p,b,θ)` for large `T`. By (e.dict.theta) and
Proposition 2.4(ii)-(iv), `‖G_θ(T) - γ₀e^θT‖_p ≤ C(p) A_*(T/R_*²) ≤ C(p)(T/R_*²)^{1/2-δ}`. So
`G^{θ,b}_{0,T}(0,0)/T → γ₀e^θ` in every `L^p`."

* `flowSize_le_rpow`: `A_*(S) ≤ C S^{1/2-δ}` for `S ≥ 1` (Proposition 2.4(iii) with `A_*(1) = 1`);
* `theoremD_partA_of`: Theorem D(a) for `dilate R_*(θ) Z₀`, given `TheoremC.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremDProof

/-- `A_*(1) = 1`. -/
theorem flowSize_one_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω) :
    flowSize P Z 1 1 = 1 := by
  unfold flowSize
  rw [ite_eq_right (by norm_num)]

/-- `1 ≤ A`. -/
theorem one_le_flowSize {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) :
    1 ≤ flowSize P Z b T := by
  unfold flowSize
  split_ifs
  · linarith [Real.sqrt_nonneg (variance (flowGain Z b 0 T 0 0) P)]
  · exact le_rfl

/-- **`A_*(S) ≤ C S^a` with `a = 1/2 - δ ≤ 1/2`** for `S ≥ 1` (Proposition 2.4(iii)). -/
theorem flowSize_le_rpow (η : Mollifier) : ∃ C a : ℝ, 0 < C ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ → ∀ S : ℝ, 1 ≤ S → flowSize P Z₀ 1 S ≤ C * S ^ a := by
  obtain ⟨δ, T₀, C, c, hδ0, hδ, -, hC, -, Cpα, -, hB⟩ := transfer_partBounds.2 η
  refine ⟨C, 1 / 2 - δ, hC, by linarith, by linarith, fun Ω _ P _ Z₀ hZ₀ S hS => ?_⟩
  obtain ⟨-, -, -, -, hiii, -, -⟩ := hB Ω P Z₀ hZ₀
  have h := (hiii 1 S le_rfl hS).2
  rwa [flowSize_one_one, div_one, div_one] at h

/-- **Theorem D(a)**, given Theorem C: for `b > 0` and `p ≥ 1`,
`‖G^{θ,b}_{0,T}(0,0)/T - γ₀e^θ‖_p → 0`. -/
theorem theoremD_partA_of (hC : TheoremC.Stmt) (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀)
    (θ b p : ℝ) (hb : 0 < b) (hp : 1 ≤ p) :
    Tendsto (fun T => eLpNorm (fun ω => flowGain (dilate (unitLength η θ) Z₀) b 0 T 0 0 ω / T -
      gammaZero η (thetaStar η) P Z₀ * Real.exp θ) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  obtain ⟨C₁, c₁, -, -, hη⟩ := hC
  obtain ⟨δ, C, c, -, -, -, -, Cp, Cpα, hCp, -, -, -, -, hmain⟩ := hη η
  obtain ⟨-, -, -, hc⟩ := hmain θ Ω P (dilate (unitLength η θ) Z₀) ⟨Z₀, hZ₀, rfl⟩
  obtain ⟨C', T₀', -, Cpb, hCpb, hD⟩ := theoremD_bounds η
  obtain ⟨-, hD'⟩ := hD Ω P Z₀ hZ₀
  obtain ⟨-, hbd, -⟩ := hD' θ
  obtain ⟨Cg, a, hCg, ha0, ha1, hg⟩ := flowSize_le_rpow η
  set R := unitLength η θ with hRdef
  have hR : 0 < R := unitLength_pos η θ
  have hR2 : 0 < R ^ 2 := by positivity
  set γ := gammaZero η (thetaStar η) P Z₀ * Real.exp θ with hγ
  set Kb := Cp p * (1 + max (Real.log (R ^ 2 / b)) 0 + if R ^ 2 < b then b / R ^ 2 else 0)
    with hKb
  have hKb0 : 0 ≤ Kb := by
    refine mul_nonneg (hCp p).le ?_
    have h1 : 0 ≤ max (Real.log (R ^ 2 / b)) 0 := le_max_right _ _
    have h2 : 0 ≤ (if R ^ 2 < b then b / R ^ 2 else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    linarith
  refine tendsto_eLpNorm_div (g := fun T => Kb + Cpb p * Cg * ((R ^ 2)⁻¹ * T) ^ a)
    (tendsto_rate Kb (Cpb p * Cg) (R ^ 2)⁻¹ a (by positivity) (by linarith)) ?_
  filter_upwards [eventually_gt_atTop (2 * max b (R ^ 2)), eventually_ge_atTop (R ^ 2)]
    with T hT hTR
  have hT2 : 2 * R ^ 2 < T := lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hT
  have hS : 1 ≤ T / R ^ 2 := by rw [le_div_iff₀ hR2]; linarith
  have h1 := hc b T p hb hT hp
  have h2 := (hbd T hT2).2.2 p hp
  rw [flowSize_dilate_one P Z₀ hR] at h2
  have h2' : eLpNorm (fun ω => flowGain (dilate R Z₀) (R ^ 2) 0 T 0 0 ω - γ * T)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpb p * Cg * ((R ^ 2)⁻¹ * T) ^ a) := by
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hg Ω P Z₀ hZ₀ _ hS) (hCpb p).le
  have hsum := eLpNorm_add_le_ofReal hp hKb0
    (mul_nonneg (mul_nonneg (hCpb p).le hCg.le)
      (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hR2.le) (by linarith)) _)) h1 h2'
  refine le_trans (le_of_eq ?_) hsum
  congr 1
  funext ω
  ring

end KPZ.SHF.TheoremDProof
