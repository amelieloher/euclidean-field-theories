module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Translate
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.PartA
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.PartD
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Corollary 1.2 of the SHF paper: one disk, given Theorem C

Source: `paper-shf/sections/06-fluctuations.tex:204` (Step 1 of the proof of Corollary 1.2), with
the bound of Theorem C(e) in place of Lemma 6.2: for a reference limit point `Z₀`, a centre
`e ∈ ℝ²` and `T ≥ T₁`,
`‖log(T⁻¹ Z₀_{0,T}(B̄(e, √T) × ℝ²)) - γ_* T‖₁ ≤ K T^a` with `a ≤ 1/2`.

The paper uses unit disks, (T.inv) and Lemma 6.2 passed to the limit by lower semicontinuity.
Here the disks have radius `√T`: by the scaling `R_*(θ_* + log T) = T^{-1/2}`, the disk
`B̄(e, √T)` at time `T` is the disk `B̄(0, 1)` at time `1` of the `(θ_* + log T)`-limit point
`dilate T^{-1/2} (translate 0 e Z₀)`, to which Theorem C(e) (with `d = 1`) applies, and
`A_{θ_*+log T}(1) = A_*(T) ≤ C T^{1/2-δ}`. The count of disks in Step 2 is then `q²/(cT)`
instead of `q²/c`, and the factor `T` is recovered from the mass `T e^{γ_* T}` of each disk.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

open TheoremDProof

/-- **One disk** (Theorem C(e) with `d = 1`, at the parameter `θ_* + log T`, for a translate). -/
theorem disk_bound (hC : TheoremC.Stmt) (η : Mollifier) :
    ∃ T₁ K a : ℝ, 1 ≤ T₁ ∧ 0 ≤ K ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ → ∀ (e : Plane) (T : ℝ), T₁ ≤ T →
      eLpNorm (fun ω => Real.log (ENNReal.ofReal T⁻¹ *
          Z₀ 0 T ω (Metric.closedBall e (Real.sqrt T) ×ˢ Set.univ)).toReal -
            flowFreeEnergy P Z₀ 1 * T) (ENNReal.ofReal 1) P ≤
        ENNReal.ofReal (K * T ^ a) := by
  obtain ⟨C₁, c₁, -, -, hη⟩ := hC
  obtain ⟨δ, C, c, -, -, -, -, Cp, Cpα, -, -, -, -, hE, -⟩ := hη η
  obtain ⟨θ₀, Cd, -, Cpd, hCpd, hEd⟩ := hE 1 one_pos
  obtain ⟨Cg, a, hCg, ha0, ha1, hg⟩ := flowSize_le_rpow η
  obtain ⟨δ', T₀', C', c', -, -, -, -, -, Cpα', -, hB⟩ := transfer_partBounds.2 η
  refine ⟨max 1 (Real.exp (θ₀ - thetaStar η)), Cpd 1 * Cg, a, le_max_left _ _,
    mul_nonneg (hCpd 1).le hCg.le, ha0, ha1, fun Ω _ P _ Z₀ hZ₀ e T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  set Y := translate 0 e Z₀ with hYdef
  have hY := translate_isRefLimitPoint hZ₀ e
  have hγY := flowFreeEnergy_translate hZ₀ e
  set θ' := thetaStar η + Real.log T with hθ'def
  set RW := unitLength η θ' with hRWdef
  have hRW : RW = (Real.sqrt T)⁻¹ := by
    rw [hRWdef, hθ'def, unitLength_add_log η _ hT0, unitLength_thetaStar, one_mul]
  have hRW0 : 0 < RW := unitLength_pos η θ'
  have hRW2 : RW ^ 2 = T⁻¹ := by rw [hRW, inv_pow, Real.sq_sqrt hT0.le]
  have hθ' : θ₀ ≤ θ' := by
    have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
    rw [Real.log_exp] at this
    rw [hθ'def]
    linarith
  have hLp := ((hEd θ' Ω P (dilate RW Y) ⟨Y, hY, rfl⟩).2 hθ').1 1 le_rfl
  rw [gammaZero_dilate_eq η θ' P Y (hB Ω P Y hY).1, gammaZero_mul_exp η θ' P Y,
    flowSize_dilate_one P Y hRW0, ← hRWdef, hRW2, hγY, one_div, inv_inv, div_inv_eq_mul] at hLp
  have hmass (ω : Ω) : dilate RW Y 0 1 ω (Metric.closedBall (0 : Plane) 1 ×ˢ Set.univ) =
      ENNReal.ofReal T⁻¹ * Z₀ 0 T ω (Metric.closedBall e (Real.sqrt T) ×ˢ Set.univ) := by
    rw [measure_dilate_ball Y hRW0, smul_zero, hRW2, one_div, inv_inv,
      show 1 / RW = Real.sqrt T by rw [hRW, one_div, inv_inv], hYdef, measure_translate_ball]
  refine le_trans (le_of_eq ?_) (hLp.trans (ENNReal.ofReal_le_ofReal ?_))
  · congr 1
    funext ω
    simp only []
    rw [hmass]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg Ω P Y hY T hT1) (hCpd 1).le

end KPZ.SHF.LargeDisksProof
