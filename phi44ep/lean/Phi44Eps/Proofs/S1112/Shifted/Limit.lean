module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.S10.Data.Late
import Phi44Eps.Proofs.S10.Data.Measures
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# The measure `𝒫_r` as a limit of lattice measures

Paper `paper/phi44eps.tex`, line 4278: "By Proposition `p.fix.unique` the measure `𝒫_r` is the limit, as `R → ∞`, of the measures that give the points `x/R` the weights `R^{-α}G_{rR}(x)`."

The factor `R^{-α}χ_{rR}` converges to `χ̄_* r^α`. This is read from the convergence of the measures `μ_{1,R} = P_R/χ̄_R`, whose total mass is `1/χ̄_R`; since `y_R` is bounded (Theorem A), the limit of the masses is not zero.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Shifted

/-- `P_{N_k} → P_*` and `χ̄_{N_k} → χ̄_* > 0` for the critical field with `g = 1`. -/
theorem exists_limits (h : FixedPointUniqueness.partShapes.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    CriticalObjectsWellDefined ε 1 ∧ 0 < fixedScaledChi ε ∧ ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
      ConvergesPolynomially (fun k => runningProfile ε 1 (criticalMass ε 1) (N k)) (fixedProfile ε) ∧
      Tendsto (fun k => scaledChi ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (fixedScaledChi ε)) := by
  obtain ⟨ε₁, hε₁, H1⟩ := FixedData.exists_limits_shapes h
  obtain ⟨R₀, hR₀, hA⟩ := criticalPoint
  obtain ⟨c, C, ε₂, -, hC, hε₂, H2⟩ := hA R₀ le_rfl
  refine ⟨min (min ε₁ ε₂) (1 / 10), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨hwd, -, -, hbd, -⟩ := H2 ε h0 e2 1 one_pos
  have hp : IsFlowParam ε 1 (criticalMass ε 1) := ⟨h0.le, e3.le, one_pos, fun h => by simp at h⟩
  have hm : 0 < cutMass ε 1 := FixedData.cutMass_one_pos (by linarith)
  set χ : ℝ → ℝ := scaledChi ε 1 (criticalMass ε 1)
  have hχ (R : ℝ) (hR : 0 < R) : 0 < χ R :=
    mul_pos (Real.rpow_pos_of_pos hR _) (shapeSeries ε 1 _ R hp hR (hwd.cutSusceptibility_lt_top R hR)).chi_pos
  -- the total masses of `μ_{1,R}`
  set m := ∫ _z, (1 : ℝ) ∂(fixedShape ε 1 : Measure (Fin 2 → Space)) with hmdef
  have hinv (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) : Tendsto (fun k => (χ (N k))⁻¹) atTop (𝓝 m) := by
    obtain ⟨-, a1, a2⟩ := H1 ε h0 e1 N hN
    have b1 := (a2 1 le_rfl (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.2
    have b2 := (a1 (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.2
    have hP := (H1 ε h0 e1 N hN).1
    have e : ∫ _v, (1 : ℝ) ∂fixedProfile ε = 1 := by simp
    rw [e] at b2
    have b3 := b1.div b2 one_ne_zero
    rw [div_one] at b3
    refine b3.congr' ?_
    filter_upwards [b2.eventually_ne one_ne_zero, hN.eventually_gt_atTop 0] with k hk hk0
    have c1 : ∫ _z, (1 : ℝ) ∂(runningShape ε 1 (criticalMass ε 1) (N k) 1 : Measure (Fin 2 → Space)) =
        (χ (N k))⁻¹ * ∫ _v, (1 : ℝ) ∂runningProfile ε 1 (criticalMass ε 1) (N k) := by
      rw [FixedData.runningShape_one_eq hp hk0 (hwd.cutSusceptibility_lt_top _ hk0), integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (hχ _ hk0).le), smul_eq_mul]
      congr 1
      exact integral_map measurable_displacementConfig.aemeasurable aestronglyMeasurable_const
    exact (congrArg (· / _) c1).trans (mul_div_cancel_right₀ _ hk)
  have hmpos : 0 < m := by
    set B := 1 + C * (C * (ε + 1)) with hB
    have hB0 : 0 < B := by positivity
    have hle : cutMass ε 1 / B ≤ m := by
      refine ge_of_tendsto (hinv _ tendsto_natCast_atTop_atTop) ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R₀] with k hk
      have hk0 : 0 < (k : ℝ) := hR₀.trans_le hk
      obtain ⟨-, c2, -, -, -, -, c7⟩ := hbd k hk
      have hlog : 0 ≤ Real.log (k / R₀) := Real.log_nonneg ((one_le_div hR₀).2 hk)
      have c8 : (1 + Real.log (k / R₀))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have c9 : runningMass ε 1 (criticalMass ε 1) k ≤ B := by
        have c10 : ε + (1 + Real.log (k / R₀))⁻¹ ≤ ε + 1 := by linarith
        have c11 := mul_le_mul_of_nonneg_left (c7.trans (mul_le_mul_of_nonneg_left c10 hC.le)) hC.le
        linarith
      rw [runningMass_eq_mul_scaledChi] at c9
      rw [← one_div, div_le_div_iff₀ hB0 (hχ k hk0), one_mul]
      exact c9
    exact (div_pos hm hB0).trans_le hle
  have hfix : fixedScaledChi ε = m⁻¹ := by
    have h1 : Tendsto (fun R : ℝ => runningMass ε 1 (criticalMass ε 1) R) atTop (𝓝 (cutMass ε 1 * m⁻¹)) := by
      refine tendsto_of_seq_tendsto fun N hN => ?_
      refine (((hinv N hN).inv₀ hmpos.ne').const_mul (cutMass ε 1)).congr fun k => ?_
      rw [inv_inv, ← runningMass_eq_mul_scaledChi]
      rfl
    rw [fixedScaledChi, fixedMass, h1.limUnder_eq, mul_div_cancel_left₀ _ hm.ne']
  refine ⟨hwd, hfix ▸ inv_pos.2 hmpos, fun N hN => ⟨(H1 ε h0 e1 N hN).2.1, ?_⟩⟩
  rw [hfix]
  refine ((hinv N hN).inv₀ hmpos.ne').congr fun k => ?_
  rw [inv_inv]

end Phi44Eps.Proofs.Shifted
