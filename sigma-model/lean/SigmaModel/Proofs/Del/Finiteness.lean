module

public import SigmaModel.Statements.Del.Assembly

/-!
# x.del.diskCost (P2:L6292–6297)
The pair inequality and the bound for the sum over centres.
-/

@[expose] public section

namespace SigmaModel

open Del MeasureTheory
open scoped ENNReal

theorem DelPairL2.proof : DelPairL2.Stmt := by
  intro R n _ f hf μ ν pair h₁ h₂
  have hmeas : Measurable (fun q => ENNReal.ofReal (‖f q‖^2)) :=
    (hf.norm.pow_const 2).ennreal_ofReal
  unfold pairCost
  calc
    _ ≤ ∫⁻ z, 2 * ENNReal.ofReal (‖f z.1‖^2) +
        2 * ENNReal.ofReal (‖f z.2‖^2) ∂pair := by
      apply lintegral_mono
      intro z
      have h := norm_sub_le (f z.1) (f z.2)
      have hsq : ‖f z.1 - f z.2‖^2 ≤ 2*‖f z.1‖^2 + 2*‖f z.2‖^2 := by
        nlinarith [norm_nonneg (f z.1 - f z.2), sq_nonneg (‖f z.1‖ - ‖f z.2‖),
          mul_nonneg (sub_nonneg.mpr h)
            (show 0 ≤ ‖f z.1‖ + ‖f z.2‖ + ‖f z.1 - f z.2‖ by positivity)]
      have hh := ENNReal.ofReal_le_ofReal hsq
      rwa [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hh
    _ = 2 * (∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂pair.map Prod.fst) +
        2 * (∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂pair.map Prod.snd) := by
      rw [lintegral_add_left (by fun_prop)]
      have hF : Measurable (fun z : Spins R n × Spins R n => ENNReal.ofReal (‖f z.1‖^2)) :=
        hmeas.comp measurable_fst
      have hG : Measurable (fun z : Spins R n × Spins R n => ENNReal.ofReal (‖f z.2‖^2)) :=
        hmeas.comp measurable_snd
      rw [lintegral_const_mul _ hF, lintegral_const_mul _ hG,
        lintegral_map hmeas measurable_fst, lintegral_map hmeas measurable_snd]
    _ ≤ _ := by gcongr

theorem DelDiskL2.proof : DelDiskL2.Stmt := delDiskL2Assembly DelPairL2.proof

end SigmaModel
