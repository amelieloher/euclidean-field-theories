module

public import Phi44Eps.Statements.S18A.HeatBathStatements
import Phi44Eps.Proofs.S18A.ToIsing.Covariance
import Phi44Eps.Proofs.S18A.ToIsing.Length
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Phi44Eps.Proofs.S18A.ToIsing.Susceptibility

/-!
# From the observation to the Ising spins: Lemma A.3

Paper `paper/phi44eps.tex`, `l.heatbath.transfer` (line 9413). The target is `observationToIsing`. With the constants `K` of Definition 15.2, `B = K.C`, `X = chiBound K s₀` and `r₀ = shortLength B` the constant is
`max(1, 4B e^{B/2}) + 2X e^{X r₀^{-2}}`. The first term is for part (i) (`heatBathLength_le`), the second for part (ii) (`covariance_le`). Any `ḡ₀ ≤ 1`, `R_* ≥ 1` and `ε_* ≤ 1/5` are allowed.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ToIsing

/-- The constant of part (i). -/
private noncomputable def lengthConst (K : GoodTorusConstants) : ℝ := max 1 (4 * K.C * Real.exp (K.C / 2))

/-- The constant `c` with `var_{s₀,η}(F) ≤ c 𝓗_{s₀,η}(F)`. -/
private noncomputable def varianceConst (K : GoodTorusConstants) (s : ℝ) : ℝ := 2 * Real.exp (chiBound K s * shortLength K.C ^ (-2 : ℝ))

private theorem cov_const_nonneg (K : GoodTorusConstants) (s : ℝ) : 0 ≤ chiBound K s * varianceConst K s :=
  mul_nonneg (chiBound_nonneg K s) (mul_nonneg two_pos.le (Real.exp_pos _).le)

end ToIsing

open ToIsing

/-- **Lemma A.3, From the observation to the Ising spins** (`Phi44Eps.ObservationToIsing.Stmt`, `l.heatbath.transfer`, line 9414). -/
theorem observationToIsing : Phi44Eps.ObservationToIsing.Stmt := by
  intro K
  have hL1 : 1 ≤ lengthConst K := le_max_left _ _
  refine ⟨fun s => lengthConst K + chiBound K s * varianceConst K s, fun s => add_pos_of_pos_of_nonneg (one_pos.trans_le hL1) (cov_const_nonneg K s), 1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with Rstar hR
  refine ⟨1 / 5, by norm_num, fun M gbar Rmax hgbar hS hg => ?_⟩
  have hM := hS.isAdmissible le_rfl (one_pos.trans_le hR)
  have hs1 : 1 ≤ M.s₀ := hR.trans hS.Rstar_le
  have hI : M.ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hM.ε_nonneg, hM.ε_le⟩
  have hlam : M.lam < 0 := neg_pos.1 (hM.param.2 hg)
  have hb0 : 0 < -M.lam := neg_pos.2 hlam
  have hgood := hS.good
  have hcoup := (hS.coupling_le M.s₀ le_rfl).trans hgbar
  rw [hg] at hgood hcoup
  have hB := ising_coupling_le hI hlam hgood
  have hX := ising_chi_le hI hlam hgood hs1 ⟨hS.Rstar_le, by linarith [hS.lt_Rmax]⟩ hcoup
  have hα : 0 ≤ alphaExp M.ε ∧ alphaExp M.ε ≤ 2 := by
    unfold alphaExp
    constructor <;> linarith [hI.1, hI.2]
  have hθ1 : M.θ ≤ 1 := (cutMass_le hI hM.s₀_pos).trans (Real.rpow_le_one_of_one_le_of_nonpos hs1 (neg_nonpos.2 hα.1))
  refine ⟨fun κ hκ => ?_, fun r hr _ h p F hF => ?_⟩
  · refine (heatBathLength_le hM hg hθ1 hκ).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · refine le_trans (max_le_max le_rfl ?_) (le_add_of_nonneg_right (cov_const_nonneg K M.s₀))
      exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by linarith [K.C_pos])
    · exact Real.rpow_nonneg (zeroResponse_nonneg hM hκ) _
  · have hr0 := shortLength_pos K.C_pos
    have hd : cutMass M.ε (shortLength K.C) ≤ shortLength K.C ^ (-2 : ℝ) :=
      (cutMass_le hI hr0).trans (Real.rpow_le_rpow_of_exponent_ge hr0 (shortLength_lt_one K.C_pos).le (neg_le_neg hα.2))
    have hV (η : M.Fld) (F : M.Fld → ℝ) (hF : Measurable F) :
        Var[F; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ varianceConst K M.s₀ * heatBathForm (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) F := by
      rw [hg]
      have h1 := variance_le_heatBathForm ⟨hS.ε_pos, hM.ε_le⟩ K.C_pos hlam hB hs1 η hF
      have hH : 0 ≤ heatBathForm (torusCutLaw M.N M.ε ⊤ M.lam M.s₀ η) F := cutForm_nonneg hI hlam hM.s₀_pos η hF
      have hd0 : 0 ≤ shortLength K.C ^ (-2 : ℝ) := Real.rpow_nonneg hr0.le _
      have hχ := (mul_le_mul_of_nonneg_left hd (chi_nonneg hI hlam hM.s₀_pos)).trans (mul_le_mul_of_nonneg_right hX hd0)
      refine h1.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hχ) (mul_nonneg two_pos.le hH)).trans_eq ?_)
      rw [varianceConst]
      ring
    have h2 := covariance_le hM hS.ε_pos hg hθ1 (c := varianceConst K M.s₀) (mul_nonneg two_pos.le (Real.exp_pos _).le) (X := chiBound K M.s₀) (by rw [hg]; exact hX) hV hr h p hF
    refine h2.trans ?_
    gcongr
    exact le_add_of_nonneg_left (zero_le_one.trans hL1)

end Phi44Eps.Proofs
