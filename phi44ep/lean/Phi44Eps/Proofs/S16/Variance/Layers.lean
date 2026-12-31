module

public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Interval

/-!
# The variances of the layers decrease

Paper `paper/phi44eps.tex`, line 6383. The target is `layerVarianceMono`. For the base `(ρ,k)` and `Y = Y'_v` the mean of `ϑ_i` is `var(Y) - var(E[Y | h_{ρ_i}])`. By the identity between two lengths (Lemma 16.7) the last
variance increases as `ρ_i` decreases, and `var(Y) ≤ E[Y²] ≤ Γ_{κ'}[v]` by e.obs.var.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

open ObsVariance

/-- **The numbers `ϑ_i` decrease** (`Phi44Eps.LayerVarianceMono.Stmt`, line 6383). -/
theorem layerVarianceMono : Phi44Eps.LayerVarianceMono.Stmt := by
  intro M hM ρ κ' v k hκ i hi
  have h0 := hM.s₀_pos
  have hexp : Real.exp (-(i : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have hρ : 0 < ρ := pos_of_mul_pos_left ((by linarith : 0 < 4 * M.s₀).trans_le hi) (Real.exp_pos _).le
  have hle (j : ℕ) : layerLength ρ j ≤ ρ := mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by simp))
  have hs : M.s₀ < layerLength ρ i := by linarith
  have hb : M.IsBase (.ofReal ρ) k := ⟨⟨ENNReal.ofReal_pos.2 hρ, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ).2 (hs.trans_le (hle i))⟩
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  set Y : M.Fld → ℝ := M.fast (.ofReal ρ) k κ' (v k) with hY
  have c2 : MemLp (M.centred (.ofReal ρ) k (v k)) 2 (M.etaLaw (.ofReal ρ) k) := ((obsCovariance M hM _ k hb).1 (v k) 2 (by simp)).sub (memLp_const _)
  have mY : Measurable Y := by
    have h1 : Measurable (M.centred (.ofReal ρ) k (v k)) := by
      unfold ObsModel.centred ObsModel.obs
      exact ((by fun_prop : Continuous fun η : M.Fld => v k ⬝ᵥ η).measurable.const_mul _).sub_const _
    exact h1.sub (Lp.stronglyMeasurable _).measurable
  have Y2 : MemLp Y 2 (M.etaLaw (.ofReal ρ) k) := c2.sub (Lp.memLp _)
  let F : M.Fld × M.Fld → ℝ := fun p => Y p.2
  have F2 : MemLp F 2 (M.fieldEtaLaw (.ofReal ρ) k) := (memLp_map_measure_iff (μ := M.fieldEtaLaw (.ofReal ρ) k) (f := Prod.snd) mY.aestronglyMeasurable measurable_snd.aemeasurable).1 Y2
  have e (R : ℝ≥0∞) (q : M.Fld) : Var[Y; M.etaLaw R q] = Var[F; M.fieldEtaLaw R q] :=
    variance_map (μ := M.fieldEtaLaw R q) (Y := Prod.snd) mY.aemeasurable measurable_snd.aemeasurable
  have key (j : ℕ) (hj : M.s₀ < layerLength ρ j) := variance_eq hM hb.chain hj.le (ENNReal.ofReal_le_ofReal (hle j)) F2
  have eL (j : ℕ) : M.layerVar ρ κ' v j k = fun q => Var[F; M.fieldEtaLaw (.ofReal (layerLength ρ j)) q] := funext fun q => e _ q
  have hV : Var[F; M.fieldEtaLaw (.ofReal ρ) k] ≤ M.response (.ofReal ρ) k κ' (v k) (v k) := by
    rw [← e]
    refine (variance_le_expectation_sq mY.aestronglyMeasurable).trans ?_
    rw [(slowPartForm M hM _ k hb κ' hκ (v k)).2.2.2.2.1]
    refine le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hκ.le) (integral_nonneg fun η => ?_))
    simpa using (ObsForm.mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg _
  refine ⟨?_, ?_, fun h1 => ?_⟩
  · rw [eL]
    exact (key i hs).1
  · rw [eL]
    refine le_trans ?_ hV
    rw [(key i hs).2]
    exact le_add_of_nonneg_right (meanVar_nonneg F)
  · have hl : layerLength ρ i ≤ layerLength ρ (i - 1) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hρ.le
      exact_mod_cast Nat.sub_le i 1
    have h2 := (interval_identity hM hb hs hl (ENNReal.ofReal_le_ofReal (hle (i - 1))) F2).2
    have h3 : 0 ≤ ∫ t in Ioc (layerLength ρ i) (layerLength ρ (i - 1)), scaleRate M (.ofReal ρ) k F t :=
      setIntegral_nonneg measurableSet_Ioc fun t ht => scaleRate_nonneg hM (hs.trans ht.1) F
    rw [eL, eL]
    linarith [(key i hs).2, (key (i - 1) (hs.trans_le hl)).2]

end Phi44Eps.Proofs
