module

public import SigmaModel.Statements.FormCalc.TwoLabels
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual

/-!
# HodgeNormDual

Graph projection and Cauchy–Schwarz for the inverse norm and the energy
of L5895–L5900 and L5928–L5933.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc

theorem HodgeNormDual.proof : HodgeNormDual.Stmt := by
  classical
  intro 𝕜 _ ι _ n p ν w F m
  let G := hodgeGraph 𝕜 ν w p
  have hr := Bg.MinPairResidual.proof 𝕜 _ _ G F
  have hpair (P : WithLp 2 (FormSp 𝕜 ν (p + 1) × PairSp 𝕜 ν p)) (hP : P ∈ G) :
      ⟪F, P.fst⟫_𝕜 = ⟪m, P⟫_𝕜 := by
    have h := hr.2.1.2 P hP
    rw [WithLp.prod_inner_apply]
    change ⟪F, P.fst⟫_𝕜 =
      ⟪(minPair G F).fst, P.fst⟫_𝕜 + ⟪(minPair G F).snd, P.snd⟫_𝕜
    simpa only [RCLike.ofReal_one, one_mul] using h.symm
  refine ⟨?_, hpair, hr.2.2.2.symm⟩
  intro V hfin
  by_cases hm : m = 0
  · have hdom : ∃ P ∈ G, P.fst = V := by
      by_contra! h
      apply hfin
      unfold hodgeEnergy
      simp only [iInf_eq_top]
      intro P hP hPV
      exact (h P hP hPV).elim
    obtain ⟨P, hP, hPV⟩ := hdom
    have h := hpair P hP
    rw [hm, inner_zero_left, hPV] at h
    simp [h]
  have hm₀ : ENNReal.ofReal (‖m‖ ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sq_pos_of_pos (norm_pos_iff.mpr hm))
  unfold hodgeEnergy
  simp_rw [ENNReal.mul_iInf_of_ne hm₀ ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun hP => le_iInf fun hPV => ?_
  rw [← hPV, hpair P hP, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm m P) 2)

end SigmaModel.FormCalc
