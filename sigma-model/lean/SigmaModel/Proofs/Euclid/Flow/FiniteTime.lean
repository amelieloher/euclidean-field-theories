module

public import SigmaModel.Proofs.Euclid.Flow.PathIntegral
public import SigmaModel.Proofs.Euclid.Flow.InverseJets

/-! Smooth finite-time solution operator for the additive integral equation,
P2:L2581, L2635. -/

public section

namespace SigmaModel.EuclidFlowTools

open Set MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [CompleteSpace E] {T : ℝ}

omit [ProperSpace E] [CompleteSpace E] in
private theorem weighted_inverse (u : C(Set.Icc (0 : ℝ) T,E)) (a : ℝ) :
    pathWeightCLM (expWeight (-a)) (pathWeightCLM (expWeight a) u) = u := by
  ext t
  rw [pathWeightCLM_apply, pathWeightCLM_apply, expWeight_apply, expWeight_apply,
    smul_smul, ← Real.exp_add]
  simp

/-- For any fixed finite horizon the solution is a smooth function of its
continuous additive forcing. Its derivatives grow polynomially in the forcing norm. -/
theorem finite_time_solution {F : E → E} {L : NNReal} (hF : LipschitzWith L F)
    (hFs : ContDiff ℝ (⊤ : ℕ∞) F)
    (hj : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r F z‖ ≤ C*(1+‖z‖)^k) (hT : 0 ≤ T) :
    ∃ S : C(Set.Icc (0 : ℝ) T,E) → C(Set.Icc (0 : ℝ) T,E),
      (∀ f u, u = f + pathIntegralCLM hT (pathCompose F hFs.continuous u) → S f = u) ∧
      ContDiff ℝ (⊤ : ℕ∞) S ∧
      ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        ∀ f, ‖iteratedFDeriv ℝ r S f‖ ≤ C*(1+‖f‖)^k := by
  let a : NNReal := L+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hLa : L/a < 1 := (div_lt_one ha).mpr (by simp [a])
  let B := weightedVolterra hT (a : ℝ) F hFs.continuous
  obtain ⟨R,hR,hRl,hRs,_,hRj⟩ := smooth_contraction_inverse
    (weightedVolterra_lipschitz hF ha hT) hLa
    (contDiff_weightedVolterra hFs hT (a : ℝ))
    (fun r => weightedVolterra_jets hFs hj hT (a : ℝ) r)
  let P : C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
    pathWeightCLM (expWeight (-(a : ℝ)))
  let Q : C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
    pathWeightCLM (expWeight (a : ℝ))
  have hQP (u : C(Set.Icc (0 : ℝ) T,E)) : Q (P u) = u := by
    simpa [P,Q] using weighted_inverse u (-(a : ℝ))
  let S := Q ∘ R ∘ P
  refine ⟨S, ?_, Q.contDiff.comp (hRs.comp P.contDiff), ?_⟩
  · intro f u hu
    have he : P u - B (P u) = P f := by
      have h := congrArg P hu
      rw [map_add] at h
      have hb : B (P u) = P (pathIntegralCLM hT (pathCompose F hFs.continuous u)) := by
        ext t
        change weightedVolterra hT (a : ℝ) F hFs.continuous (P u) t =
          pathWeightCLM (expWeight (-(a : ℝ)))
            (pathIntegralCLM hT (pathCompose F hFs.continuous u)) t
        rw [weightedVolterra_apply, pathWeightCLM_apply, expWeight_apply,
          pathIntegralCLM_apply]
        change Real.exp (-(a : ℝ)*t) • (∫ s in 0..(t : ℝ), F (pathExtend hT (Q (P u)) s)) = _
        rw [hQP]
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.2.1] at hs
        let r : Set.Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
        change F (pathExtend hT u r) = pathExtend hT (pathCompose F hFs.continuous u) r
        rw [pathExtend_eq, pathExtend_eq, pathCompose_apply]
      rw [hb, h]
      abel
    change Q (R (P f)) = u
    rw [← he, hRl, hQP]
  · intro r
    obtain ⟨C,k,hC,h⟩ := hRj r
    refine ⟨‖Q‖*C*(1+‖P‖)^k*‖P‖^r,k,by positivity,fun f => ?_⟩
    change ‖iteratedFDeriv ℝ r (Q ∘ R ∘ P) f‖ ≤ _
    refine (Q.norm_iteratedFDeriv_comp_left (hRs.comp P.contDiff).contDiffAt
      (by simp)).trans ?_
    rw [P.iteratedFDeriv_comp_right hRs f (by simp)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg Q)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP : 1+‖P f‖ ≤ (1+‖P‖)*(1+‖f‖) := by
      nlinarith [P.le_opNorm f, norm_nonneg P, norm_nonneg f]
    have h' := (h (P f)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ 1+‖P f‖) hP k) hC)
    rw [mul_pow] at h'
    calc
      _ ≤ ‖Q‖ * (C * ((1+‖P‖)^k * (1+‖f‖)^k) * ‖P‖^r) := by gcongr
      _ = _ := by ring

end
end SigmaModel.EuclidFlowTools

