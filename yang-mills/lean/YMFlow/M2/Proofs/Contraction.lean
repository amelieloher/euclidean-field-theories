module

public import YMFlow.M2.Proofs.Contraction.Step4

/-!
# t.contraction (Theorem 10.2, 10:349-410)

Assembly: the first and second derivatives (`order1`, `order2`), the third (l.thirdorder) and the numbers
`λ_m` (`step2`) are of order `u + 1/2`. The steps are in `Contraction/Step1` … `Step4`.
Not used: l.thirdstep and l.gauge (they enter through l.thirdorder only).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

/-- **t.contraction** (Theorem 10.2). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.ThirdOrder.Stmt N ε K) → (_root_.YMFlow.M2.Localisation.Stmt N ε K) →
    (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.M2.ScalingAll.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.ThirdStep.Stmt N ε K) →
    (_root_.YMFlow.M2.GaugeStep.Stmt N ε K) → (_root_.YMFlow.M2.Pullback.Stmt N ε K) →
    (_root_.YMFlow.M2.Orbit.Stmt N) → (_root_.YMFlow.Covariance.Stmt N ε K) →
    (_root_.YMFlow.Uniform.Stmt N ε K) → _root_.YMFlow.M2.Contraction.Stmt N ε K := by
  intro N ε K h3 hloc hQF hSc hKm _ _ hPb hO hC hU u cdec Cdec C2 C3 D hD ε₁ hε
  have hS := hSc.2.2.1
  obtain ⟨Ca, hCa0, hCa⟩ := order1 h3 hloc hQF hS hKm hPb hO hC hU u cdec Cdec C2 C3 hD hε
  obtain ⟨Cb, hCb0, hCb⟩ := order2 h3 hloc hQF hS hKm hPb hO hC hU u cdec Cdec C2 C3 hD hε
  obtain ⟨Cc, hCc⟩ := h3 u cdec Cdec C2 C3 D hD ε₁ hε
  obtain ⟨Cl, hCl0, hCl⟩ := step2 h3 hloc hS hKm hPb hO hC hU u cdec Cdec C2 C3 hε
  have hc := le_max_left Cc 0
  have hc0 := le_max_right Cc 0
  refine ⟨Ca + Cb + max Cc 0 + Cl, fun M βs R lam h => ?_⟩
  set Dt : ContractionData K u cdec Cdec C2 C3 := ⟨M, βs, R, lam, h⟩
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hβ : 1 ≤ βs m := by linarith [h.three_le m hm]
    unfold WeaklyLocal.normD normDOf
    refine iSup₂_le fun j hj => iSup₂_le fun A hA => iSup_le fun e => ?_
    have hj3 := Finset.mem_range.1 hj
    interval_cases j
    · exact (hCa Dt m hm e A hA).trans
        (ofReal_pow_mono hβ (by linarith) (by linarith) le_rfl)
    · exact (hCb Dt m hm e A hA).trans
        (ofReal_pow_mono hβ (by linarith) (by linarith) le_rfl)
    · exact (hCc Dt m hm e A hA).trans
        (ofReal_pow_mono hβ (by linarith) (by linarith) le_rfl)
  · refine (hCl Dt m hm).1.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact Real.rpow_nonneg (by linarith [h.three_le m hm.le]) _

end YMFlow.M2.Proofs.Contraction
