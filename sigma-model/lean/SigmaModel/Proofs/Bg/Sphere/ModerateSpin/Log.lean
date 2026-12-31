module

public import SigmaModel.Proofs.Bg.Sphere.ModerateSpin.Ratio

/-!
# ModerateLog

Relative bounds for the selector mixture at L2743 and L2754–L2758.
The derivative of the logarithm is the quotient of the derivative by the
positive function. A polynomial bound on the reciprocal also controls the
value of the logarithm.
-/

public section

namespace SigmaModel.Bg

namespace ModerateSpinProof

variable {T O : Type*} {V : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  {b : T → ℝ} {U : ∀ t, Set (V t)} {F : O → ∀ t, V t → ℝ}

private theorem moderateLogDerivative (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → 0 < F o t v)
    (hs : ∀ o t, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (F o t) (U t))
    (hF : ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (F o t) (U t) v‖ ≤ C * b t ^ e * F o t v) :
    ModerateAmbient b U (fun o t v => fderiv ℝ (fun y => Real.log (F o t y)) v) := by
  have hDf o t : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fderiv ℝ (F o t)) (U t) := (hs o t).fderiv_of_isOpen (hU t) (by simp)
  have hDb r : ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (fderiv ℝ (F o t)) (U t) v‖ ≤ C * b t ^ e * F o t v := by
    obtain ⟨e, he⟩ := hF (r + 1)
    refine ⟨e, fun o => ?_⟩
    obtain ⟨C, hC, h⟩ := he o
    refine ⟨C, hC, fun t v hv => ?_⟩
    rw [iteratedFDerivWithin_congr (fun y hy => (fderivWithin_of_isOpen (hU t) hy).symm) hv,
      norm_iteratedFDerivWithin_fderivWithin (hU t).uniqueDiffOn hv]
    exact h t v hv
  have hQ := moderatePositiveQuotient hb hU hp hs hDf hF hDb
  have heq o t : Set.EqOn (fun v => fderiv ℝ (fun y => Real.log (F o t y)) v)
      (fun v => (F o t v)⁻¹ • fderiv ℝ (F o t) v) (U t) := by
    intro v hv
    have hd := ((hs o t).differentiableOn (by simp) v hv).differentiableAt
      ((hU t).mem_nhds hv)
    exact (hd.hasFDerivAt.log (hp o t v hv).ne').fderiv
  refine ⟨fun o t => (hQ.1 o t).congr (heq o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := hQ.2 r
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  exact ⟨C, hC, fun t v hv => by
    rw [iteratedFDerivWithin_congr (heq o t) hv]
    exact h t v hv⟩

private theorem absLogLe {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    linarith
  · linarith [Real.log_le_sub_one_of_pos hx, inv_pos.mpr hx]

private theorem moderateLogOfInverseBound (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → 0 < F o t v) (k : ℕ)
    (hF : ModerateAmbient b U F)
    (hi : ∀ o, ∃ C : ℝ, ∀ t, ∀ v ∈ U t, (F o t v)⁻¹ ≤ C * b t ^ k) :
    ModerateAmbient b U (fun o t v => Real.log (F o t v)) := by
  apply (ModerateDerivative.proof b U hb hU (fun o t v => Real.log (F o t v))).mpr
  refine ⟨fun o t => ((hF.1 o t).log (fun v hv => (hp o t v hv).ne')).differentiableOn
    (by simp), ?_, ?_⟩
  · obtain ⟨e, he⟩ := hF.2 0
    refine ⟨max e k, fun o => ?_⟩
    obtain ⟨C, hC, h⟩ := he o
    obtain ⟨A, hA⟩ := hi o
    let B := max 1 A
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨C + B, add_pos hC hB, fun t v hv => ?_⟩
    have hb₀ := zero_le_one.trans (hb t)
    have hf : F o t v ≤ C * b t ^ e := by
      simpa [Real.norm_of_nonneg (hp o t v hv).le] using h t v hv
    rw [Real.norm_eq_abs, add_mul]
    exact (absLogLe (hp o t v hv)).trans (add_le_add
      (hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hb t) (le_max_left _ _)) hC.le))
      ((hA t v hv).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ (hb t) (le_max_right _ _)) (pow_nonneg hb₀ _) hB.le)))
  · refine moderateLogDerivative hb hU hp hF.1 fun r => ?_
    obtain ⟨e, he⟩ := hF.2 r
    refine ⟨e + k, fun o => ?_⟩
    obtain ⟨C, hC, h⟩ := he o
    obtain ⟨A, hA⟩ := hi o
    let B := max 1 A
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨C * B, mul_pos hC hB, fun t v hv => ?_⟩
    have hb₀ := zero_le_one.trans (hb t)
    have hpos := hp o t v hv
    have hscaled : 1 ≤ (B * b t ^ k) * F o t v := by
      have hinv := (hA t v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 A) (pow_nonneg hb₀ k))
      simpa [hpos.ne'] using mul_le_mul_of_nonneg_right hinv hpos.le
    calc
      _ ≤ C * b t ^ e := h t v hv
      _ ≤ C * b t ^ e * ((B * b t ^ k) * F o t v) :=
        le_mul_of_one_le_right (mul_nonneg hC.le (pow_nonneg hb₀ _)) hscaled
      _ = _ := by rw [pow_add]; ring

end ModerateSpinProof

open ModerateSpinProof in
theorem ModerateLog.proof : ModerateLog.Stmt := by
  intro T O V _ _ b U hb hU F hp hs
  exact ⟨moderateLogDerivative hb hU hp hs, fun k => moderateLogOfInverseBound hb hU hp k⟩

end SigmaModel.Bg
