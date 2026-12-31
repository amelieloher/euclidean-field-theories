module

public import YMFlow.M3.Proofs.Annulus.GDot
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.annulus, helper: the ghost placements of `𝒩̇` (B:952-955)

`dot1`, `dot2`: the ghost graphs `∂ℱ^{χ_R}` with `𝒩̇` at the first (second) slot and `∂ℱ^1` with `χ_R𝒩̇` there differ
by `O(R⁻¹)`: their loops are the same up to the weights `χ_R(m_i - m_j)` and `χ_R` at the point of the slot, which
differ by `O(R⁻¹)` and only on the annulus, where the loop is `O(R⁻⁴)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

lemma gLoop_cut1 (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (a d : Dir) (b' b : Bool) (v : Pt ℤ) :
    gLoop X (N₁.cutoff ptSites linkSites ψ) N₂ G a d b' b v =
      fun t => ψ (ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a)) * gLoop X N₁ N₂ G a d b' b v t := by
  funext t
  simp only [gLoop, YMFlow.Lib.Resolvent.cutoff_frame, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ε _ => ?_
  simp only [ptSites, linkSites]
  ring

lemma gLoop_cut2 (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (a d : Dir) (b' b : Bool) (v : Pt ℤ) :
    gLoop X N₁ (N₂.cutoff ptSites linkSites ψ) G a d b' b v =
      fun t => ψ (ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d)) * gLoop X N₁ N₂ G a d b' b v t := by
  funext t
  simp only [gLoop, YMFlow.Lib.Resolvent.cutoff_frame, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ε _ => ?_
  simp only [ptSites, linkSites]
  ring

lemma tT_cmul2 (c : ℝ) (f : ℝ → ℝ) : tT (fun t => c * f t) 2 = c * tT f 2 :=
  YMFlow.Lib.Taylor.taylorCoeff_const_mul c f 2

lemma chiR_lip (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R, 0 < R → ∀ y y' : Dir → ℝ,
    |chiR χ R y - chiR χ R y'| ≤ L * R⁻¹ * ‖y - y'‖ := by
  obtain ⟨K, hK⟩ := (cd_chiR hχ.1 1).lipschitzWith_of_hasCompactSupport (hasCompactSupport_chiR hχ) (by simp)
  refine ⟨K, K.2, fun R hR y y' => ?_⟩
  have e : ∀ w : Dir → ℝ, chiR χ R w = chiR χ 1 (R⁻¹ • w) := fun w => by
    rw [← chiR_smul χ hR.ne' (R⁻¹ • w), smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [e y, e y', ← Real.dist_eq]
  refine (hK.dist_le_mul _ _).trans (le_of_eq ?_)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  ring

lemma chiR_neg (R : ℝ) (y : Dir → ℝ) : chiR χ R (-y) = chiR χ R y := by
  simp only [chiR, YMFlow.Lib.Ward.esq_neg]

/-- **The sum of a loop against the difference of two weights** close to each other. -/
lemma chi_diff_sum (hχ : IsCutoff χ) {Lc : ℝ} (hLc0 : 0 ≤ Lc)
    (hLc : ∀ R, 0 < R → ∀ y y' : Dir → ℝ, |chiR χ R y - chiR χ R y'| ≤ Lc * R⁻¹ * ‖y - y'‖)
    {R : ℝ} (hR : 32 ≤ R) (a d : Dir) {L : Pt ℤ → ℝ} {w : Pt ℤ → Dir → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hw : ∀ v, ‖w v - (midpt ((0 : Pt ℤ), a) - midpt (v, d))‖ ≤ 1)
    (hL : ∀ v, R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) →
      enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 3 * R → |L v| ≤ Cb * (R ^ 4)⁻¹) :
    |∑' v, chiR χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) * L v - ∑' v, chiR χ R (w v) * L v| ≤
      4096 * (Lc * Cb) * R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hwz : ∀ v, enorm4 (w v) ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) + 2 := fun v => by
    have h := YMFlow.Lib.Taylor.enorm4_add_le (midpt ((0 : Pt ℤ), a) - midpt (v, d))
      (w v - (midpt ((0 : Pt ℤ), a) - midpt (v, d)))
    rw [add_sub_cancel] at h
    linarith [Lib.Poly.enorm4_le (w v - (midpt ((0 : Pt ℤ), a) - midpt (v, d))), hw v]
  have hzw : ∀ v, enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ enorm4 (w v) + 2 := fun v => by
    have h := YMFlow.Lib.Taylor.enorm4_add_le (w v) ((midpt ((0 : Pt ℤ), a) - midpt (v, d)) - w v)
    rw [add_sub_cancel] at h
    have : ‖(midpt ((0 : Pt ℤ), a) - midpt (v, d)) - w v‖ ≤ 1 := by rw [norm_sub_rev]; exact hw v
    linarith [Lib.Poly.enorm4_le ((midpt ((0 : Pt ℤ), a) - midpt (v, d)) - w v)]
  have h1 := sum_close (A := fun v => chiR χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) * L v)
    (B := fun v => chiR χ R (w v) * L v) (by positivity : (0 : ℝ) ≤ 3 * R) (by positivity : 0 ≤ Lc * R⁻¹ * (Cb * (R ^ 4)⁻¹)) a d
    (fun v hv => by
      by_contra h
      exact hv (by rw [chiR_out hχ hR0 (by linarith), zero_mul]))
    (fun v hv => by
      by_contra h
      have : 2 * R < enorm4 (w v) := by linarith [hzw v]
      exact hv (by simp only [chiR_out hχ hR0 this, zero_mul]))
    (fun v hv => by
      rw [← sub_mul, abs_mul]
      by_cases h0 : R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
      · refine mul_le_mul ?_ (hL v h0 hv) (abs_nonneg _) (by positivity)
        refine (hLc R hR0 _ _).trans ?_
        rw [norm_sub_rev]
        calc Lc * R⁻¹ * ‖w v - (midpt ((0 : Pt ℤ), a) - midpt (v, d))‖ ≤ Lc * R⁻¹ * 1 := by
              gcongr; exact hw v
          _ = Lc * R⁻¹ := mul_one _
      · rw [chiR_in hχ hR0 (by linarith), chiR_in hχ hR0 (by linarith [hwz v]), sub_self, abs_zero, zero_mul]
        positivity)
  refine h1.trans ?_
  have h8 : (2 * (3 * R) + 1) ^ 4 ≤ (8 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc (2 * (3 * R) + 1) ^ 4 * (Lc * R⁻¹ * (Cb * (R ^ 4)⁻¹)) ≤ (8 * R) ^ 4 * (Lc * R⁻¹ * (Cb * (R ^ 4)⁻¹)) := by
        gcongr
    _ = 4096 * (Lc * Cb) * R⁻¹ := by field_simp; ring

end YMFlow.M3.Proofs.Annulus
