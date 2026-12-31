module

public import YMFlow.Lib.Gaussian.PJ2
public import YMFlow.M2.Proofs.OnEvent.Final

/-!
# OnEvent: the block average near the centre of the event, and the statement (09:311-343)

* `AsQ`: where the cut-off function does not vanish, `(gQ)_e = Q_e(exp(sA))` almost surely, at two links whose
  neighbourhoods lie in the cube (the M1 lemma of p.hessian, 09:336);
* `qnear_of`: hence the same for the law `P̃_V` at the links within `(log β_m)^4` of the centre;
* `stmt_of`: l.onevent from this fact and the statements which it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-- `(gQ)_e = Q_e(exp(sA))` almost surely where `χ ≠ 0`, for the product measure. -/
def AsQ (K : Construction N ε) : Prop :=
  ∀ {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D),
    LogRadius N c₁ → CutoffSpec χ₀ → 0 < Real.log (F.βs m) → 0 < S.s →
    2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹ →
    4 * (S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7))) ≤ K.δ₀ →
    ∀ (V : Field (Torus (F.side (m + 1))) (SU N)) (es : Fin 2 → Link (Torus (F.side (m + 1)))) {Z : ℕ},
    (∀ i, pdist (es i).1 S.o ≤ Z) → Z + K.R₀ + 1 ≤ S.RY → Continuous χ₀ →
    ∀ᵐ p ∂((haarField (N := N) (F.side m)).prod (omegaLaw (F.side (m + 1)))), S.chi p.1 V ≠ 0 → ∀ i,
      gaugeAct (S.g V) (K.Q (F.side_succ hm1) p.1 p.2) (es i) = F.Qf m hm1 (expField (S.s • S.Afld p.1 V)) (es i)

theorem qnear_of {K : Construction N ε} (h : AsQ K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀)
    {D : ℝ} (hD6 : 6 ≤ D) : QNear K c₁ χ₀ D := by
  obtain ⟨C, hC1, hC⟩ := radS_pow_le (D := D) (by linarith) 1 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₀, hC3, hth⟩ := thresholds (κ := C) (t := min 1 (K.δ₀ / 4)) (by linarith)
    (lt_min one_pos (by linarith [K.δ₀_pos]))
  refine ⟨max C₀ (Real.exp (K.R₀ + 4)), fun F m hm1 S hβ V _ f _ hf => ?_⟩
  have hβ0 := (le_max_left _ _).trans hβ
  have hβp : 0 < F.βs m := by linarith
  obtain ⟨hl1, hth⟩ := hth _ hβ0
  have hlR : (K.R₀ : ℝ) + 4 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβp).2 ((le_max_right _ _).trans hβ)
  have hs := YMFlow.Lib.Graphs.s_pos S
  have hsr : S.s * (2 * Real.log (F.βs m) ^ (2 * D + 7)) < min 1 (K.δ₀ / 4) := by
    have h1 := hC _ (hC3.trans hβ0)
    rw [pow_one, radS] at h1
    refine lt_of_le_of_lt ?_ (hth (-(1 / 4)) le_rfl)
    calc _ ≤ S.s * (C * F.βs m ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = C * (F.βs m ^ (-(1 / 2 : ℝ)) * F.βs m ^ (1 / 4 : ℝ)) := by
        rw [show S.s = F.βs m ^ (-(1 / 2 : ℝ)) from rfl]; ring
      _ = _ := by rw [← Real.rpow_add hβp]; norm_num
  have hZ : ∀ _ : Fin 2, pdist f.1 S.o ≤ ⌊Real.log (F.βs m) ^ 4⌋₊ := fun _ => Nat.le_floor hf
  have hR : ⌊Real.log (F.βs m) ^ 4⌋₊ + K.R₀ + 1 ≤ S.RY := by
    have h1 : (⌊Real.log (F.βs m) ^ 4⌋₊ : ℝ) ≤ Real.log (F.βs m) ^ 4 := Nat.floor_le (by positivity)
    have h2 : Real.log (F.βs m) ^ (6 : ℕ) ≤ 2 * (S.RY : ℝ) + 1 := S.RY_lo
    set x := Real.log (F.βs m)
    have hx : 4 ≤ x := by linarith [(Nat.cast_nonneg (α := ℝ) K.R₀)]
    have h3 : 16 * x ^ 4 ≤ x ^ 6 := by
      have : 16 ≤ x ^ 2 := by nlinarith
      calc 16 * x ^ 4 ≤ x ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have h4 : x ≤ x ^ 4 := le_self_pow₀ hl1 (by norm_num)
    have h5 : ((⌊x ^ 4⌋₊ + K.R₀ + 1 : ℕ) : ℝ) ≤ S.RY := by push_cast; linarith
    exact_mod_cast h5
  have hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hs, ← one_div, lt_div_iff₀ (by positivity)]
    exact hsr.trans_le (min_le_left _ _)
  have h1 := h S hc₁ hχ (by linarith) hs hbig (by linarith [hsr.trans_le (min_le_right _ _)]) V (fun _ => f) hZ hR
    hχ.1.continuous
  refine Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le ?_) _
  filter_upwards [h1] with p hp h0 using hp h0 0

/-- **l.onevent**, from the fact `AsQ` and the statements which it uses. -/
theorem stmt_of {K : Construction N ε} (hQ : AsQ K) (hPoly : Polynomials.Stmt N ε K) (hGT : GraphsTorus.Stmt N ε K)
    (hR : Remainder.Stmt N ε K) (hO : Omission.Stmt N ε K) (hV : Vertices.Stmt N ε K) (hHG : HeatGauss.Stmt N ε K)
    (hGB : GraphsBound.Stmt N ε K) (hGA : GaussAverage.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hSE : SmoothEnergy.Stmt N ε K) (hCL : CondLaw.Stmt N ε K) : OnEvent.Stmt N ε K := by
  intro c Cj q u CW CR H n c₁ hc₁ χ₀ hχ D hD6 p hp ε₁ hε₁
  by_cases hc : 0 < c
  swap
  · exact ⟨0, 0, fun W _ F m hm1 => absurd (W F m hm1.prev 0).c_pos hc⟩
  by_cases hu : 1 / 2 ≤ u
  swap
  · exact ⟨0, 0, fun W hW => absurd hW.1 hu⟩
  obtain ⟨C₀, C, hmain⟩ := psi_norm hPoly hGT hR hO.2.2 hV.2.2.2.1 hHG.1 hGB.2 hGA.2.2 hFl hSE hCL Cj q CW CR hc hu H n
    hc₁ hχ hD6 hp hε₁ (qnear_of hQ hc₁ hχ hD6)
  refine ⟨C₀, C, fun W hW F m hm1 S hβ Ω₀ _ P Z hZ o ho j hj es hes => ?_⟩
  have hj3 := mem_range.1 hj
  have hP := YMFlow.Lib.Gaussian.isProb_of_field hZ
  have hl : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev])
  have hB := fun V => cubeLift_le o S.RY (Real.rpow_nonneg hl D) (YMFlow.Lib.Graphs.norm_Bfld_le S V)
  have hdom := fun V Xs => psi_dom hR hGB.2 hGA.2.2 H hc n (D := D) (by linarith) hW F m hm1 P Z hZ (hB V)
    (cubeLift_finite o S.RY (S.Bfld V)) hj3 es Xs
  refine ⟨fun V _ => ⟨sbar_smooth hR F hm1 _, fun i ω => rem_smooth hR F hm1.prev _ _ i, fun Xs => hdom V Xs⟩,
    fun as => ⟨Measurable.aemeasurable ?_, hmain W hW F m hm1 S hβ Ω₀ P Z hZ o ho j hj3 es
      (fun i => mem_cubeL.2 ⟨(hes i).1, (hes i).2.1⟩) (fun i => (hes i).2.2) as⟩⟩
  refine psi_meas hR F hm1 _ H n hZ.1 (b := fun V => cubeLift o S.RY (S.Bfld V)) (measurable_pi_lambda _ fun e => ?_)
    (fun V => cubeLift_finite o S.RY (S.Bfld V)) hj3 es _ fun V => (hdom V _).1.2.2.2.2.2.2
  have hBm := (measurable_pi_iff.1 (YMFlow.Lib.Misc.measurable_Bfld hc₁ S)) (projLink (F.side (m + 1)) e)
  by_cases he : InCube o S.RY e.1 ∧ InCube o S.RY e.tgt
  · simpa only [cubeLift, if_pos he] using hBm
  · simpa only [cubeLift, if_neg he] using measurable_const

end YMFlow.M2.Proofs.OnEvent
