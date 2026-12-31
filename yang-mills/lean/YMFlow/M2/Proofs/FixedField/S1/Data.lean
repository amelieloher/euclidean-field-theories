module

public import YMFlow.M2.Proofs.FixedField.S1.Meas3

/-!
# l.fixedfield, Step 1: the torus data satisfy `ExpData`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology

open YMFlow.Lib.SUChart (coordE)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem abs_filter_sum_le {S : Finset (Fin (q + 1))} {f : Fin (q + 1) → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ k ∈ S, |f k| ≤ b) : |∑ k ∈ S, f k| ≤ (q + 1) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (S.card : ℝ) ≤ q + 1 := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc hb

theorem SigOK.F0_zero (h : SigOK K W Ustar B H δ C r r' cH σ) : F0 K W Ustar B (σ, 0) = 0 := by
  rw [F0]; simp only [Uz_zero K Lc _ (U0_tree h.hT h.vs), sub_self]

theorem SigOK.Wd_zero (h : SigOK K W Ustar B H δ C r r' cH σ) (k : Fin (q + 1)) :
    Wd K W Ustar B k (σ, 0) = 0 := by
  rw [Wd]; simp only [Uz_zero K Lc _ (U0_tree h.hT h.vs), sub_self]

theorem SigOK.F1_zero (h : SigOK K W Ustar B H δ C r r' cH σ) : F1 K W Ustar B H (σ, 0) = 0 := by
  rw [F1]
  simp only [h.Wd_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [← iotaF_free, map_zero, Pi.zero_apply, div_self (H.J_pos 0 (mem_ball_self H.r_pos)).ne',
    Real.log_one]

theorem SigOK.F1_abs (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    |F1 K W Ustar B H (σ, a)| ≤ (q + 1) * (2 * C) + Fintype.card (FreeT K.b (K.fineSide Lc)) * C := by
  rw [F1]
  refine (abs_sub _ _).trans (add_le_add (abs_filter_sum_le (by linarith [h.hR.one_le_C]) fun k _ => h.Wd_abs hrδ2 ha k) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ f ∈ (Finset.univ : Finset (FreeT K.b (K.fineSide Lc))),
      |Real.log (H.J (coordE _ N a f) / H.J 0)| ≤ C := fun f _ =>
    h.hR.logJ _ ((ha f).1.trans (by linarith [h.r_le_δ]))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem SigOK.chi_abs (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) {a : FE K Lc} (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    |chi K W Ustar B s (σ, a)| ≤ (q + 1) * (2 * C) := by
  rw [chi]
  refine abs_filter_sum_le (by linarith [h.hR.one_le_C]) fun k _ => ?_
  rw [abs_mul, abs_of_pos (pow_pos hs _)]
  have h1 : s ^ (2 * (k : ℕ) - 4) ≤ 1 := pow_le_one₀ hs.le hs1
  have h2 := h.Wd_abs hrδ2 ha k
  have h3 := abs_nonneg (Wd K W Ustar B k (σ, a))
  nlinarith [pow_pos hs (2 * (k : ℕ) - 4)]

theorem SigOK.chi_small (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) {a : FE K Lc} (ha : ‖a‖ ≤ r / 2) :
    |chi K W Ustar B s (σ, a)| ≤ (q + 1) * C ^ 2 * ‖a‖ := by
  rw [chi, mul_assoc]
  refine abs_filter_sum_le (by positivity) fun k _ => ?_
  rw [abs_mul, abs_of_pos (pow_pos hs _)]
  have h1 : s ^ (2 * (k : ℕ) - 4) ≤ 1 := pow_le_one₀ hs.le hs1
  have h2 := h.Wd_lip hrδ2 ha k
  have h3 := abs_nonneg (Wd K W Ustar B k (σ, a))
  nlinarith [pow_pos hs (2 * (k : ℕ) - 4)]

theorem exists_sigma0 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hr : 0 < r) (hr' : 0 < r') (hrδ : 3 * C * r ≤ δ) (B : Field (Torus Lc) (Lie N)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, |σ| ≤ σ₀ → SigOK K W Ustar B H δ C r r' cH σ ∧
      F0 K W Ustar B =ᶠ[𝓝 (σ, 0)] G0 K W Ustar B ∧ ContDiffAt ℝ 6 (G0 K W Ustar B) (σ, 0) := by
  obtain ⟨ρ1, hρ1, hE⟩ := ball_of_eventually ((F0_eventuallyEq (B := B) hN hR hT hrδ hr hr').and
    ((contDiffAt_G0 (B := B) hN hR hT hrδ hr').eventually (by simp)))
  have hm : 0 < min r' (2 * δ) := lt_min hr' (by linarith [hR.δ_pos])
  have hB1 : 0 < ‖B‖ + 1 := by positivity
  refine ⟨min ρ1 (min r' (2 * δ) / (‖B‖ + 1)), lt_min hρ1 (div_pos hm hB1), fun σ hσ => ?_⟩
  have hσB : |σ| * ‖B‖ ≤ min r' (2 * δ) := by
    have h1 : |σ| ≤ min r' (2 * δ) / (‖B‖ + 1) := hσ.trans (min_le_right _ _)
    rw [le_div_iff₀ hB1] at h1
    nlinarith [abs_nonneg σ, norm_nonneg B]
  have hp : ‖((σ, 0) : ℝ × FE K Lc)‖ ≤ ρ1 := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le (hσ.trans (min_le_left _ _)) hρ1.le
  exact ⟨⟨hN, hR, hT, hrδ, hr, hσB.trans (min_le_left _ _), hσB.trans (min_le_right _ _)⟩, (hE _ hp).1,
    (hE _ hp).2⟩

/-- **The torus data satisfy `ExpData`.** -/
theorem expData (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ) (B : Field (Torus Lc) (Lie N)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ (∀ σ, |σ| ≤ σ₀ → SigOK K W Ustar B H δ C r r' cH σ) ∧
      ExpData (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) (Rg K Ustar B (3 * r) r) σ₀ (r / 2)
        (min (cH / 2) (cH / (2 * ((Fintype.card (FreeT K.b (K.fineSide Lc)) : ℝ) + 1) * C ^ 2)))
        ((q + 1) * (2 * C) + Fintype.card (FreeT K.b (K.fineSide Lc)) * C + (q + 1) * C ^ 2) := by
  have hC := hR.one_le_C
  have hrδ : 3 * C * r ≤ δ := by
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  obtain ⟨σ₀, hσ₀, hS⟩ := exists_sigma0 hN hR hT hr hr' hrδ B
  have hn : (0 : ℝ) ≤ Fintype.card (FreeT K.b (K.fineSide Lc)) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨σ₀, hσ₀, fun σ hσ => (hS σ hσ).1, ⟨hσ₀, by linarith, lt_min (by linarith) (by positivity),
    by positivity, smooth_F0 hN hR hT hrδ hr hr', smooth_F1 hN hR hT hrδ hr hr',
    fun σ hσ => (hS σ hσ).1.F0_zero, fun σ hσ => (hS σ hσ).1.F1_zero,
    fun σ hσ z => (hS σ hσ).1.tk_one (hS σ hσ).2.1 (hS σ hσ).2.2 z,
    fun σ hσ z => ?_, fun σ hσ a ha => (hS σ hσ).1.ball_sub ha, fun σ hσ a ha => ?_,
    fun σ hσ a ha => ?_, fun σ hσ s hs hs1 a ha => ?_, fun σ hσ s hs hs1 a ha => ?_,
    fun σ hσ s _ _ => (hS σ hσ).1.meas_S s⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      ((hS σ hσ).1.coer0 (hS σ hσ).2.1 (hS σ hσ).2.2 z)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      ((hS σ hσ).1.coer hrδ2 hcH ha)
  · have := (hS σ hσ).1.F1_abs hrδ2 ha; nlinarith
  · have := (hS σ hσ).1.chi_abs hrδ2 hs hs1 ha; nlinarith
  · have := (hS σ hσ).1.chi_small hrδ2 hs hs1 ha
    have h2 : (q + 1) * C ^ 2 * ‖a‖ ≤
        ((q + 1) * (2 * C) + Fintype.card (FreeT K.b (K.fineSide Lc)) * C + (q + 1) * C ^ 2) * ‖a‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith
    linarith

end YMFlow.M2.Proofs.FixedField.S1
