module

public import YMFlow.M2.Proofs.OnEvent.EnergyT
public import YMFlow.M2.Proofs.OnEvent.EvFin
public import YMFlow.M2.Proofs.OnEvent.Asym
public import YMFlow.M2.Proofs.OnEvent.Clauses
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the norm on the event of the derivatives of `H - S` (Step 5, (e.smoothenergy))

* `normPU_of_eLp`: an `L^p` norm on the event by the `L^{p'}` norm, `P(𝒰) ≥ exp(-λ)`;
* `gap_norm`: `normPU (gapQ …)` is smaller than every power of `β_m`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

theorem normPU_of_eLp {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {𝒰 : Set X} {lam : ℝ}
    (hlam : 0 ≤ lam) (h𝒰 : Real.exp (-lam) ≤ (P 𝒰).toReal) {f : X → ℝ} (hf : AEStronglyMeasurable f P) {p p' B : ℝ}
    (hp : 1 ≤ p) (hpp : p ≤ p') (hB : 0 ≤ B) (h : eLpNorm f (ENNReal.ofReal p') P ≤ ENNReal.ofReal B) :
    normPU P 𝒰 p f ≤ ENNReal.ofReal (B * Real.exp lam) := by
  have hp0 : 0 < p := by linarith
  have h1 : ((∫⁻ V in 𝒰, ‖f V‖ₑ ^ p ∂P)) ^ (1 / p) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpp) hf).trans h)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
  have hT : P 𝒰 ≠ ∞ := measure_ne_top _ _
  have h2 : ENNReal.ofReal (Real.exp (-lam)) ≤ P 𝒰 := by
    rw [← ENNReal.ofReal_toReal hT]; exact ENNReal.ofReal_le_ofReal h𝒰
  have h3 : ENNReal.ofReal (Real.exp (-lam)) ≤ P 𝒰 ^ (1 / p) := by
    refine le_trans ?_ (ENNReal.rpow_le_rpow h2 (by positivity : 0 ≤ 1 / p))
    have h4 : ENNReal.ofReal (Real.exp (-lam)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith))
    have h5 := ENNReal.rpow_le_rpow_of_exponent_ge h4 (by rw [div_le_one hp0]; exact hp : 1 / p ≤ 1)
    rwa [ENNReal.rpow_one] at h5
  unfold normPU
  rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_mul hB]
  refine (ENNReal.div_le_div h1 h3).trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg, mul_comm]

/-- `β_m/2 ≤ β_{m+1}` for large `β_m`. -/
theorem beta_half {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1))
    (h : 4 * (kappa N * Real.log K.b) ≤ F.βs m) : F.βs m / 2 ≤ F.βs (m + 1) := by
  have h1 := (neg_abs_le _).trans (le_refl (F.βs (m + 1) - F.βs m + kappa N * Real.log K.b))
  have h2 := F.rough m hm1
  have hk : 0 ≤ kappa N * Real.log K.b := mul_nonneg (by unfold kappa; positivity)
    (Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b)))
  have hε := K.ε_le
  have h3 : ε * kappa N * Real.log K.b ≤ 1 / 4 * (kappa N * Real.log K.b) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hε hk
  linarith

/-- The gain of `H - S` beats the probability of the event. -/
theorem gap_num {D D' : ℝ} (hD : 1 ≤ D) (hD' : D + 2 ≤ D') (M : ℝ) : ∃ l₀ : ℝ, 2 ≤ l₀ ∧ ∀ β β' : ℝ, 3 ≤ β → 3 ≤ β' →
    β / 2 ≤ β' → l₀ ≤ Real.log β →
    Real.exp (-(Real.log β' ^ D')) * Real.exp (Real.log β ^ D) ≤ β ^ (-M) := by
  refine ⟨max 2 ((2 : ℝ) ^ (D + 2) * (1 + |M|)), le_max_left _ _, fun β β' hβ hβ' hh hl => ?_⟩
  have h0 : 0 < β := by linarith
  set l := Real.log β with hldef
  have hl2 : 2 ≤ l := (le_max_left _ _).trans hl
  have hl0 : 0 < l := by linarith
  have h1 : l / 2 ≤ Real.log β' := by
    have h2 := Real.log_le_log (by positivity) hh
    rw [Real.log_div h0.ne' two_ne_zero, ← hldef] at h2
    have := Real.log_two_lt_d9
    linarith
  have h3 : (l / 2) ^ (D + 2) ≤ Real.log β' ^ D' :=
    (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (Lib.Gaussian.one_le_log hβ') hD')
  have hp2 : 0 < (2 : ℝ) ^ (D + 2) := by positivity
  have h4 : l ^ D * (1 + |M|) ≤ (l / 2) ^ (D + 2) := by
    rw [Real.div_rpow hl0.le two_pos.le, le_div_iff₀ hp2, Real.rpow_add hl0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 := (le_max_right _ _).trans hl
    have h6 : l ≤ l ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    linarith
  have h7 : l ≤ l ^ D := by
    conv_lhs => rw [← Real.rpow_one l]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hD
  rw [← Real.exp_add, Real.rpow_def_of_pos h0, Real.exp_le_exp, ← hldef]
  have h8 : l * |M| ≤ l ^ D * |M| := mul_le_mul_of_nonneg_right h7 (abs_nonneg _)
  have h9 : l * -M ≥ -(l * |M|) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_neg (le_abs_self M)) hl0.le
  linarith

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The number of the terms of `gapQ`. -/
def gapN (N : ℕ) : ℝ := ∑ i : Finset.Icc 1 3, (3 ^ i.1 * Fintype.card (LieIdx N) ^ i.1 : ℝ)

/-- **`H - S` on the event.** -/
theorem gap_norm (hSE : SmoothEnergy.CoordStmt K) {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D p : ℝ} (hD6 : 6 ≤ D) (hp : 1 ≤ p) (M : ℝ) :
    ∃ l₀ A : ℝ, 0 ≤ A ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    l₀ ≤ Real.log (F.βs m) → ∀ X : Finset (Link (Torus (F.side (m + 1)))), X.card ≤ 3 →
    AEMeasurable (gapQ F (m + 1) hm1 X) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p (gapQ F (m + 1) hm1 X) ≤ ENNReal.ofReal (A * F.βs m ^ (-M)) := by
  obtain ⟨C, hC⟩ := hSE (max (D + 2) p) (by linarith [le_max_left (D + 2) p])
  obtain ⟨l₀, hl₀, hnum⟩ := gap_num (by linarith : 1 ≤ D) (le_max_left (D + 2) p) M
  refine ⟨max l₀ (4 * (kappa N * Real.log K.b)), gapN N * |C|,
    mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (abs_nonneg _), fun F m hm1 S hl X hX => ?_⟩
  have hprob := YMFlow.Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ3' := YMFlow.Lib.Misc.three_le_beta hm1
  have hlβ : Real.log (F.βs m) ≤ F.βs m := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < F.βs m)]
  have hhalf := beta_half F hm1 (((le_max_right _ _).trans hl).trans hlβ)
  have hb := hnum _ _ hβ3 hβ3' hhalf ((le_max_left _ _).trans hl)
  have hcb := fun i h1 h3 => hC (lieBasis N) F (m + 1) hm1 i h1 (le_trans h3 (by norm_num : 3 ≤ 5))
  have hmeas : ∀ q : (i : Finset.Icc 1 3) × ((Fin i.1 → X) × (Fin i.1 → LieIdx N)), AEStronglyMeasurable (fun U =>
      iteratedFDeriv ℝ q.1.1 (fun A : Field (Torus (F.side (m + 1))) (Lie N) =>
        SmoothEnergy.gap F (m + 1) hm1 (expMul A U)) 0 fun k => atLink (q.2.1 k).1 (lieBasis N (q.2.2 k)))
      (F.law (m + 1) hm1) := fun q =>
    (hcb q.1.1 (Finset.mem_Icc.1 q.1.2).1 (Finset.mem_Icc.1 q.1.2).2 (fun k => (q.2.1 k).1) q.2.2).1
  have hlp : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg (by linarith [Lib.Gaussian.one_le_log hβ3]) _
  have hpos : 0 ≤ F.βs m ^ (-M) := Real.rpow_nonneg (by linarith) _
  have hnorm : ∀ q ∈ (Finset.univ : Finset ((i : Finset.Icc 1 3) × ((Fin i.1 → X) × (Fin i.1 → LieIdx N)))),
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun U =>
      iteratedFDeriv ℝ q.1.1 (fun A : Field (Torus (F.side (m + 1))) (Lie N) =>
        SmoothEnergy.gap F (m + 1) hm1 (expMul A U)) 0 fun k => atLink (q.2.1 k).1 (lieBasis N (q.2.2 k))) ≤
      ENNReal.ofReal (|C| * F.βs m ^ (-M)) := fun q _ => by
    refine (normPU_of_eLp hlp S.prob (hmeas q) hp (le_max_right (D + 2) p)
      (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(Real.log (F.βs (m + 1)) ^ max (D + 2) p))).le) ?_).trans ?_
    · refine (hcb q.1.1 (Finset.mem_Icc.1 q.1.2).1 (Finset.mem_Icc.1 q.1.2).2 (fun k => (q.2.1 k).1) q.2.2).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · exact (Finset.aemeasurable_fun_sum _ fun q _ => (hmeas q).aemeasurable.abs).mono_measure Measure.restrict_le_self
  · obtain ⟨h0, hT⟩ := event_ne_zero S
    have h := normPU_dom S.𝒰_meas h0 hT hp Finset.univ (A := 0) (k := fun _ => 1) (b := fun _ => |C| * F.βs m ^ (-M))
      le_rfl (fun _ _ => zero_le_one) (fun _ _ => mul_nonneg (abs_nonneg _) hpos)
      (fun q _ => (hmeas q).aemeasurable.mono_measure Measure.restrict_le_self) hnorm (Ψ := gapQ F (m + 1) hm1 X)
      fun V _ => by
        unfold gapQ
        simp only [one_mul, zero_add]
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [one_mul, zero_add, Finset.sum_const, nsmul_eq_mul]
    rw [mul_assoc (gapN N)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) hpos)
    rw [Finset.card_univ, Fintype.card_sigma]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) _) (by positivity)

end YMFlow.M2.Proofs.OnEvent
