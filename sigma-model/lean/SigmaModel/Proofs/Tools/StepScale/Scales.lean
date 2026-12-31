module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.MarkedValue.Scales

/-!
These lemmas choose uniform thresholds for the one-step scale inequalities
at L1306–L1311, L1401–L1405 and L1570–L1596. Use them to absorb polynomial costs,
exponential tails and cutoff scales before quantifying over the step.
For the original specialized estimates see `CentreChords.scale_error`,
`ExpLocalTerms.local_scale` and `MarkedValue.strength_gain`.
-/

public section

namespace SigmaModel.Tools

/-- A polynomial times the chord scale is bounded by the smallness assumption. -/
theorem big_pow_mul_u {X : StepData} {m s : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hm : m + 1 ≤ s) (h : X.IsLarge s K) :
    K * X.big ^ m * X.u ≤ 2 := by
  have hb := h.normal.big
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hpow := pow_le_pow_right₀ hb hm
  calc
    _ ≤ K * X.big ^ m * (2 * (X.eps * X.p)) := by
      exact mul_le_mul_of_nonneg_left h.window.2 (by positivity)
    _ ≤ K * X.big ^ m * (2 * (X.eps * X.big)) := by gcongr
    _ = 2 * (K * X.big ^ (m + 1) * X.eps) := by rw [pow_succ]; ring
    _ ≤ 2 * (K * X.big ^ s * X.eps) := by gcongr
    _ ≤ 2 := by linarith [h.small]

/-- Powers of the window size times the chord and its square become uniformly small. -/
theorem eventually_big_pow (m : ℕ) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ X : StepData, X.IsLarge (m + 1) K →
      C * X.big ^ m * X.u ≤ δ ∧ C * X.big ^ m * X.u ^ 2 ≤ δ * X.u ∧
      C * X.big ^ m * X.u ^ 2 ≤ δ := by
  refine ⟨max 2 (2 * C / δ), by linarith [le_max_left (2 : ℝ) (2 * C / δ)], ?_⟩
  intro K hK X h
  have hK₂ := (le_max_left (2 : ℝ) (2 * C / δ)).trans hK
  have hKpos : 0 < K := by linarith
  have hcoeff := (div_le_iff₀ hδ).mp ((le_max_right (2 : ℝ) (2 * C / δ)).trans hK)
  have hsmall := big_pow_mul_u hKpos.le (le_refl (m + 1)) h
  have hu := h.ratioU.1.le
  have hbase := one_le_pow₀ (n := m) h.normal.big
  have hKu : K * X.u ≤ 2 := by
    calc
      _ ≤ K * X.big ^ m * X.u := by
        have := mul_le_mul_of_nonneg_left hbase hKpos.le
        simpa using mul_le_mul_of_nonneg_right this hu
      _ ≤ 2 := hsmall
  have hu1 : X.u ≤ 1 := by
    nlinarith only [hKu, mul_le_mul_of_nonneg_right hK₂ hu]
  have hbound : C * X.big ^ m * X.u ≤ δ := by
    apply le_of_mul_le_mul_right _ hKpos
    calc
      _ = C * (K * X.big ^ m * X.u) := by ring
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsmall hC
      _ ≤ δ * K := by linarith
  have hsq : C * X.big ^ m * X.u ^ 2 ≤ δ * X.u := by
    convert mul_le_mul_of_nonneg_right hbound hu using 1; ring
  exact ⟨hbound, hsq, hsq.trans (by simpa using mul_le_mul_of_nonneg_left hu1 hδ.le)⟩

/-- The strength and the squared cutoff scale are comparable with the squared threshold. -/
theorem strength_window_sq {X : StepData} {s : ℕ} {K : ℝ} (h : X.IsLarge s K) :
    X.p ^ 2 / 4 ≤ X.b * X.u ^ 2 ∧ X.b * X.u ^ 2 ≤ 4 * X.p ^ 2 := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have he : X.b * X.eps ^ 2 = 1 := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  have hs := pow_le_pow_left₀ h.ratioU.1.le h.window.2 2
  have hupper := mul_le_mul_of_nonneg_left hs hb.le
  rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hupper
  have hEq : X.b * (4 * (X.eps ^ 2 * X.p ^ 2)) = 4 * X.p ^ 2 := by
    calc
      _ = 4 * (X.b * X.eps ^ 2) * X.p ^ 2 := by ring
      _ = _ := by rw [he]; ring
  rw [hEq] at hupper
  exact ⟨by linarith [MarkedValue.strength_gain h], hupper⟩

/-- A tail controlled by the large-step envelope is small even relative to the squared chord. -/
theorem tail_le_u_sq {X : StepData} {m s : ℕ} {C K t : ℝ}
    (h : X.IsLarge s K) (hm : m ≤ s) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hCK : 4 * C ≤ K) (ht : 0 ≤ t)
    (htail : K * X.big ^ s * X.b ^ s * t ≤ 1) :
    C * X.big ^ m * t ≤ X.u ^ 2 := by
  have hb := h.normal.strength
  have hbig := h.normal.big
  have hK : 0 ≤ K := by linarith
  have hbp : X.b ≤ X.b ^ s := by
    simpa using pow_le_pow_right₀ hb hs
  have hpow := pow_le_pow_right₀ hbig hm
  have hprod : 4 * C * X.big ^ m * X.b * t ≤ 1 := calc
    _ ≤ K * X.big ^ s * X.b ^ s * t := by gcongr
    _ ≤ 1 := htail
  have hp : 1 ≤ X.p ^ 2 := one_le_pow₀ h.one_le_p
  have hgain := (strength_window_sq h).1
  apply le_of_mul_le_mul_right _ (show 0 < 4 * X.b by linarith)
  calc
    _ = 4 * C * X.big ^ m * X.b * t := by ring
    _ ≤ 1 := hprod
    _ ≤ X.u ^ 2 * (4 * X.b) := by nlinarith only [hp, hgain]

/-- A fixed exponential rate absorbs polynomial losses, even relative to the squared chord. -/
theorem eventually_exp_small (m : ℕ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ X : StepData, X.IsLarge (m + 1) K →
      C * X.big ^ m * Real.exp (-c * X.M) ≤ X.u ^ 2 ∧
      C * X.big ^ m * Real.exp (-c * X.M) ≤ X.u := by
  refine ⟨max 2 (max (4 * C) c⁻¹), by
    linarith [le_max_left (2 : ℝ) (max (4 * C) c⁻¹)], ?_⟩
  intro K hK X h
  have hK₂ := (le_max_left (2 : ℝ) (max (4 * C) c⁻¹)).trans hK
  have hKpos : 0 < K := by linarith
  have hCK := (le_max_left (4 * C) c⁻¹).trans ((le_max_right _ _).trans hK)
  have hrate : K⁻¹ ≤ c := by
    have hinv := (le_max_right (4 * C) c⁻¹).trans ((le_max_right _ _).trans hK)
    exact (inv_le_comm₀ hKpos hc).2 hinv
  have he : Real.exp (-c * X.M) ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) X.M)]
  have hs := tail_le_u_sq h (by omega : m ≤ m + 1) (by omega : 1 ≤ m + 1)
    hC hCK (Real.exp_nonneg _) h.tail
  have hsq : C * X.big ^ m * Real.exp (-c * X.M) ≤ X.u ^ 2 :=
    (mul_le_mul_of_nonneg_left he (by have := h.normal.big; positivity)).trans hs
  have hKu : K * X.u ≤ 2 := by
    simpa using big_pow_mul_u hKpos.le (by omega : 0 + 1 ≤ m + 1) h
  have hu := h.ratioU.1.le
  have hu1 : X.u ≤ 1 := by
    nlinarith only [hKu, mul_le_mul_of_nonneg_right hK₂ hu]
  exact ⟨hsq, hsq.trans (by simpa [pow_two] using mul_le_mul_of_nonneg_right hu1 hu)⟩

/-- The cutoff windows are small, the range is large, and the mask fits in the range. -/
theorem eventually_cutoff_small (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ X : StepData, X.IsLarge (m + 1) K →
      20 * C ≤ X.M ∧ X.u' ≤ 1 ∧ C * (X.M : ℝ) ^ m ≤ X.p ∧
      C * Real.log (2 / X.u) ≤ X.M ∧ C * Real.log (2 / X.u') ≤ X.M := by
  refine ⟨max 4 (20 * C), by linarith [le_max_left (4 : ℝ) (20 * C)], ?_⟩
  intro K hK X h
  have hK₄ := (le_max_left (4 : ℝ) (20 * C)).trans hK
  have hKC := (le_max_right (4 : ℝ) (20 * C)).trans hK
  have hCK : C ≤ K := by linarith
  have hKu : K * X.u ≤ 2 := by
    simpa using big_pow_mul_u (by linarith : 0 ≤ K) (by omega : 0 + 1 ≤ m + 1) h
  have hu := h.ratioU.1
  have hu' := hu.trans_le h.ratioU.2.1
  have hu1 : X.u ≤ 1 / 2 := by
    nlinarith only [hKu, mul_le_mul_of_nonneg_right hK₄ hu.le]
  have hM : (1 : ℝ) ≤ X.M := by linarith [h.range.1]
  have hcost : C * (X.M : ℝ) ^ m ≤ X.p := by
    refine le_trans ?_ h.cost
    exact mul_le_mul hCK (pow_le_pow_right₀ hM (by omega))
      (by positivity) (by linarith)
  have hlog : 0 ≤ Real.log (2 / X.u) :=
    Real.log_nonneg ((le_div_iff₀ hu).mpr (by linarith))
  have hmask := (mul_le_mul_of_nonneg_right hCK hlog).trans h.mask
  have hlog' : Real.log (2 / X.u') ≤ Real.log (2 / X.u) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hu h.ratioU.2.1)
  exact ⟨hKC.trans h.range.1, by linarith [h.ratioU.2.2], hcost, hmask,
    (mul_le_mul_of_nonneg_left hlog' hC).trans hmask⟩

/-- The combined polynomial and exponential comparison error is arbitrarily small relative to u. -/
theorem eventually_scale_error (m : ℕ) (C c δ : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ X : StepData, X.IsLarge (m + 1) K →
      C * X.big ^ m * (X.u ^ 2 + Real.exp (-c * X.M)) ≤ δ * X.u := by
  obtain ⟨K₁, hK₁, h₁⟩ := eventually_big_pow m C (δ / 2) hC (by positivity)
  obtain ⟨K₂, hK₂, h₂⟩ := eventually_exp_small m (2 * C / δ) c (by positivity) hc
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro K hK X h
  have hp := (h₁ K ((le_max_left _ _).trans hK) X h).2.1
  have he := (h₂ K ((le_max_right _ _).trans hK) X h).2
  have he' : C * X.big ^ m * Real.exp (-c * X.M) ≤ δ / 2 * X.u := by
    calc
      _ = δ / 2 * (2 * C / δ * X.big ^ m * Real.exp (-c * X.M)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  rw [mul_add]
  linarith only [hp, he']

/-- Large-step hypotheses can be weakened in both exponent and threshold. -/
theorem isLarge_mono {X : StepData} {s m : ℕ} {K J : ℝ}
    (h : X.IsLarge s K) (hm : m ≤ s) (hJ : 1 ≤ J) (hJK : J ≤ K) :
    X.IsLarge m J := by
  have hK : 1 ≤ K := hJ.trans hJK
  have hM : (1 : ℝ) ≤ X.M := hK.trans h.range.1
  have hbig := h.normal.big
  have hb := h.normal.strength
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp := pow_le_pow_right₀ hbig hm
  have hbpow := pow_le_pow_right₀ hb hm
  have hMpow := pow_le_pow_right₀ hM hm
  have hrate (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t / J) ≤ Real.exp (-t / K) := by
    apply Real.exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht (by linarith) hJK
  have hfactor : J * X.big ^ m * X.b ^ m ≤ K * X.big ^ s * X.b ^ s := by
    gcongr
  refine ⟨h.normal, h.one_le_p, ⟨hJK.trans h.range.1, hJK.trans h.range.2⟩,
    h.ratioM, h.ratioU, h.window, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by gcongr) h.small
  · exact le_trans (by gcongr) h.cost
  · rcases le_or_gt 0 (Real.log (2 / X.u)) with hlog | hlog
    · exact (mul_le_mul_of_nonneg_right hJK hlog).trans h.mask
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ J) hlog.le).trans
        (Nat.cast_nonneg _)
  · exact (mul_le_mul hfactor (hrate _ (Nat.cast_nonneg _))
      (Real.exp_nonneg _) (by positivity)).trans h.tail
  · exact (mul_le_mul hfactor (hrate _ (sq_nonneg X.p))
      (Real.exp_nonneg _) (by positivity)).trans h.gauss
  · exact (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)).trans h.weight

end SigmaModel.Tools
