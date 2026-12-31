module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.Basic

/-!
# l.fixedfield, Step 1: the logarithm of the expansion on the diagonal `σ = s`

If `a(σ,s) = Z₀(σ) + s² Z₂(σ) + O(s³)` uniformly for `σ` small, with `Z₀`, `Z₂` continuous at `0` and
`Z₀(0) > 0`, then for small `s > 0` both `a(s,s)` and `a(0,s)` are positive and
`log a(s,s) - log a(0,s) = log Z₀(s) - log Z₀(0) + o(s²)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

open Filter Topology

/-- `|log(1+x) - x| ≤ 2x²` for `|x| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |-x| < 1 by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, pow_one, zero_add, Nat.cast_zero, div_one, abs_neg, sub_neg_eq_add] at h
  have h1 : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg x]
  calc |Real.log (1 + x) - x| = |-x + Real.log (1 + x)| := by ring_nf
    _ ≤ |x| ^ (1 + 1) / (1 - |x|) := h
    _ ≤ 2 * x ^ 2 := h1

/-- The relative error at one `σ`. -/
theorem log_rel {A Z0 Z2 C s m B : ℝ} (hm : 0 < m) (hZ0 : m / 2 ≤ Z0) (hZ2 : |Z2| ≤ B)
    (hC : 0 ≤ C) (hs : 0 < s) (hs1 : s ≤ 1) (hsm : (B + C) * s ^ 2 ≤ m / 4)
    (hA : |A - Z0 - s ^ 2 * Z2| ≤ C * s ^ 3) :
    0 < A ∧ |(Real.log A - Real.log Z0) - s ^ 2 * (Z2 / Z0)| ≤
      (2 * C / m + 8 * (B + C) ^ 2 / m ^ 2) * s ^ 3 := by
  have hZ0p : 0 < Z0 := by linarith
  set x := (A - Z0) / Z0 with hx
  have hAx : A = Z0 * (1 + x) := by rw [hx]; field_simp; ring
  have hs3 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have hAZ : |A - Z0| ≤ (B + C) * s ^ 2 := by
    have h1 : |s ^ 2 * Z2| ≤ B * s ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg Z2]
    calc |A - Z0| = |(A - Z0 - s ^ 2 * Z2) + s ^ 2 * Z2| := by ring_nf
      _ ≤ C * s ^ 3 + B * s ^ 2 := (abs_add_le _ _).trans (add_le_add hA h1)
      _ ≤ (B + C) * s ^ 2 := by nlinarith
  have hxb : |x| ≤ 2 * (B + C) * s ^ 2 / m := by
    rw [hx, abs_div, abs_of_pos hZ0p, div_le_div_iff₀ hZ0p hm]
    nlinarith [abs_nonneg (A - Z0)]
  have hx12 : |x| ≤ 1 / 2 := by
    refine hxb.trans ?_
    rw [div_le_iff₀ hm]; linarith
  have hApos : 0 < A := by
    rw [hAx]; refine mul_pos hZ0p ?_; linarith [neg_abs_le x]
  refine ⟨hApos, ?_⟩
  have hlog : Real.log A - Real.log Z0 = Real.log (1 + x) := by
    rw [hAx, Real.log_mul hZ0p.ne' (by linarith [neg_abs_le x]), add_sub_cancel_left]
  rw [hlog]
  have hx2 : x - s ^ 2 * (Z2 / Z0) = (A - Z0 - s ^ 2 * Z2) / Z0 := by rw [hx]; field_simp
  have h1 : |x - s ^ 2 * (Z2 / Z0)| ≤ 2 * C / m * s ^ 3 := by
    rw [hx2, abs_div, abs_of_pos hZ0p, div_le_iff₀ hZ0p]
    have : 2 * C / m * s ^ 3 * Z0 ≥ 2 * C / m * s ^ 3 * (m / 2) :=
      mul_le_mul_of_nonneg_left hZ0 (by positivity)
    have h2 : 2 * C / m * s ^ 3 * (m / 2) = C * s ^ 3 := by field_simp
    linarith
  have h2 : |Real.log (1 + x) - x| ≤ 8 * (B + C) ^ 2 / m ^ 2 * s ^ 3 := by
    refine (abs_log_one_add_sub_le hx12).trans ?_
    have hx2' : x ^ 2 ≤ (2 * (B + C) * s ^ 2 / m) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hxb 2
    have h4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    calc 2 * x ^ 2 ≤ 2 * (2 * (B + C) * s ^ 2 / m) ^ 2 := by linarith
      _ = 8 * (B + C) ^ 2 / m ^ 2 * s ^ 4 := by field_simp; ring
      _ ≤ 8 * (B + C) ^ 2 / m ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc |Real.log (1 + x) - s ^ 2 * (Z2 / Z0)| = |(Real.log (1 + x) - x) + (x - s ^ 2 * (Z2 / Z0))| := by
        ring_nf
    _ ≤ 8 * (B + C) ^ 2 / m ^ 2 * s ^ 3 + 2 * C / m * s ^ 3 := (abs_add_le _ _).trans (add_le_add h2 h1)
    _ = _ := by ring

/-- **The logarithm on the diagonal.** -/
theorem log_diag {a : ℝ → ℝ → ℝ} {Z0 Z2 : ℝ → ℝ} {C s₂ σ₁ : ℝ} (hs₂ : 0 < s₂) (hσ₁ : 0 < σ₁)
    (ha : ∀ σ, |σ| ≤ σ₁ → ∀ s, 0 < s → s ≤ s₂ → |a σ s - Z0 σ - s ^ 2 * Z2 σ| ≤ C * s ^ 3)
    (hZ0 : ContinuousAt Z0 0) (hZ2 : ContinuousAt Z2 0) (hpos : 0 < Z0 0) :
    ∃ δ > 0, (∀ s, 0 < s → s < δ → 0 < a s s ∧ 0 < a 0 s) ∧ ∀ η > 0, ∃ δ' > 0, ∀ s, 0 < s → s < δ' →
      |(Real.log (a s s) - Real.log (a 0 s)) - (Real.log (Z0 s) - Real.log (Z0 0))| ≤ η * s ^ 2 := by
  set m := Z0 0
  have hC : 0 ≤ C := by
    have := ha 0 (by simp [hσ₁.le]) s₂ hs₂ le_rfl
    have h3 : 0 < s₂ ^ 3 := by positivity
    by_contra hneg
    have hneg' := not_le.1 hneg
    nlinarith [abs_nonneg (a 0 s₂ - Z0 0 - s₂ ^ 2 * Z2 0)]
  obtain ⟨δ₀, hδ₀, hZ0δ⟩ := Metric.continuousAt_iff.1 hZ0 (m / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hZ2δ⟩ := Metric.continuousAt_iff.1 hZ2 1 one_pos
  set B := |Z2 0| + 1
  have hB : 0 ≤ B := by positivity
  have hZ0b : ∀ σ, |σ| < δ₀ → m / 2 ≤ Z0 σ := fun σ hσ => by
    have := hZ0δ (by rwa [dist_zero_right, Real.norm_eq_abs])
    rw [Real.dist_eq] at this; linarith [abs_lt.1 this]
  have hZ2b : ∀ σ, |σ| < δ₂ → |Z2 σ| ≤ B := fun σ hσ => by
    have := hZ2δ (by rwa [dist_zero_right, Real.norm_eq_abs])
    rw [Real.dist_eq] at this
    calc |Z2 σ| = |(Z2 σ - Z2 0) + Z2 0| := by ring_nf
      _ ≤ |Z2 σ - Z2 0| + |Z2 0| := abs_add_le _ _
      _ ≤ B := by linarith
  -- the smallness of `s`
  set δ := min (min (min δ₀ δ₂) (min σ₁ s₂)) (min 1 (Real.sqrt (m / (4 * (B + C + 1)))))
  have hδ : 0 < δ := by
    refine lt_min (lt_min (lt_min hδ₀ hδ₂) (lt_min hσ₁ hs₂)) (lt_min one_pos (Real.sqrt_pos.2 ?_))
    positivity
  have hsm : ∀ s, 0 < s → s < δ → (B + C) * s ^ 2 ≤ m / 4 := by
    intro s hs hsδ
    have h1 : s < Real.sqrt (m / (4 * (B + C + 1))) :=
      lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s ^ 2 < m / (4 * (B + C + 1)) := by
      have := pow_lt_pow_left₀ h1 hs.le (two_ne_zero)
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith
  have hrel : ∀ σ s, 0 < s → s < δ → |σ| ≤ s → 0 < a σ s ∧
      |(Real.log (a σ s) - Real.log (Z0 σ)) - s ^ 2 * (Z2 σ / Z0 σ)| ≤
        (2 * C / m + 8 * (B + C) ^ 2 / m ^ 2) * s ^ 3 := by
    intro σ s hs hsδ hσs
    have hδs : δ ≤ min δ₀ δ₂ := (min_le_left _ _).trans (min_le_left _ _)
    have hδs' : δ ≤ min σ₁ s₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hs1 : s ≤ 1 := le_trans hsδ.le ((min_le_right _ _).trans (min_le_left _ _))
    have hσ0 : |σ| < δ₀ := by linarith [min_le_left δ₀ δ₂]
    have hσ2 : |σ| < δ₂ := by linarith [min_le_right δ₀ δ₂]
    exact log_rel hpos (hZ0b σ hσ0) (hZ2b σ hσ2) hC hs
      hs1
      (hsm s hs hsδ) (ha σ (by linarith [min_le_left σ₁ s₂]) s hs (by linarith [min_le_right σ₁ s₂]))
  refine ⟨δ, hδ, fun s hs hsδ => ⟨(hrel s s hs hsδ (abs_of_pos hs).le).1,
    (hrel 0 s hs hsδ (by simp [hs.le])).1⟩, fun η hη => ?_⟩
  -- continuity of `Z₂/Z₀` at `0`
  have hq : ContinuousAt (fun σ => Z2 σ / Z0 σ) 0 := hZ2.div hZ0 hpos.ne'
  obtain ⟨δ₃, hδ₃, hqδ⟩ := Metric.continuousAt_iff.1 hq (η / 2) (by positivity)
  set K := 2 * (2 * C / m + 8 * (B + C) ^ 2 / m ^ 2) + 1
  have hK : 0 < K := by positivity
  refine ⟨min (min δ δ₃) (η / (2 * K)), by positivity, fun s hs hsδ' => ?_⟩
  have hsδ : s < δ := lt_of_lt_of_le hsδ' ((min_le_left _ _).trans (min_le_left _ _))
  have hs3 : s < δ₃ := lt_of_lt_of_le hsδ' ((min_le_left _ _).trans (min_le_right _ _))
  have hsK : s < η / (2 * K) := lt_of_lt_of_le hsδ' (min_le_right _ _)
  have e1 := (hrel s s hs hsδ (abs_of_pos hs).le).2
  have e0 := (hrel 0 s hs hsδ (by simp [hs.le])).2
  have eq : |Z2 s / Z0 s - Z2 0 / Z0 0| < η / 2 := by
    have := hqδ (x := s) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs]; exact hs3)
    rwa [Real.dist_eq] at this
  set E := 2 * C / m + 8 * (B + C) ^ 2 / m ^ 2
  have hE : 0 ≤ E := by positivity
  have hid : (Real.log (a s s) - Real.log (a 0 s)) - (Real.log (Z0 s) - Real.log (Z0 0)) =
      ((Real.log (a s s) - Real.log (Z0 s)) - s ^ 2 * (Z2 s / Z0 s)) -
        ((Real.log (a 0 s) - Real.log (Z0 0)) - s ^ 2 * (Z2 0 / Z0 0)) +
        s ^ 2 * (Z2 s / Z0 s - Z2 0 / Z0 0) := by ring
  rw [hid]
  have hsq : |s ^ 2 * (Z2 s / Z0 s - Z2 0 / Z0 0)| ≤ η / 2 * s ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right eq.le (by positivity)
  have hKs : 2 * E * s ^ 3 ≤ η / 2 * s ^ 2 := by
    have h1 : 2 * E * s ≤ η / 2 := by
      have : 2 * E * s ≤ K * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      have h2 : K * s ≤ K * (η / (2 * K)) := mul_le_mul_of_nonneg_left hsK.le hK.le
      have h3 : K * (η / (2 * K)) = η / 2 := by field_simp
      linarith
    nlinarith [pow_pos hs 2]
  calc |((Real.log (a s s) - Real.log (Z0 s)) - s ^ 2 * (Z2 s / Z0 s)) -
        ((Real.log (a 0 s) - Real.log (Z0 0)) - s ^ 2 * (Z2 0 / Z0 0)) +
        s ^ 2 * (Z2 s / Z0 s - Z2 0 / Z0 0)|
      ≤ E * s ^ 3 + E * s ^ 3 + η / 2 * s ^ 2 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e0)) hsq)
    _ ≤ η * s ^ 2 := by linarith

end YMFlow.M2.Proofs.FixedField.S1
