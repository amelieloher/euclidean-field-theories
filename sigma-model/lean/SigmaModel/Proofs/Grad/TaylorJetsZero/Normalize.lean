module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Calculus
public import SigmaModel.Defs.Compact.Tests
import SigmaModel.Proofs.Tools.Jet.Composition

/-!
# Radial normalization with vanishing orders, for `GradTaylorJetsZero`

P2:L3112–3121. If `b - e` vanishes to order one and `|b|² - 1` to order two, then `1 - |b|`
vanishes to order two and `b/|b| - e` to order one.  Also composition of a function of
order zero with a fixed smooth function, and the identity for a mean of unit vectors.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.LiftFlatScore

/-- One composition constant for all functions of order zero with value in a compact set. -/
theorem scaled_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G} {K : Set F} (hK : IsCompact K)
    (hφ : ∀ y ∈ K, ContDiffAt ℝ 3 φ y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {s A : ℝ}
      {f : W → F}, 1 ≤ A → Scaled s 0 A f → f 0 ∈ K →
      Scaled s 0 (C * A ^ 3) (fun t => φ (f t)) := by
  obtain ⟨C, hC, h⟩ := Tools.jetAt_comp_compact.{0} 3 hK hφ
  refine ⟨C, hC, fun {W} _ _ {s A f} hA hf h0 => ?_⟩
  have h' := h (scaled_zero.mp hf) (by simpa using h0)
  rw [max_eq_right hA] at h'
  exact scaled_zero.mpr h'

theorem norm_hat {n : ℕ} {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The squared norm of a mean of unit vectors, expanded about one unit vector. -/
theorem sq_norm_unit_mean {ι : Type*} [Fintype ι] {n : ℕ} (e : Amb n) (he : ‖e‖ = 1)
    (u : ι → Amb n) (hu : ∀ i, ‖u i‖ = 1) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ‖∑ i, w i • u i‖ ^ 2 - 1 =
      -(∑ i, w i * ‖u i - e‖ ^ 2) + ‖∑ i, w i • (u i - e)‖ ^ 2 := by
  have hd : ∑ i, w i • (u i - e) = (∑ i, w i • u i) - e := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  have hi : ∑ i, w i * ‖u i - e‖ ^ 2 = 2 - 2 * inner ℝ (∑ i, w i • u i) e := by
    have h (i : ι) : w i * ‖u i - e‖ ^ 2 = 2 * w i - 2 * (w i * inner ℝ (u i) e) := by
      rw [norm_sub_sq_real, hu i, he]
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, sum_inner,
      real_inner_smul_left, mul_one]
  rw [hd, hi, norm_sub_sq_real, he]
  ring

/-- Normalization of a vector near a unit vector, with the vanishing orders. -/
theorem normalize_scaled (Ca : ℝ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {s A : ℝ} {e b : W → Amb n},
      0 < s → s ≤ 1 → 1 ≤ A → Scaled s 0 A b → Scaled s 1 A (fun t => b t - e t) →
      Scaled s 2 A (fun t => ‖b t‖ ^ 2 - 1) → ‖b 0‖ ^ 2 - 1 ∈ Icc (-(3/4)) Ca →
      Scaled s 2 (c * A ^ 5) (fun t => 1 - ‖b t‖) ∧
      Scaled s 0 (c * A ^ 5) (fun t => hat (b t)) ∧
      Scaled s 1 (c * A ^ 5) (fun t => hat (b t) - e t) := by
  have hpos : ∀ y ∈ Icc (-(3/4) : ℝ) Ca, 0 < 1 + y := fun y hy => by linarith [hy.1]
  have hsq : ∀ y ∈ Icc (-(3/4) : ℝ) Ca, ContDiffAt ℝ 3 (fun r : ℝ => Real.sqrt (1 + r)) y :=
    fun y hy => (contDiffAt_const.add contDiffAt_id).sqrt (hpos y hy).ne'
  have h1 : ∀ y ∈ Icc (-(3/4) : ℝ) Ca,
      ContDiffAt ℝ 3 (fun r : ℝ => -(1 + Real.sqrt (1 + r))⁻¹) y := fun y hy =>
    ((contDiffAt_const.add (hsq y hy)).inv
      (by positivity : (1 : ℝ) + Real.sqrt (1 + y) ≠ 0)).neg
  have h2 : ∀ y ∈ Icc (-(3/4) : ℝ) Ca,
      ContDiffAt ℝ 3 (fun r : ℝ => (Real.sqrt (1 + r))⁻¹) y := fun y hy =>
    (hsq y hy).inv (Real.sqrt_pos.mpr (hpos y hy)).ne'
  have h3 : ∀ y ∈ Icc (-(3/4) : ℝ) Ca,
      ContDiffAt ℝ 3 (fun r : ℝ => -(Real.sqrt (1 + r) * (1 + Real.sqrt (1 + r)))⁻¹) y := by
    intro y hy
    have hs := Real.sqrt_pos.mpr (hpos y hy)
    exact (((hsq y hy).mul (contDiffAt_const.add (hsq y hy))).inv
      (mul_pos hs (by linarith : (0 : ℝ) < 1 + Real.sqrt (1 + y))).ne').neg
  obtain ⟨C1, hC1, c1⟩ := scaled_comp isCompact_Icc h1
  obtain ⟨C2, hC2, c2⟩ := scaled_comp isCompact_Icc h2
  obtain ⟨C3, hC3, c3⟩ := scaled_comp isCompact_Icc h3
  refine ⟨64 * (C1 + C2 + C3) + 1, by linarith, ?_⟩
  intro W _ _ n s A e b hs hs1 hA hb hbe hr h0
  have hr0 := hr.lower (m := 0) (by norm_num) hs hs1
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hsq' (t : W) : Real.sqrt (1 + (‖b t‖ ^ 2 - 1)) = ‖b t‖ := by
    rw [add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  have hpow (k : ℕ) (hk : k ≤ 5) (D : ℝ) (hD : 0 ≤ D) (hDc : D ≤ 64 * (C1 + C2 + C3) + 1) :
      D * A ^ k ≤ (64 * (C1 + C2 + C3) + 1) * A ^ 5 :=
    mul_le_mul hDc (pow_le_pow_right₀ hA hk) (pow_nonneg hA0 _) (hD.trans hDc)
  have p1 := c1 hA hr0 h0
  have p2 := c2 hA hr0 h0
  have p3 := c3 hA hr0 h0
  refine ⟨?_, ?_, ?_⟩
  · have h := hr.mul p1
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · change 1 - ‖b t‖ = (‖b t‖ ^ 2 - 1) * -(1 + Real.sqrt (1 + (‖b t‖ ^ 2 - 1)))⁻¹
      rw [hsq']
      have hne : (1 : ℝ) + ‖b t‖ ≠ 0 := by positivity
      field_simp
      ring
    · calc 8 * A * (C1 * A ^ 3) = (8 * C1) * A ^ 4 := by ring
        _ ≤ _ := hpow 4 (by norm_num) _ (by positivity) (by linarith)
  · have h := p2.smul_fun hb
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · change hat (b t) = (Real.sqrt (1 + (‖b t‖ ^ 2 - 1)))⁻¹ • b t
      rw [hsq', hat]
    · calc 8 * (C2 * A ^ 3) * A = (8 * C2) * A ^ 4 := by ring
        _ ≤ _ := hpow 4 (by norm_num) _ (by positivity) (by linarith)
  · have h := (((hr.mul p3).smul_fun hb).lower (m := 1) (by norm_num) hs hs1).add hbe
    have hne : ∀ᶠ t in 𝓝 0, b t ≠ 0 := by
      refine (hb.smooth hs).continuousAt.eventually_ne fun hz => ?_
      have := h0.1
      rw [hz, norm_zero] at this
      norm_num at this
    refine (h.congr ?_).mono ?_
    · filter_upwards [hne] with t ht
      have hn : ‖b t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
      have hn' : (1 : ℝ) + ‖b t‖ ≠ 0 := by positivity
      have hid : (‖b t‖ ^ 2 - 1) *
          -(Real.sqrt (1 + (‖b t‖ ^ 2 - 1)) * (1 + Real.sqrt (1 + (‖b t‖ ^ 2 - 1))))⁻¹ =
            ‖b t‖⁻¹ - 1 := by
        rw [hsq']
        field_simp
        ring
      rw [hid, hat, sub_smul, one_smul]
      abel
    · have hA5 : A ≤ A ^ 5 := le_self_pow₀ hA (by norm_num)
      calc 8 * (8 * A * (C3 * A ^ 3)) * A + A = (64 * C3) * A ^ 5 + A := by ring
        _ ≤ (64 * C3) * A ^ 5 + 1 * A ^ 5 := by linarith
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA0 _)

/-- The observation energy of a block minus half its squared chord vanishes to order four:
`m` is a mean of unit vectors close to the unit vector `e`. -/
theorem mean_obs (c1 ce : ℝ) (hc1 : 0 ≤ c1) (hce : 0 ≤ ce) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type} [Fintype ι] {n : ℕ}
      {s : ℝ} {e m : W → Amb n} (q : ι → W → Amb n) (w : ι → ℝ),
      0 < s → s ≤ 1 → c1 * s ≤ 1/2 → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ t, m t = ∑ i, w i • q i t) → Scaled s 0 ce e →
      (∀ i, w i ≠ 0 → Scaled s 1 c1 (fun t => q i t - e t)) →
      (∀ᶠ t in 𝓝 0, ∀ i, ‖q i t‖ = 1) → (∀ᶠ t in 𝓝 0, ‖e t‖ = 1) → ‖e 0‖ = 1 →
      Scaled s 4 c (fun t => -(1 - ‖m t‖) ^ 2 / 2 +
        (1 - ‖m t‖) * (1 - inner ℝ (e t) (hat (m t)))) := by
  obtain ⟨c5, hc5, hnorm⟩ := normalize_scaled 2
  have hc50 : 0 ≤ c5 := zero_le_one.trans hc5
  set A : ℝ := c1 + ce + 16 * c1 ^ 2 + 1 with hA
  have hsq : 0 ≤ 16 * c1 ^ 2 := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  set b : ℝ := c5 * A ^ 5 with hb
  have hb0 : 0 ≤ b := mul_nonneg hc50 (pow_nonneg hA0 _)
  refine ⟨1/2 * (8 * b * b) + 8 * b * (1/2 * (8 * b * b)), by positivity, ?_⟩
  intro W _ _ ι _ n s e m q w hs hs1 hsm hw0 hw1 hm E0 hu hunit he1 he0
  have hwsum : ∑ i, ‖w i‖ = 1 := by
    rw [← hw1]
    exact Finset.sum_congr rfl fun i _ => Real.norm_of_nonneg (hw0 i)
  have hterm (i : ι) : Scaled s 1 (‖w i‖ * c1) (fun t => w i • (q i t - e t)) := by
    rcases eq_or_ne (w i) 0 with h | h
    · have h0 := Scaled.const (E := W) hs.le hs1 (0 : Amb n)
      have h1 : Scaled s 1 0 (fun _ : W => (0 : Amb n)) := by
        unfold Scaled
        simp only [smul_zero]
        simpa using JetAt.const 3 (0 : Amb n) (0 : W)
      simpa only [h, zero_smul, norm_zero, zero_mul] using h1
    · exact (hu i h).const_smul (w i)
  have hdec (t : W) : m t - e t = ∑ i, w i • (q i t - e t) := by
    simp only [hm, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  have hn : Scaled s 1 c1 (fun t => m t - e t) := by
    have h := Scaled.sum (s := s) (n := 1) (f := fun i t => w i • (q i t - e t))
      (B := fun i => ‖w i‖ * c1) Finset.univ fun i _ => hterm i
    rw [← Finset.sum_mul, hwsum, one_mul] at h
    exact h.congr (Eventually.of_forall hdec)
  have hbe : Scaled s 1 A (fun t => m t - e t) := hn.mono (by linarith)
  have hb0' : Scaled s 0 A m := by
    have h := (hn.lower (m := 0) (by norm_num) hs hs1).add E0
    exact (h.congr (Eventually.of_forall fun t => (sub_add_cancel _ _).symm)).mono
      (by linarith)
  have hsqterm (i : ι) : Scaled s 2 (‖w i‖ * (8 * c1 ^ 2))
      (fun t => w i • inner ℝ (q i t - e t) (q i t - e t)) := by
    rcases eq_or_ne (w i) 0 with h | h
    · have h1 : Scaled s 2 0 (fun _ : W => (0 : ℝ)) := by
        unfold Scaled
        simp only [smul_zero]
        simpa using JetAt.const 3 (0 : ℝ) (0 : W)
      simpa only [h, zero_smul, norm_zero, zero_mul] using h1
    · exact (((hu i h).inner (hu i h)).mono (le_of_eq (by ring))).const_smul (w i)
  have hr : Scaled s 2 A (fun t => ‖m t‖ ^ 2 - 1) := by
    have h1 := Scaled.sum (s := s) (n := 2)
      (f := fun i t => w i • inner ℝ (q i t - e t) (q i t - e t))
      (B := fun i => ‖w i‖ * (8 * c1 ^ 2)) Finset.univ fun i _ => hsqterm i
    rw [← Finset.sum_mul, hwsum, one_mul] at h1
    have h2 : Scaled s 2 (8 * c1 * c1) (fun t => inner ℝ (m t - e t) (m t - e t)) :=
      hn.inner hn
    have h3 := (h1.const_smul (-1)).add h2
    refine (h3.congr ?_).mono ?_
    · filter_upwards [hunit, he1] with t h1 h2
      have h := sq_norm_unit_mean (e t) h2 (fun i => q i t) h1 w hw1
      rw [hdec, hm, h]
      simp only [real_inner_self_eq_norm_sq, smul_eq_mul, neg_one_mul]
    · rw [norm_neg, norm_one, one_mul, hA]
      linarith
  have hm0 : ‖m 0 - e 0‖ ≤ 1/2 := by
    refine (hn.value hs).trans ?_
    rwa [pow_one]
  have hrange : ‖m 0‖ ^ 2 - 1 ∈ Icc (-(3/4) : ℝ) 2 := by
    have h1 := norm_le_insert' (m 0) (e 0)
    have h2 := norm_le_insert' (e 0) (m 0)
    rw [norm_sub_rev (e 0)] at h2
    have h3 : 1/2 ≤ ‖m 0‖ := by linarith
    have h4 : ‖m 0‖ ≤ 3/2 := by linarith
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h3 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    norm_num at h5 h6
    constructor <;> linarith
  obtain ⟨R, _, T1⟩ := hnorm (e := e) (b := m) hs hs1 hA1 hb0' hbe hr hrange
  rw [← hb] at R T1
  have hθ : Scaled s 2 (1/2 * (8 * b * b)) (fun t => (1/2 : ℝ) •
      inner ℝ (hat (m t) - e t) (hat (m t) - e t)) := by
    have h : Scaled s 2 (8 * b * b) (fun t => inner ℝ (hat (m t) - e t) (hat (m t) - e t)) :=
      T1.inner T1
    refine (h.const_smul (1/2 : ℝ)).mono (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hRR : Scaled s 4 (8 * b * b) (fun t => (1 - ‖m t‖) * (1 - ‖m t‖)) := R.mul R
  have hRθ : Scaled s 4 (8 * b * (1/2 * (8 * b * b))) (fun t => (1 - ‖m t‖) * ((1/2 : ℝ) •
      inner ℝ (hat (m t) - e t) (hat (m t) - e t))) := R.mul hθ
  have hres := (hRR.const_smul (-(1/2) : ℝ)).add hRθ
  have hmne : ∀ᶠ t in 𝓝 0, m t ≠ 0 := by
    refine (hb0'.smooth hs).continuousAt.eventually_ne fun h => ?_
    have := hrange.1
    rw [h, norm_zero] at this
    norm_num at this
  refine (hres.congr ?_).mono (le_of_eq ?_)
  · filter_upwards [he1, hmne] with t h1 h2
    have hθ' : inner ℝ (hat (m t) - e t) (hat (m t) - e t) =
        2 * (1 - inner ℝ (e t) (hat (m t))) := by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_hat h2, h1, real_inner_comm]
      ring
    simp only [smul_eq_mul, hθ']
    ring
  · rw [norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]

end SigmaModel.GradTaylorJetsZero
