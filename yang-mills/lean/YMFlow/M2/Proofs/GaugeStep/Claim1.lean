module

public import YMFlow.M2.Proofs.GaugeStep.Claim2
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc13

/-!
# Step 3 of l.gauge: the first claim for bounded fields

For a bounded field `A` and a bounded `φ` (both by `Λ`), with `t|A| < c₁/3`, the identity `term_id1`
summed over the terms (`sum_id1`) gives, with `V_f = t⁻¹DF(0,tA_f,0)[(tφ(f.1), 0, tφ(f.tgt))]`,
`D³𝓡(A)[X at e, Y, V] = -(four terms with a factor t)`; `V - ∇φ` is of size `t`. `claim1_core` bounds
`Σ_p D³𝓡(A)(e,p₁,p₂)[X, Y_{p₁}, (∇φ)_{p₂}]` by `t` times the row norms of `D³𝓡(A), D²𝓡(A), D𝓡(A)`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-- The field `V`. -/
@[expose] def Vf (t : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) :=
  fun f => K1 t 0 A φ f (wv t φ f)

/-- The field `DV[Y]`. -/
@[expose] def Wf (t : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (Y : Field ℤ (Lie N)) :
    Field ℤ (Lie N) :=
  fun f => K2 t 0 A φ f (wv t φ f) (mid t (Y f))

theorem coef3_slot2 {d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (hd : IsCml d) (es : Fin 3 → Link ℤ)
    (a b c c' : Lie N) : d es ![a, b, c] = d es ![a, b, c'] - d es ![a, b, c' - c] := by
  have h := coef3_sub hd es a b c' a b (c' - c)
  obtain ⟨M, hM⟩ := hd es
  have h0 : d es ![a - a, b, c'] = 0 := by
    rw [hM, sub_self]; exact M.map_coord_zero (0 : Fin 3) rfl
  have h1 : d es ![a, b - b, c'] = 0 := by
    rw [hM, sub_self]; exact M.map_coord_zero (1 : Fin 3) rfl
  rw [h0, h1, sub_sub_cancel] at h
  linarith

theorem norm_zs0_le {t : ℝ} (ht : 0 ≤ t) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    ‖zs t 0 A φ f‖ ≤ t * ‖A f‖ := by
  simp only [zs, zero_mul, zero_smul, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg ht]
  have : 0 ≤ t * ‖A f‖ := by positivity
  simp [this]

section Sizes

variable {c₁ M t Λ : ℝ} {A : Field ℤ (Lie N)} {φ : Pt ℤ → Lie N}
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (ht : 0 < t) (hz : ∀ f, ‖zs t 0 A φ f‖ ≤ c₁ / 6) (hφ : ∀ y, ‖φ y‖ ≤ Λ)
include hM ht hz hφ

omit hM hz in
theorem norm_wv (f : Link ℤ) : ‖wv t φ f‖ ≤ t * Λ := norm_wv_le ht.le φ f (hφ _) (hφ _)

theorem Vf_le (f : Link ℤ) : ‖Vf t A φ f‖ ≤ M * Λ := by
  refine (norm_K1_le hM ht hz f _).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  calc t⁻¹ * (M * ‖wv t φ f‖) ≤ t⁻¹ * (M * (t * Λ)) := by gcongr; exact norm_wv ht hφ f
    _ = M * Λ := by field_simp

theorem Vf_sub_le (h : SUF N c₁) (hAΛ : ∀ f, ‖A f‖ ≤ Λ) (f : Link ℤ) :
    ‖Vf t A φ f - grad φ f‖ ≤ t * M * Λ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  have hg : grad φ f = t⁻¹ • fderiv ℝ lnk 0 (wv t φ f) := by
    rw [fderiv_lnk_zero h]
    simp only [wv, grad, add_zero, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    abel
  have hV : Vf t A φ f = t⁻¹ • fderiv ℝ lnk (zs t 0 A φ f) (wv t φ f) := by
    rw [Vf, K1, ← fderiv_eq_iter1]
  rw [hV, hg, ← smul_sub, ← sub_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have h1 := fderiv_lnk_sub_le h hM (hz f)
  have h2 := norm_zs0_le ht.le A φ f
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφ f.1)
  calc t⁻¹ * ‖((fderiv ℝ lnk (zs t 0 A φ f) - fderiv ℝ lnk 0 : E3 N →L[ℝ] Lie N)) (wv t φ f)‖
      ≤ t⁻¹ * (‖fderiv ℝ lnk (zs t 0 A φ f) - fderiv ℝ lnk 0‖ * ‖wv t φ f‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ t⁻¹ * ((M * (t * Λ)) * (t * Λ)) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr; exact hAΛ f)) hM0)
        · exact norm_wv ht hφ f
    _ = t * M * Λ ^ 2 := by field_simp

theorem Wf_le (Y : Field ℤ (Lie N)) (f : Link ℤ) : ‖Wf t A φ Y f‖ ≤ t * M * Λ * ‖Y f‖ := by
  refine (norm_K2_le hM ht hz f _ _).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  rw [norm_mid ht.le]
  calc t⁻¹ * (M * (‖wv t φ f‖ * (t * ‖Y f‖))) ≤ t⁻¹ * (M * ((t * Λ) * (t * ‖Y f‖))) := by
        gcongr; exact norm_wv ht hφ f
    _ = t * M * Λ * ‖Y f‖ := by field_simp

theorem X2_le (X : Lie N) (f : Link ℤ) : ‖K2 t 0 A φ f (wv t φ f) (mid t X)‖ ≤ t * M * Λ * ‖X‖ := by
  refine (norm_K2_le hM ht hz f _ _).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  rw [norm_mid ht.le]
  calc t⁻¹ * (M * (‖wv t φ f‖ * (t * ‖X‖))) ≤ t⁻¹ * (M * ((t * Λ) * (t * ‖X‖))) := by
        gcongr; exact norm_wv ht hφ f
    _ = t * M * Λ * ‖X‖ := by field_simp

omit hφ in
theorem X4_le (X Y : Lie N) (f : Link ℤ) :
    ‖K2 t 0 A φ f (mid t X) (mid t Y)‖ ≤ t * M * (‖X‖ * ‖Y‖) := by
  refine (norm_K2_le hM ht hz f _ _).trans (le_of_eq ?_)
  rw [norm_mid ht.le, norm_mid ht.le]
  field_simp

theorem X5_le (X Y : Lie N) (f : Link ℤ) :
    ‖K3 t 0 A φ f (wv t φ f) (mid t X) (mid t Y)‖ ≤ t ^ 2 * M * Λ * (‖X‖ * ‖Y‖) := by
  refine (norm_K3_le hM ht hz f _ _ _).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  rw [norm_mid ht.le, norm_mid ht.le]
  calc t⁻¹ * (M * (‖wv t φ f‖ * (t * ‖X‖) * (t * ‖Y‖)))
      ≤ t⁻¹ * (M * ((t * Λ) * (t * ‖X‖) * (t * ‖Y‖))) := by
        gcongr; exact norm_wv ht hφ f
    _ = t ^ 2 * M * Λ * (‖X‖ * ‖Y‖) := by field_simp

end Sizes

/-! ## The identity summed over the terms -/

section Sum

variable {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) {t : ℝ} {A : Field ℤ (Lie N)}
  {φ : Pt ℤ → Lie N} (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t)
  (hz : ∀ f, ‖zs t 0 A φ f‖ ≤ c₁ / 6) (hA : ∀ f, t * ‖A f‖ < c₁ / 3)
include h ht htp hz hA

/-- **The identity of Step 3 summed over the terms.** -/
theorem sum_id1 (e : Link ℤ) (X : Lie N) (Y : Field ℤ (Lie N)) {KY KV KW a : ℝ} (hKY : 0 ≤ KY)
    (hKV : 0 ≤ KV) (hKW : 0 ≤ KW) (ha : 0 ≤ a)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a)
    (hV : ∀ f, ‖Vf t A φ f‖ ≤ KV * (1 + (ldist e f : ℝ)) ^ (0 : ℝ))
    (hW : ∀ f, ‖Wf t A φ Y f‖ ≤ KW * (1 + (ldist e f : ℝ)) ^ a)
    (hfin : ∀ l' : ℕ, l' < 3 → termRowSum R Set.univ l' A e a ≠ ⊤) :
    ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Vf t A φ p.2] +
      ∑' p : Link ℤ, R.deriv A ![e, p] ![K2 t 0 A φ e (wv t φ e) (mid t X), Y p] +
      ∑' p : Link ℤ, R.deriv A ![e, p] ![X, Wf t A φ Y p] +
      ∑' p : Link ℤ, R.deriv A ![e, p] ![K2 t 0 A φ e (mid t X) (mid t (Y e)), Vf t A φ p] +
      R.deriv A ![e] ![K3 t 0 A φ e (wv t φ e) (mid t X) (mid t (Y e))] = 0 := by
  have h0 : termRowSum R Set.univ 1 A e 0 ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin 1 (by norm_num)) (termRowSum_mono R _ 1 A e ha)
  have H3 := hasSum_terms3 h.log h.pos R A e X Y (Vf t A φ) hKY hKV ha le_rfl hY hV
    (by rw [add_zero]; exact hfin 2 (by norm_num))
  have H2a := hasSum_terms2 h.log h.pos R A e (K2 t 0 A φ e (wv t φ e) (mid t X)) Y hKY ha hY
    (hfin 1 (by norm_num))
  have H2b := hasSum_terms2 h.log h.pos R A e X (Wf t A φ Y) hKW ha hW (hfin 1 (by norm_num))
  have H2c := hasSum_terms2 h.log h.pos R A e (K2 t 0 A φ e (mid t X) (mid t (Y e))) (Vf t A φ)
    hKV le_rfl hV h0
  have H1 := hasSum_terms1 h.log h.pos R A e (K3 t 0 A φ e (wv t φ e) (mid t X) (mid t (Y e))) ha
    (hfin 0 (by norm_num))
  have H := (((H3.add H2a).add H2b).add H2c).add H1
  refine H.unique ?_
  convert hasSum_zero with q
  exact term_id1 h R q t A φ ht htp hz hA e X Y

end Sum

/-! ## The bound -/

theorem rpow_zero_mul (K x : ℝ) : K * x ^ (0 : ℝ) = K := by rw [Real.rpow_zero, mul_one]

section Arith

variable {d x u KY t M Λ : ℝ} (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hx : x ≤ 1) (hKY : 0 ≤ KY) (ht : 0 ≤ t)
  (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
include hd hx0 hx hKY ht hM hΛ

theorem ar3 : d ^ 3 * (x * KY * (t * M * Λ ^ 2)) ≤ (d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by
  have h1 : d ^ 3 ≤ (d + 1) ^ 3 := pow_le_pow_left₀ hd (by linarith) 3
  have h2 : M ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : Λ ^ 2 ≤ (Λ + 1) ^ 2 := by nlinarith
  calc d ^ 3 * (x * KY * (t * M * Λ ^ 2)) ≤ (d + 1) ^ 3 * (1 * KY * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2)) := by
        gcongr
    _ = _ := by ring

omit hx0 hx hKY ht hM hΛ in
theorem d2_le : d ^ 2 ≤ (d + 1) ^ 3 := by
  calc d ^ 2 ≤ (d + 1) ^ 2 := pow_le_pow_left₀ hd (by linarith) 2
    _ ≤ (d + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem ar2a (hu0 : 0 ≤ u) (hu : u ≤ t * M * Λ * x) : d ^ 2 * (u * KY) ≤ (d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by
  have h1 := d2_le hd
  have h2 : M ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : Λ ≤ (Λ + 1) ^ 2 := by nlinarith
  calc d ^ 2 * (u * KY) ≤ (d + 1) ^ 3 * ((t * (M + 1) ^ 2 * (Λ + 1) ^ 2 * 1) * KY) := by
        gcongr
        refine hu.trans ?_
        gcongr
    _ = _ := by ring

theorem ar2b : d ^ 2 * (x * (t * M * Λ * KY)) ≤ (d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by
  have h1 := d2_le hd
  have h2 : M ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : Λ ≤ (Λ + 1) ^ 2 := by nlinarith
  calc d ^ 2 * (x * (t * M * Λ * KY)) ≤ (d + 1) ^ 3 * (1 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2 * KY)) := by
        gcongr
    _ = _ := by ring

omit hx0 in
theorem ar2c (hu0 : 0 ≤ u) (hu : u ≤ t * M * (x * KY)) :
    d ^ 2 * (u * (M * Λ)) ≤ (d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by
  have h1 := d2_le hd
  have h2 : M * M ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : Λ ≤ (Λ + 1) ^ 2 := by nlinarith
  have hu' : u ≤ t * M * KY := hu.trans (by gcongr; nlinarith)
  calc d ^ 2 * (u * (M * Λ)) ≤ (d + 1) ^ 3 * ((t * M * KY) * (M * Λ)) := by gcongr
    _ = (d + 1) ^ 3 * (t * (M * M) * Λ) * KY := by ring
    _ ≤ _ := by gcongr

theorem ar1 (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu : u ≤ t ^ 2 * M * Λ * (x * KY)) :
    d * u ≤ (d + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by
  have h1 : d ≤ (d + 1) ^ 3 := by nlinarith [pow_le_pow_left₀ hd (by linarith : d ≤ d + 1) 3]
  have h2 : M ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : Λ ≤ (Λ + 1) ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hu' : u ≤ t * M * Λ * KY := hu.trans (by
    calc t ^ 2 * M * Λ * (x * KY) ≤ t * M * Λ * (1 * KY) := by gcongr
      _ = _ := by ring)
  calc d * u ≤ (d + 1) ^ 3 * (t * M * Λ * KY) := by gcongr
    _ = (d + 1) ^ 3 * (t * M * Λ) * KY := by ring
    _ ≤ _ := by gcongr

end Arith

theorem abs5 (a b c d s : ℝ) : |-(a + b + c + d) - s| ≤ |a| + |b| + |c| + |d| + |s| := by
  rw [abs_le]
  constructor <;> linarith [abs_le.1 (le_refl |a|), abs_le.1 (le_refl |b|),
    abs_le.1 (le_refl |c|), abs_le.1 (le_refl |d|), abs_le.1 (le_refl |s|)]

theorem sum5 {a b c d s r3 r2 r1 K : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ r1) (h3 : 0 ≤ r3)
    (ha : a ≤ K * r2) (hb : b ≤ K * r2) (hc : c ≤ K * r2) (hd : d ≤ K * r1) (hs : s ≤ K * r3) :
    a + b + c + d + s ≤ 3 * K * (r3 + r2 + r1) := by
  nlinarith [mul_nonneg hK h1, mul_nonneg hK h3]

section Core

variable {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) {M t Λ : ℝ}
    (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
    (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t) {A : Field ℤ (Lie N)}
    {φ : Pt ℤ → Lie N} (hz : ∀ f, ‖zs t 0 A φ f‖ ≤ c₁ / 6) (hA : ∀ f, t * ‖A f‖ < c₁ / 3)
    (hφ : ∀ y, ‖φ y‖ ≤ Λ) (hAΛ : ∀ f, ‖A f‖ ≤ Λ) (hB : FinT R A) (e : Link ℤ) (X : Lie N)
    (Y : Field ℤ (Lie N)) {KY a : ℝ} (hKY : 0 ≤ KY) (ha : 0 ≤ a)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a)
    (hfin : ∀ l' : ℕ, l' < 3 → termRowSum R Set.univ l' A e a ≠ ⊤)
    (hrow : ∀ l' : ℕ, l' < 3 → wlRowNorm R l' A e a ≠ ⊤)
include h hM ht htp hz hA hφ hAΛ hB hKY ha hY hfin hrow

omit h ht hA hAΛ hB hKY ha hY hfin hrow in
theorem hV0' : ∀ f, ‖Vf t A φ f‖ ≤ (M * Λ) * (1 + (ldist e f : ℝ)) ^ (0 : ℝ) := fun f => by
  rw [rpow_zero_mul]; exact Vf_le hM htp hz hφ f

omit ht hA hB hKY ha hY hfin hrow in
theorem hVg0 : ∀ f, ‖Vf t A φ f - grad φ f‖ ≤ (t * M * Λ ^ 2) * (1 + (ldist e f : ℝ)) ^ (0 : ℝ) :=
  fun f => by rw [rpow_zero_mul]; exact Vf_sub_le hM htp hz hφ h hAΛ f

omit h hM ht htp hz hA hAΛ hB hKY ha hY hfin hrow in
theorem hg0 : ∀ f, ‖grad φ f‖ ≤ (2 * Λ) * (1 + (ldist e f : ℝ)) ^ (0 : ℝ) := fun f => by
  rw [rpow_zero_mul]
  calc ‖grad φ f‖ ≤ ‖φ f.tgt‖ + ‖φ f.1‖ := norm_sub_le _ _
    _ ≤ 2 * Λ := by linarith [hφ f.tgt, hφ f.1]

omit h ht hA hAΛ hB hKY ha hfin hrow in
theorem hW0 : ∀ f, ‖Wf t A φ Y f‖ ≤ (t * M * Λ * KY) * (1 + (ldist e f : ℝ)) ^ a := fun f => by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz f) 0 (by norm_num))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφ 0)
  refine (Wf_le hM htp hz hφ Y f).trans ?_
  rw [mul_assoc (t * M * Λ)]
  exact mul_le_mul_of_nonneg_left (hY f) (by positivity)

/-- The decomposition of the first claim. -/
theorem claim1_eq :
    Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, Y p.1, grad φ p.2]) ∧
    ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, grad φ p.2] =
      -(∑' p : Link ℤ, R.deriv A ![e, p] ![K2 t 0 A φ e (wv t φ e) (mid t X), Y p] +
        ∑' p : Link ℤ, R.deriv A ![e, p] ![X, Wf t A φ Y p] +
        ∑' p : Link ℤ, R.deriv A ![e, p] ![K2 t 0 A φ e (mid t X) (mid t (Y e)), Vf t A φ p] +
        R.deriv A ![e] ![K3 t 0 A φ e (wv t φ e) (mid t X) (mid t (Y e))]) -
      ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Vf t A φ p.2 - grad φ p.2] := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz e) 0 (by norm_num))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφ 0)
  have d3 := hB.isCml h.log h.pos R (l' := 2) (by norm_num)
  have f3 : coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs) e (a + 0) ≠ ⊤ := by
    rw [add_zero]; exact hrow 2 (by norm_num)
  have hV := hV0' hM htp hz hφ e
  have P3V := pair3 d3 e X Y (Vf t A φ) hKY (by positivity) ha le_rfl hY hV f3
  have P3g := pair3 d3 e X Y (grad φ) hKY (by positivity) ha le_rfl hY (hg0 hφ e) f3
  have P3d := pair3 d3 e X Y (fun f => Vf t A φ f - grad φ f) hKY (by positivity) ha le_rfl hY
    (hVg0 h hM htp hz hφ hAΛ e) f3
  have hid := sum_id1 h R ht htp hz hA e X Y hKY (by positivity : 0 ≤ M * Λ)
    (by positivity : 0 ≤ t * M * Λ * KY) ha hY hV (hW0 hM htp hz hφ e Y hY) hfin
  refine ⟨P3g.1, ?_⟩
  have hs : ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, grad φ p.2] =
      ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Vf t A φ p.2] -
        ∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Vf t A φ p.2 - grad φ p.2] := by
    rw [← P3V.1.tsum_sub P3d.1]
    exact tsum_congr fun p => coef3_slot2 d3 ![e, p.1, p.2] X (Y p.1) (grad φ p.2) (Vf t A φ p.2)
  rw [hs]
  linarith

/-- **The first claim for bounded fields.** -/
theorem claim1_core (ht1 : t ≤ 1) (hX : ‖X‖ ≤ 1) :
    Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, Y p.1, grad φ p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, grad φ p.2]| ≤
        3 * ((dimL N + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY) *
          ((wlRowNorm R 2 A e a).toReal + (wlRowNorm R 1 A e a).toReal +
            (wlRowNorm R 0 A e a).toReal) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz e) 0 (by norm_num))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφ 0)
  have hd : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  have hx0 := norm_nonneg X
  have d3 := hB.isCml h.log h.pos R (l' := 2) (by norm_num)
  have d2 := hB.isCml h.log h.pos R (l' := 1) (by norm_num)
  have d1 := hB.isCml h.log h.pos R (l' := 0) (by norm_num)
  have f3 : coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs) e (a + 0) ≠ ⊤ := by
    rw [add_zero]; exact hrow 2 (by norm_num)
  have f2 : coefRowNorm (l' := 1) (fun es Xs => R.deriv A es Xs) e a ≠ ⊤ := hrow 1 (by norm_num)
  have f2' : coefRowNorm (l' := 1) (fun es Xs => R.deriv A es Xs) e 0 ≠ ⊤ :=
    ne_top_of_le_ne_top f2 (Lib.Misc.coefRowNorm_mono _ e ha)
  have f1 : coefRowNorm (l' := 0) (fun es Xs => R.deriv A es Xs) e a ≠ ⊤ := hrow 0 (by norm_num)
  have r3e : (coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs) e (a + 0)).toReal =
      (wlRowNorm R 2 A e a).toReal := by rw [add_zero]; rfl
  have r2' : (coefRowNorm (l' := 1) (fun es Xs => R.deriv A es Xs) e 0).toReal ≤
      (wlRowNorm R 1 A e a).toReal := ENNReal.toReal_mono f2 (Lib.Misc.coefRowNorm_mono _ e ha)
  have hr3 : 0 ≤ (wlRowNorm R 2 A e a).toReal := ENNReal.toReal_nonneg
  have hr2 : 0 ≤ (wlRowNorm R 1 A e a).toReal := ENNReal.toReal_nonneg
  have hr1 : 0 ≤ (wlRowNorm R 0 A e a).toReal := ENNReal.toReal_nonneg
  have hYe : ‖Y e‖ ≤ KY := by simpa [Lib.Misc.ldist_self'] using hY e
  obtain ⟨hs, heq⟩ := claim1_eq h R hM ht htp hz hA hφ hAΛ hB e X Y hKY ha hY hfin hrow
  refine ⟨hs, ?_⟩
  rw [heq]
  have P3d := pair3 d3 e X Y (fun f => Vf t A φ f - grad φ f) hKY (by positivity) ha le_rfl hY
    (hVg0 h hM htp hz hφ hAΛ e) f3
  have P2a := pair2 d2 e (K2 t 0 A φ e (wv t φ e) (mid t X)) Y hKY ha hY f2
  have P2b := pair2 d2 e X (Wf t A φ Y) (by positivity) ha (hW0 hM htp hz hφ e Y hY) f2
  have P2c := pair2 d2 e (K2 t 0 A φ e (mid t X) (mid t (Y e))) (Vf t A φ) (by positivity) le_rfl
    (hV0' hM htp hz hφ e) f2'
  have P1 := pair1 d1 e (K3 t 0 A φ e (wv t φ e) (mid t X) (mid t (Y e))) ha f1
  have hK : 0 ≤ (dimL N + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * KY := by positivity
  refine (abs5 _ _ _ _ _).trans (sum5 hK hr1 hr3 ?_ ?_ ?_ ?_ ?_)
  · refine P2a.2.trans (mul_le_mul_of_nonneg_right ?_ hr2)
    exact ar2a hd hx0 hX hKY htp.le hM0 hΛ (norm_nonneg _) (X2_le hM htp hz hφ X e)
  · refine P2b.2.trans (mul_le_mul_of_nonneg_right ?_ hr2)
    exact ar2b hd hx0 hX hKY htp.le hM0 hΛ
  · refine P2c.2.trans (le_trans (mul_le_mul_of_nonneg_left r2' (by positivity))
      (mul_le_mul_of_nonneg_right ?_ hr2))
    exact ar2c hd hX hKY htp.le hM0 hΛ (norm_nonneg _)
      ((X4_le hM htp hz X (Y e) e).trans (by gcongr))
  · refine P1.trans (mul_le_mul_of_nonneg_right ?_ hr1)
    exact ar1 hd hx0 hX hKY htp.le hM0 hΛ ht1 (norm_nonneg _)
      ((X5_le hM htp hz hφ X (Y e) e).trans (by gcongr))
  · refine P3d.2.trans ?_
    rw [r3e]
    exact mul_le_mul_of_nonneg_right (ar3 hd hx0 hX hKY htp.le hM0 hΛ) hr3

end Core

end YMFlow.M2.Proofs.GaugeStep
