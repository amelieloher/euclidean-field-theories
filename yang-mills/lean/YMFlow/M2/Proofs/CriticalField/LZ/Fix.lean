module

public import YMFlow.M2.Proofs.CriticalField.LZ.Lst
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart10

/-!
# l.criticalfield, helper: the Taylor coefficients of `log 𝒞` along a curve `exp(sB)`, `B` of finite support

`coeff_fixed`: with the bounds of x.critcoeff (`BoundZ`) at the fields `exp(σB)`, the entries of the second
derivative along the curve satisfy the hypotheses of `coeff_curve` (`curve_rem`, `curve_coeff_le`), and
`log 𝒞(exp(sB))` is `-Re logI` over the fixed circle (`lst_eq_logI`); so its Taylor coefficients at `s = 0` are
`-Re aC k`, the contour integrals of the expansion of the resolvent.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem bound_mono {a K c c' d : ℝ} (ha : a ≤ K) (hc : c ≤ c') (hd : 0 ≤ d) (ha0 : 0 ≤ a) :
    a * Real.exp (-(c' * d)) ≤ K * Real.exp (-(c * d)) :=
  mul_le_mul ha (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (ha0.trans ha)

/-- The fields `exp(σB)` stay in the coarse ball for small `σ`. -/
theorem exists_small_curve (hN : 0 < N) {rb : ℝ} (hrb : 0 < rb) {B : Field ℤ (Lie N)} {Bm : ℝ} (hBm0 : 0 ≤ Bm)
    (hBm : ∀ f, ‖B f‖ ≤ Bm) : ∃ δ > 0, ∀ σ : ℝ, |σ| < δ → ∀ f, absSU (expMul (σ • B) 1 f) < rb := by
  obtain ⟨η, hη, h⟩ := Lib.SUChart.exists_absSU_expSU_lt hN hrb
  refine ⟨η / (Bm + 1), by positivity, fun σ hσ f => ?_⟩
  have e : expMul (σ • B) 1 f = expSU (σ • B f) := by simp [expMul]
  rw [e]
  refine h _ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |σ| * ‖B f‖ ≤ |σ| * (Bm + 1) := mul_le_mul_of_nonneg_left ((hBm f).trans (by linarith)) (abs_nonneg _)
    _ < η / (Bm + 1) * (Bm + 1) := mul_lt_mul_of_pos_right hσ (by positivity)
    _ = η := div_mul_cancel₀ _ (by positivity)

/-- **The Taylor coefficients of `log 𝒞` along `exp(sB)`.** -/
theorem coeff_fixed {K : Construction N ε} {W0 : LocalAction N c Cj} {r rb : ℝ} (hrb : 0 < rb)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r rb Ustar Cst Lst)
    (hBZ : ∀ n, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CritCoeff.BoundZ K W0 r rb n c₁ C₁)
    {M ν cH c₁ : ℝ} (hHD : Lib.Resolvent.HData (dC (N := N) K.b) (SdC K.b N) (critHessZ K W0 1 (Ustar 1)) M ν cH c₁)
    {c' ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ < c') (hcirc : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → c₁ - cH / 2 ≤ ‖z - c₁‖)
    {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)} (hB : ∀ f, f ∉ S → B f = 0) {Bm : ℝ} (hBm0 : 0 ≤ Bm)
    (hBm : ∀ f, ‖B f‖ ≤ Bm) (p q : FreeLinkZ K.b N) (k : Fin 3) :
    taylorCoeff k (fcur (fun V => Lst V p q) B) =
      -(aC (fun p q => fcur (fun V => critHessZ K W0 V (Ustar V) p q) B 0)
        (fun p q => taylorCoeff 1 (fcur (fun V => critHessZ K W0 V (Ustar V) p q) B))
        (fun p q => taylorCoeff 2 (fcur (fun V => critHessZ K W0 V (Ustar V) p q) B)) c' ρ p q k).re := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  have hS := erows_dC (N := N) hb
  choose cn Cn hcn hBn using hBZ
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_small_curve hN hrb hBm0 hBm
  set F : FreeLinkZ K.b N → FreeLinkZ K.b N → Field ℤ (SU N) → ℝ := fun p q V => critHessZ K W0 V (Ustar V) p q
  set H : ℝ → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ := fun s p q => fcur (F p q) B s
  have hV : ∀ σ : ℝ, |σ| < δ₁ → ∀ f, absSU (expMul (σ • B) 1 f) ≤ rb := fun σ hσ f => (hsmall σ hσ f).le
  -- the coefficient bounds along the curve
  have hCB : ∀ n σ, |σ| < δ₁ → ∀ p q : FreeLinkZ K.b N,
      M2.CoeffBound (M2.coarseChart (F p q) (expMul (σ • B) 1)) 0
        ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b q.1.1.1] n (cn n) (Cn n) ∧
      M2.CoeffBound (M2.coarseChart (fun V => Lst V p q) (expMul (σ • B) 1)) 0
        ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b q.1.1.1] n (cn n) (Cn n) := fun n σ hσ p q =>
    ⟨((hBn n Ustar Cst Lst hfam _ (hsmall σ hσ)).2 p q).1, ((hBn n Ustar Cst Lst hfam _ (hsmall σ hσ)).2 p q).2.2⟩
  have hCB1 : ∀ n (p q : FreeLinkZ K.b N), M2.CoeffBound (M2.coarseChart (F p q) 1) 0
      ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b q.1.1.1] n (cn n) (Cn n) := fun n p q => by
    have := (hCB n 0 (by rw [abs_zero]; exact hδ₁) p q).1
    rwa [Lib.Misc.expMul_zero_smul] at this
  -- one constant
  set cm := min (min (cn 0) (cn 1)) (min (cn 2) (cn 3))
  have hcm : 0 < cm := lt_min (lt_min (hcn 0) (hcn 1)) (lt_min (hcn 2) (hcn 3))
  have hcm_le : ∀ n, n ≤ 3 → cm ≤ cn n := by
    intro n hn
    interval_cases n
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set X : ℕ → ℝ := fun n => (S.card : ℝ) ^ n * (|Cn n| * Bm ^ n)
  have hX0 : ∀ n, 0 ≤ X n := fun n => by positivity
  set Kc := X 0 + X 1 + X 2 + X 3 + |Cn 0|
  have hXK : ∀ n, n ≤ 3 → X n ≤ Kc := by
    intro n hn
    have := hX0 0; have := hX0 1; have := hX0 2; have := hX0 3; have := abs_nonneg (Cn 0)
    interval_cases n <;> simp only [Kc] <;> linarith
  have hKc : 0 ≤ Kc := (hX0 0).trans (hXK 0 (by norm_num))
  have hdC : ∀ p q : FreeLinkZ K.b N, (0 : ℝ) ≤ pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b q.1.1.1) :=
    fun _ _ => Nat.cast_nonneg _
  -- the hypotheses of `coeff_curve`
  have hH0 : ∀ p q, H 0 p q = critHessZ K W0 1 (Ustar 1) p q := fun p q => fcur_zero _ _
  have h0b : ∀ p q, |H 0 p q| ≤ Kc * Real.exp (-(cm * dC K.b p q)) := by
    intro p q
    have h := coeff0_abs_le (hcn 0).le (hCB1 0 p q)
    rw [hH0]
    refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (bound_mono (by simp only [Kc]; linarith [hX0 0, hX0 1, hX0 2, hX0 3]) (hcm_le 0 (by norm_num))
        (hdC p q) (abs_nonneg _)))
  have hjb : ∀ j, j ≤ 3 → ∀ p q, |taylorCoeff j (fcur (F p q) B)| ≤ Kc * Real.exp (-(cm * dC K.b p q)) := by
    intro j hj p q
    exact (curve_coeff_le hB hBm0 hBm (hcn j).le (hCB1 j p q)).trans
      (bound_mono (hXK j hj) (hcm_le j hj) (hdC p q) (hX0 j))
  have hrem : ∀ s, |s| < δ₁ → ∀ p q,
      |H s p q - (H 0 p q + taylorCoeff 1 (fcur (F p q) B) * s + taylorCoeff 2 (fcur (F p q) B) * s ^ 2)| ≤
        Kc * Real.exp (-(cm * dC K.b p q)) * |s| ^ 3 := by
    intro s hs p q
    have h := curve_rem (F := F p q) hB hBm0 hBm (fun n => (hcn n).le)
      (fun n _ σ hσ => (hCB n σ hσ p q).1) hs
    have e0 : taylorCoeff 0 (fcur (F p q) B) = H 0 p q := by simp [taylorCoeff]; rfl
    rw [e0] at h
    refine h.trans (mul_le_mul_of_nonneg_right (bound_mono (hXK 3 le_rfl) (hcm_le 3 le_rfl) (hdC p q) (hX0 3))
      (pow_nonneg (abs_nonneg _) 3))
  -- the resolvents outside the circle
  have hext : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (H 0)) ∧
      ‖resolvent (Lib.Resolvent.opR (H 0)) z‖ ≤ 4 / cH * SdC K.b N (Lib.Resolvent.rrate (SdC K.b N) M ν cH) := by
    intro z hz
    have e : H 0 = critHessZ K W0 1 (Ustar 1) := funext fun p => funext fun q => hH0 p q
    obtain ⟨h1, -, h3, -⟩ := hHD.res (hcirc z hz)
    rw [e]; exact ⟨h1, h3⟩
  have hB0 : 0 ≤ 4 / cH * SdC K.b N (Lib.Resolvent.rrate (SdC K.b N) M ν cH) :=
    mul_nonneg (div_nonneg (by norm_num) hHD.hc.le) ((hS _ hHD.rrate_pos).1)
  -- the function
  have hf : ContDiffAt ℝ 2 (fcur (fun V => Lst V p q) B) 0 := by
    have := (hCB 2 0 (by rw [abs_zero]; exact hδ₁) p q).2
    exact (curve_deriv_le hB hBm0 hBm (hcn 2).le this).1
  have hfL : ∀ s, |s| < δ₁ → (∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (H s))) →
      fcur (fun V => Lst V p q) B s = -(Lib.Resolvent.logI (Lib.Resolvent.entL p q) (Lib.Resolvent.opR (H s)) c' ρ).re := by
    intro s hs hres
    have hdec : ∀ p q : FreeLinkZ K.b N, |H s p q| ≤ |Cn 0| * Real.exp (-(cn 0 * dC K.b p q)) := by
      intro p q
      have h := coeff0_abs_le (hcn 0).le (hCB 0 s hs p q).1
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have hRS := (kdec_of_abs hdec).rs hS (abs_nonneg _) (hcn 0)
    exact lst_eq_logI hfam (hV s hs) hRS hρ hρc hres p q
  exact coeff_curve hS hcm hKc h0b (hjb 1 (by norm_num)) (hjb 2 (by norm_num)) hrem hδ₁ hρ hρc hB0 hext p q hf
    hδ₁ hfL k

end YMFlow.M2.Proofs.CriticalField
