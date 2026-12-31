module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Statements.Restrict
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M456.Proofs.QuadApprox.Lift
public import YMFlow.M456.Proofs.QuadApprox.Scalar
public import YMFlow.M456.Proofs.QuadApprox.Grad
public import YMFlow.M456.Proofs.QuadApprox.W0
public import YMFlow.M456.Proofs.QuadApprox.W0conj
public import YMFlow.M456.Proofs.QuadApprox.Cov
public import YMFlow.M456.Proofs.QuadApprox.Quad
public import YMFlow.M456.Proofs.QuadApprox.Trunc
public import YMFlow.M456.Proofs.QuadApprox.Setup
public import YMFlow.M456.Proofs.QuadApprox.Pair
public import YMFlow.M456.Proofs.QuadApprox.Eigen
public import YMFlow.M456.Proofs.QuadApprox.Core
public import YMFlow.M456.Proofs.QuadApprox.Four
public import YMFlow.M456.Proofs.QuadApprox.CoreBound
public import YMFlow.M456.Proofs.QuadApprox.Approx
public import YMFlow.M456.Proofs.QuadApprox.Assemble

/-!
# Proof of l.quadapprox (Lemma 13.4, 13:314-332)

`𝔪_R = lift(ψ_j(𝒦)(g ⊗ g) restricted to Y_R)` with `j = ⌊R/j₀⌋` (`𝔪_R = 0` if `j < 2`). The error
`𝔣 - 𝒦𝒲₀^*𝔪_R𝒲₀` is `χ_j(𝒦)𝔣` plus `𝒦𝒲₀^*(tail)𝒲₀`; the first costs `j⁻⁸` (`core_bound`, through the Fourier
transform), the second `e^{-2cR}` (x.filters' tail bound). Uses x.filters, x.gaussianenergy and l.km; the
statement of l.gradinv is not used: `𝒲₀^* s 𝒲₀ = s` for `s` vanishing on gradients is proved directly by
truncation (`tsum_mul_grad_eq_zero`).
-/

public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

/-- With no basis elements there is nothing to approximate. -/
theorem empty_case {N : ℕ} {ε : ℝ} (K : Construction N ε) (hE : IsEmpty (LieIdx N)) :
    M456.QuadApprox.Stmt N ε K := by
  have hq : ∀ q q' : LMat N, q = q' := fun q q' => funext fun x => (IsEmpty.false x.2).elim
  refine ⟨0, fun m R _ => ⟨0, fun x _ => (IsEmpty.false x.2).elim, fun x _ => (IsEmpty.false x.2).elim,
    fun _ x _ => (IsEmpty.false x.2).elim, ?_, Summable.of_finite, fun Ω₀ _ P A _ _ => ?_⟩⟩
  · rw [hq 0 (liftM 0), liftM_zero]
    simp [LMat.hsNorm]
  · rw [hq (calK (Kseq K.params m) (W0conj 0)) (flatHess (plaqJ 0))]
    simp only [sub_self]
    refine ⟨MemLp.zero', ?_⟩
    simp

theorem sW0_zero : sW0 0 = 0 := by
  funext e e'
  simp [sW0]

theorem sK_zero (K : Kern) : sK K 0 = 0 := by
  funext e e'
  simp [sK]

theorem sVanish_zero : SVanish 0 := fun φ e => by simp

theorem lt_of_div_lt {R j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h : ¬ 2 ≤ R / j₀) : R < 2 * j₀ := by
  have h1 := Nat.div_add_mod R j₀
  have h2 := Nat.mod_lt R (by omega : j₀ > 0)
  have h3 : R / j₀ ≤ 1 := by omega
  nlinarith

theorem le_of_div {R j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h : 2 ≤ R / j₀) : R ≤ 2 * (R / j₀) * j₀ := by
  have h1 := Nat.div_add_mod R j₀
  have h2 := Nat.mod_lt R (by omega : j₀ > 0)
  nlinarith

theorem exp_sq_le {c' : ℝ} (hc' : 0 < c') {R : ℝ} (hR : 0 < R) :
    Real.exp (-(c' * R)) ^ 2 ≤ (Nat.factorial 8 / (2 * c') ^ 8) * (R ^ 8)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (x := 2 * c' * R) (by positivity) 8
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(c' * R) = -(2 * c' * R) by push_cast; ring, Real.exp_neg]
  have hf : (0 : ℝ) < Nat.factorial 8 := by positivity
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hf] at h
  calc (1 : ℝ) = (2 * c' * R) ^ 8 / Nat.factorial 8 * (Nat.factorial 8 / (2 * c') ^ 8 * (R ^ 8)⁻¹) := by
        field_simp
    _ ≤ Real.exp (2 * c' * R) * (Nat.factorial 8 / (2 * c') ^ 8 * (R ^ 8)⁻¹) := by
        gcongr
        rw [div_le_iff₀ hf]; exact h
    _ = _ := by ring

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.Filters.Stmt N ε K) →
    (_root_.YMFlow.M456.GaussianEnergy.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.GradInv.Stmt N) → _root_.YMFlow.M456.QuadApprox.Stmt N ε K := by
  intro N ε K hFil hGE hKm _
  rcases isEmpty_or_nonempty (LieIdx N) with hE | ⟨⟨α₀⟩⟩
  · exact empty_case K hE
  obtain ⟨S, hS0, hSm⟩ := cm_bound hKm
  obtain ⟨-, -, c, ν, Ck, hc, -, hν, hCk, hall, -⟩ := hKm
  obtain ⟨hlam, -, ⟨CP, hPoly⟩, ν', c', j₀, hν', hc', hj₀, hB⟩ := hFil
  obtain ⟨CF, hCF⟩ := hB 16 (by norm_num)
  obtain ⟨Cc, hCc0, hcore⟩ := core_bound hlam hPoly hc hν hCk (fun m => (hall m 0).1)
  obtain ⟨-, hGE⟩ := hGE
  obtain ⟨card, hcard_def⟩ : ∃ x : ℝ, x = (Fintype.card (LieIdx N) : ℝ) := ⟨_, rfl⟩
  have hcard : 0 ≤ card := by rw [hcard_def]; exact Nat.cast_nonneg _
  obtain ⟨A0, hA0⟩ : ∃ x : ℝ, x = ∑' ff : Link ℤ × Link ℤ, |fS ff.1 ff.2| := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; exact tsum_nonneg fun _ => abs_nonneg _
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = S ^ 2 * (card * A0) ^ 2 * (2 * (j₀ : ℝ)) ^ 8 := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = card * Cc * (2 * (j₀ : ℝ)) ^ 8 +
    S ^ 2 * (card * (128 * c⁻¹ * |CF|)) ^ 2 * (Nat.factorial 8 / (2 * c') ^ 8) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨C1 + C2 + |CF|, fun m R hR => ?_⟩
  have hcl : InClass c ν (Kseq K.params m) := (hall m 0).1.2.1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hX0 : (0 : ℝ) ≤ ((R : ℝ) ^ 8)⁻¹ := by positivity
  have hzpow : (R : ℝ) ^ (-8 : ℤ) = ((R : ℝ) ^ 8)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [hzpow]
  by_cases hj : 2 ≤ R / j₀
  · set j := R / j₀ with hj_def
    obtain ⟨hid, hhs, hl1, htail⟩ := (hCF m j hj 0).2 (flatHess (plaqJ 0)) isLocalMat_flatHess
    have htail' := (htail R rfl).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self CF) (Real.exp_pos _).le))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := level_bound α₀ hc hν hcl hS0 (hSm m).1 hid hν' hl1
      (by positivity) htail' (hcore m j hj)
    have hRj : (R : ℝ) ≤ 2 * j * j₀ := by exact_mod_cast le_of_div hj₀ hj
    have hjR : (j : ℝ) ≤ R := by exact_mod_cast Nat.div_le_self R j₀
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    refine ⟨mRof (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) R, h1, h2, h3,
      h4.trans (hhs.trans (ENNReal.ofReal_le_ofReal ?_)), h5, fun Ω₀ _ P A hP hA => ?_⟩
    · have : CF * (j : ℝ) ^ 2 ≤ |CF| * (R : ℝ) ^ 2 :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hj0.le hjR 2) (by positivity) (abs_nonneg _)
      nlinarith [sq_nonneg (R : ℝ)]
    obtain ⟨hc1, hcov, -, -⟩ := hGE m Ω₀ _ P A hP hA
    obtain ⟨hm, hE⟩ := h6 Ω₀ P A (fun q hq => hc1 q hq) (fun q hq hs hv => hcov q q hq hs hv hq hs hv)
    rw [← hcard_def] at hE
    refine ⟨hm, hE.trans ?_⟩
    have hjinv : ((j : ℝ) ^ 8)⁻¹ ≤ (2 * (j₀ : ℝ)) ^ 8 * ((R : ℝ) ^ 8)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ hR0.le (by linarith) 8
    have hex := exp_sq_le hc' hR0
    have t1 : card * (Cc * ((j : ℝ) ^ 8)⁻¹) ≤ card * Cc * (2 * (j₀ : ℝ)) ^ 8 * ((R : ℝ) ^ 8)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hjinv (mul_nonneg hcard hCc0)
      linarith
    have t2 : S ^ 2 * (card * (128 * c⁻¹ * (|CF| * Real.exp (-(c' * R))))) ^ 2 ≤
        S ^ 2 * (card * (128 * c⁻¹ * |CF|)) ^ 2 * (Nat.factorial 8 / (2 * c') ^ 8) * ((R : ℝ) ^ 8)⁻¹ := by
      have hk : 0 ≤ S ^ 2 * (card * (128 * c⁻¹ * |CF|)) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hex hk
      calc S ^ 2 * (card * (128 * c⁻¹ * (|CF| * Real.exp (-(c' * R))))) ^ 2
          = S ^ 2 * (card * (128 * c⁻¹ * |CF|)) ^ 2 * Real.exp (-(c' * R)) ^ 2 := by ring
        _ ≤ _ := by linarith
    have t3 : 0 ≤ (C1 + |CF|) * ((R : ℝ) ^ 8)⁻¹ := by positivity
    have : (C1 + C2 + |CF|) * ((R : ℝ) ^ 8)⁻¹ = (C1 + |CF|) * ((R : ℝ) ^ 8)⁻¹ +
        (card * Cc * (2 * (j₀ : ℝ)) ^ 8 * ((R : ℝ) ^ 8)⁻¹ +
          S ^ 2 * (card * (128 * c⁻¹ * |CF|)) ^ 2 * (Nat.factorial 8 / (2 * c') ^ 8) * ((R : ℝ) ^ 8)⁻¹) := by
      rw [hC2]; ring
    rw [this]
    linarith
  · have hRl : R < 2 * j₀ := lt_of_div_lt hj₀ hj
    have hb : calK (Kseq K.params m) (W0conj (liftM (N := N) 0)) = liftM 0 := by
      rw [W0conj_liftM, calK_liftM, sW0_zero, sK_zero]
    have h0 : Summable fun ff : Link ℤ × Link ℤ => |(0 : Link ℤ → Link ℤ → ℝ) ff.1 ff.2| := by simp
    refine ⟨liftM 0, isSymm_liftM fun _ _ => rfl, fun x y h => ?_, conjInv_liftM _, ?_, ?_,
      fun Ω₀ _ P A hP hA => ?_⟩
    · exfalso; apply h; simp [liftM_apply]
    · rw [liftM_zero]; simp [LMat.hsNorm]
    · rw [hb]; exact absSummable_liftM h0
    obtain ⟨hc1, hcov, -, -⟩ := hGE m Ω₀ _ P A hP hA
    have hS := Lib.Gaussian.abs_scalarCov_le (N := N) hS0 (hSm m).1
    have habcd : ∀ x y, flatHess (N := N) (plaqJ 0) x y =
        liftM (N := N) 0 x y + (liftM fS x y + liftM 0 x y) := fun x y => by
      rw [flatHess_eq_fS]; simp [liftM_apply]
    have hfs : ∀ e e', fS e e' = fS e' e := fun e e' => by simp only [fS, tens]; ring
    have hfv : SVanish fS := sVanish_tens g0 (perpGrad_curlTest _)
    obtain ⟨hm, hE⟩ := quad_diff_bound (P := P) (A := A) hS (fun q hq => hc1 q hq)
      (fun q hq hs hv => hcov q q hq hs hv hq hs hv) habcd
      (by rw [flatHess_eq_fS]; exact absSummable_liftM summable_fS) (absSummable_liftM h0)
      (absSummable_liftM summable_fS) (absSummable_liftM h0) (isSymm_liftM hfs) (vanishesOnGrad_liftM hfv)
      (isSymm_liftM fun _ _ => rfl) (vanishesOnGrad_liftM sVanish_zero)
    rw [hb]
    refine ⟨hm, hE.trans ?_⟩
    have v1 := (le_abs_self _).trans (abs_Vq_le hS0 hS (absSummable_liftM (N := N) summable_fS))
    have v2 := (le_abs_self _).trans (abs_Vq_le hS0 hS (absSummable_liftM (N := N) h0))
    rw [absSum_liftM summable_fS, ← hcard_def, ← hA0] at v1
    rw [absSum_liftM h0] at v2
    simp only [Pi.zero_apply, abs_zero, tsum_zero, mul_zero] at v2
    have hR8 : 1 ≤ (2 * (j₀ : ℝ)) ^ 8 * ((R : ℝ) ^ 8)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hR0.le (by exact_mod_cast hRl.le) 8
    have hC1X : S ^ 2 * (card * A0) ^ 2 ≤ C1 * ((R : ℝ) ^ 8)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hR8 (by positivity : 0 ≤ S ^ 2 * (card * A0) ^ 2)
      rw [hC1]; linarith
    have : 0 ≤ (C2 + |CF|) * ((R : ℝ) ^ 8)⁻¹ := by positivity
    nlinarith

end YMFlow.M456.Proofs.QuadApprox
