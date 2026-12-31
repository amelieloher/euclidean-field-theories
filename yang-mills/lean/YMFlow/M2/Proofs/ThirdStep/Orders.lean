module

public import YMFlow.M2.Proofs.ThirdStep.Facts
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# l.thirdstep: the sizes of `E[D³𝓡_m(A + Z_m)]` (l.localisation, l.smoothing)

With the realization of `Z_m` (`Setup`): `‖E[D³𝓡_m(A+Z_m)]‖_{f,D} ≤ Cβ_m^C` for every field (l.localisation
(i)), it is of order `u` if `|A| ≤ K₀(log β_m)^D` (l.localisation (iii), `Moment`, with `D` raised so that
`K₀(log β)^D ≤ (log β)^{D'}` and the variances `≤ (log β)^{2D'}`), and the differences at two such fields
are bounded by l.smoothing (`LipschitzU`). The constants of M1 Uniform are collected in `unif`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem one_le_b : 1 ≤ K.b := by have := K.three_le_b; omega

theorem rpow_mul_le {b x y z : ℝ} (hb : 1 ≤ b) (h : x + y ≤ z) : b ^ x * b ^ y ≤ b ^ z := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hb h

/-- `‖E[D³𝓡_m(A + Z_m)]‖_{f,D} ≤ Cβ_m^C` for every field `A` (l.localisation (i)). -/
theorem gauss_bound (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      ∀ (f : Link ℤ) (A : Field ℤ (Lie N)),
        coefRowNorm (l' := 2) (fun es Xs => (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs) f D ≤
          ENNReal.ofReal (C * Dt.βs m ^ C) := by
  obtain ⟨CB, hCB⟩ := hloc.1 u cdec Cdec C2 C3 D hD
  refine ⟨max CB 0, le_max_right _ _, fun Dt m hm f A => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hP, hZ, -⟩ := hset m
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith [Dt.hyp.three_le m hm.le]
  refine (Lib.Gaussian.coefRowNorm_gauss_le (Dt.R m) hZ (Dt.hyp.decay m hm.le) A f D).trans ?_
  calc ∫⁻ ω, wlRowNorm (Dt.R m) 2 (A + Z ω) f D ∂P ≤ ∫⁻ _, ENNReal.ofReal (CB * Dt.βs m ^ CB) ∂P :=
        lintegral_mono fun ω => (hCB Dt m hm.le 2 (by norm_num) (A + Z ω) f).1
    _ = ENNReal.ofReal (CB * Dt.βs m ^ CB) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rcases le_total 0 CB with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg (by linarith) _))

/-- `‖E[D³𝓡_m(A + Z_m)]‖_{f,D}` is of order `u` if `|A| ≤ K₀(log β_m)^D` (l.localisation (iii)). -/
theorem gauss_order (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (K₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      ∀ (f : Link ℤ) (A : Field ℤ (Lie N)), (∀ g, ‖A g‖ ≤ K₀ * Real.log (Dt.βs m) ^ D) →
        coefRowNorm (l' := 2) (fun es Xs => (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs) f D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-u + ε₁)) := by
  obtain ⟨DA, hDA, hDA'⟩ := Lib.Misc.absorb K₀ D
  obtain ⟨DF, -, hDF'⟩ := Lib.Misc.absorb CF 0
  set D4 := max DA DF
  have hD4 : D ≤ D4 := hDA.trans (le_max_left _ _)
  obtain ⟨Cm, hCm⟩ := hloc.2.2.2.2.2.2 u cdec Cdec C2 C3 D4 (hD.trans hD4) (2 * ε₁) (by positivity)
  refine ⟨Real.sqrt (max Cm 0), Real.sqrt_nonneg _, fun Dt m hm f A hA => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hP, hZ, hvar⟩ := hset m
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ0 : (0 : ℝ) < Dt.βs m := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  have hA' : weightedSup A f D4 ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D4) :=
    Lib.Resolvent.weightedSup_le_of_bdd (fun g => (hA g).trans ((hDA' _ hβ3).trans
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)))) f (by linarith)
  have hv : ∀ (g : Link ℤ) (a : LieIdx N),
      scalarCov (Gseq K.params m) (g, a) (g, a) ≤ Real.log (Dt.βs m) ^ (2 * D4) := by
    intro g a
    refine (hvar g a).trans ?_
    have h1 := hDF' _ hβ3
    rw [Real.rpow_zero, mul_one] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hL ?_)
    have : DF ≤ D4 := le_max_right _ _
    linarith
  obtain ⟨hmeas, hmom⟩ := hCm Dt m hm.le 2 (by norm_num) f A hA' Ω₀ P Z _ hP hZ hv
  refine (Lib.Misc.coefRowNorm_mono _ f hD4).trans ((Lib.Gaussian.coefRowNorm_gauss_le (Dt.R m) hZ (Dt.hyp.decay m hm.le)
    A f D4).trans ((Lib.Misc.lintegral_le_sqrt hmeas).trans ?_))
  have hx : 0 ≤ max Cm 0 * Dt.βs m ^ (-(2 * u) + 2 * ε₁) := by positivity
  calc (∫⁻ ω, wlRowNorm (Dt.R m) 2 (A + Z ω) f D4 ^ 2 ∂P) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (max Cm 0 * Dt.βs m ^ (-(2 * u) + 2 * ε₁))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hmom.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)))) (by norm_num)
    _ = ENNReal.ofReal ((max Cm 0 * Dt.βs m ^ (-(2 * u) + 2 * ε₁)) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)
    _ = _ := by
        congr 1
        rw [Real.mul_rpow (le_max_right _ _) (Real.rpow_nonneg hβ0.le _), ← Real.sqrt_eq_rpow,
          ← Real.rpow_mul hβ0.le]
        congr 2
        ring

/-- l.smoothing (`LipschitzU`) at two fields bounded by `K₀(log β_m)^D` which agree on the tree. -/
theorem gauss_lip (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (u cdec Cdec : ℝ)
    (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (K₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 ≤ w → ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ (f : Link ℤ) (A A' : Field ℤ (Lie N)),
        (∀ g, inTree K.b g → A g = A' g) → (∀ g, ‖A g‖ ≤ K₀ * Real.log (Dt.βs m) ^ D) →
        (∀ g, ‖A' g‖ ≤ K₀ * Real.log (Dt.βs m) ^ D) →
        coefRowNorm (l' := 2) (fun es Xs =>
            (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs -
              (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A' es Xs) f D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-u + ε₁)) * fieldSup (A - A') (nearLinks (Dt.βs m) f) +
            ENNReal.ofReal (Cw * Dt.βs m ^ (-w)) := by
  obtain ⟨DA, hDA, hDA'⟩ := Lib.Misc.absorb K₀ D
  obtain ⟨CL, hCL⟩ := hsm.2.2 u cdec Cdec C2 C3 DA (hD.trans hDA) ε₁ hε₁
  refine ⟨max CL 0, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨Cw, hCw⟩ := hCL w hw
  refine ⟨max Cw 0, le_max_right _ _, fun Dt m hm f A A' hT hA hA' => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ0 : (0 : ℝ) ≤ Dt.βs m := by linarith
  have hb : ∀ B : Field ℤ (Lie N), (∀ g, ‖B g‖ ≤ K₀ * Real.log (Dt.βs m) ^ D) →
      weightedSup B f DA ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ DA) := fun B hB =>
    Lib.Resolvent.weightedSup_le_of_bdd (fun g => (hB g).trans (hDA' _ hβ3)) f (by linarith)
  refine (Lib.Misc.coefRowNorm_mono _ f hDA).trans ((hCw Dt m hm f A A' hT (hb A hA) (hb A' hA')).trans ?_)
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.rpow_nonneg hβ0 _))) _) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0 _)))

end YMFlow.M2.Proofs.ThirdStep
