module

public import YMFlow.M2.Proofs.Smoothing.Setup
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Taylor.Taylor16

/-!
# l.smoothing (Lemma 10.4, 10-contraction.tex:105-132)

The expectation `E[D³𝓡_m(A+Z_m)]` with the identity link is `Σ_t E[D³𝔯_t(A+Z_m)]`, an integral
(`Smoothing/Expect.lean`; laws of finite sets of coordinates in `Smoothing/Law.lean`). The estimate:
the terms are split into those supported in `Y_m(e)` and the others (`Smoothing/Near.lean`); for the
near part, `Z_m` is shifted on the free links of `Y_m(e)` by `A' - A` (Cameron–Martin,
`Smoothing/Shift.lean`) and Cauchy–Schwarz gives the factor `(e^q - 1)^{1/2}`, `q ≤ |A - A'|²|Y_f|/c`
(`Smoothing/Estimate.lean`, `Smoothing/Bound.lean`). The moments of the near and far row sums come
from l.localisation (`Bound`, `Far`, `Moment`; `Smoothing/Assemble.lean`), the constants of `Γ_m` from
l.km, Statement 4.9(i) and Statement 4.15 (`Smoothing/Setup.lean`), `|Y_f|` from `Smoothing/Count.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem defined {cΓ CF : ℝ} (hset : Setup K cΓ CF) : _root_.YMFlow.M2.Smoothing.Defined N ε K := by
  intro u cdec Cdec C2 C3 Dt m hm A es Xs
  obtain ⟨Ω₀, _, P, Z, hP, hZ, -⟩ := hset m
  exact Lib.Taylor.gaussDerivDomain_idK (Dt.R m) hZ (Dt.hyp.decay m hm.le) A es Xs

theorem lipschitz (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {cΓ CF : ℝ} (hcΓ : 0 < cΓ)
    (hset : Setup K cΓ CF) : _root_.YMFlow.M2.Smoothing.Lipschitz N ε K := by
  intro u cdec Cdec C2 C3 D hD
  obtain ⟨CB, hCB⟩ := hloc.1 u cdec Cdec C2 C3 D hD
  have hκ : (0 : ℝ) ≤ Fintype.card (Fin 3 → LieIdx N) := Nat.cast_nonneg _
  have hB0 : 0 ≤ max CB 0 := le_max_right _ _
  have hc36 : 0 ≤ 36 / Real.sqrt cΓ := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨max (36 / Real.sqrt cΓ * ((Fintype.card (Fin 3 → LieIdx N) : ℝ) * (2 * (2 * max CB 0))))
    (8 + max CB 0), fun w hw => ?_⟩
  obtain ⟨Cf, hCf⟩ := hloc.2.1 u cdec Cdec C2 C3 D hD w hw
  refine ⟨2 * ((Fintype.card (Fin 3 → LieIdx N) : ℝ) * max Cf 0), fun Dt m hm e A A' hAA => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hP, hZ, hT, hlow, -⟩ := hset m
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith [Dt.hyp.three_le m hm.le]
  have hβ0 : (0 : ℝ) ≤ Dt.βs m := by linarith
  have hdec := Dt.hyp.decay m hm.le
  have hK : 0 ≤ max CB 0 * Dt.βs m ^ max CB 0 := mul_nonneg hB0 (Real.rpow_nonneg hβ0 _)
  have hwl : ∀ B, wlRowNorm (Dt.R m) 2 B e D ≤ ENNReal.ofReal (max CB 0 * Dt.βs m ^ max CB 0) :=
    fun B => ((hCB Dt m hm.le 2 (by norm_num) B e).1).trans (ofReal_le_max hβ1)
  have hall : ∀ B, termRowSum (Dt.R m) Set.univ 2 B e D ≤
      ENNReal.ofReal (max CB 0 * Dt.βs m ^ max CB 0) :=
    fun B => ((hCB Dt m hm.le 2 (by norm_num) B e).2).trans (ofReal_le_max hβ1)
  have hfar : ∀ B, termRowSum (Dt.R m) (farTerms (Dt.βs m) e) 2 B e D ≤
      ENNReal.ofReal (max Cf 0 * Dt.βs m ^ (-w)) :=
    fun B => (hCf Dt m hm.le 2 (by norm_num) B e).trans (ofReal_le_max' hβ0)
  have ha : ENNReal.ofReal (36 / Real.sqrt cΓ * (1 + Real.log (Dt.βs m)) ^ 8) ≤
      ENNReal.ofReal (36 / Real.sqrt cΓ * Dt.βs m ^ (8 : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc36)
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hβ1]) (one_add_log_le (by linarith)) 8
  refine (core hβ1 (Dt.R m) e hdec hZ hT hcΓ hlow D hAA).trans (assemble ha
    (near_l2_triv (Dt.R m) e hdec A Z hK hwl hall) (near_l2_triv (Dt.R m) e hdec A' Z hK hwl hall)
    (far_l1 (Dt.R m) e A Z D hfar) (far_l1 (Dt.R m) e A' Z D hfar)
    (mul_nonneg hc36 (Real.rpow_nonneg hβ0 _)) (mul_nonneg hκ (mul_nonneg zero_le_two hK))
    (mul_nonneg hκ (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0 _)))
    (arithL hβ1 hc36 hB0 hκ) (le_of_eq (by ring)))

theorem lipschitzU (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {cΓ CF : ℝ} (hcΓ : 0 < cΓ)
    (hset : Setup K cΓ CF) : _root_.YMFlow.M2.Smoothing.LipschitzU N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  by_cases hu : 0 ≤ u
  swap
  · exact ⟨0, fun w _ => ⟨0, fun Dt => absurd Dt.hyp.u_nonneg hu⟩⟩
  obtain ⟨D', hDD', hD'⟩ := exists_D' CF D hD
  obtain ⟨Cm, hCm⟩ := hloc.2.2.2.2.2.2 u cdec Cdec C2 C3 D' (hD.trans hDD') ε₁ hε₁
  obtain ⟨Cu, hCu⟩ := hloc.2.1 u cdec Cdec C2 C3 D hD u hu
  have hκ : (0 : ℝ) ≤ Fintype.card (Fin 3 → LieIdx N) := Nat.cast_nonneg _
  have hc36 : 0 ≤ 36 / Real.sqrt cΓ := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨36 / Real.sqrt cΓ * (1 + 1 / (ε₁ / 16)) ^ 8 * (2 * ((Fintype.card (Fin 3 → LieIdx N) : ℝ) *
    (Real.sqrt (max Cm 0) + max Cu 0))), fun w hw => ?_⟩
  obtain ⟨Cf, hCf⟩ := hloc.2.1 u cdec Cdec C2 C3 D hD w hw
  refine ⟨2 * ((Fintype.card (Fin 3 → LieIdx N) : ℝ) * max Cf 0),
    fun Dt m hm e A A' hAA hA hA' => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hP, hZ, hT, hlow, hvar⟩ := hset m
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hβ0 : (0 : ℝ) < Dt.βs m := by linarith
  have hdec := Dt.hyp.decay m hm.le
  have hfu : ∀ B, termRowSum (Dt.R m) (farTerms (Dt.βs m) e) 2 B e D ≤
      ENNReal.ofReal (max Cu 0 * Dt.βs m ^ (-u)) :=
    fun B => (hCu Dt m hm.le 2 (by norm_num) B e).trans (ofReal_le_max' hβ0.le)
  have hfar : ∀ B, termRowSum (Dt.R m) (farTerms (Dt.βs m) e) 2 B e D ≤
      ENNReal.ofReal (max Cf 0 * Dt.βs m ^ (-w)) :=
    fun B => (hCf Dt m hm.le 2 (by norm_num) B e).trans (ofReal_le_max' hβ0.le)
  have hmom : ∀ A₀ : Field ℤ (Lie N), weightedSup A₀ e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D) →
      (∫⁻ ω, nearRow (Dt.R m) e D (A₀ + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((Fintype.card (Fin 3 → LieIdx N) : ℝ) *
          (Real.sqrt (max Cm 0) * Dt.βs m ^ (-u + ε₁ / 2) + max Cu 0 * Dt.βs m ^ (-u))) := by
    intro A₀ hA₀
    have hA₀' : weightedSup A₀ e D' ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D') :=
      (weightedSup_anti A₀ e hDD').trans (hA₀.trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (Lib.Gaussian.one_le_log hβ3) hDD')))
    obtain ⟨hm1, hm2⟩ := hCm Dt m hm.le 2 (by norm_num) e A₀ hA₀' Ω₀ P Z
      (scalarCov (Gseq K.params m)) hP hZ (fun f a => (hvar f a).trans (hD' _ hβ3))
    refine near_l2 (Dt.R m) e hdec A₀ Z hDD'
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hβ0.le _))
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0.le _)) hm1 (hm2.trans ?_) hfu
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), sq, ← Real.rpow_add hβ0]
    calc Cm * Dt.βs m ^ (-(2 * u) + ε₁) ≤ max Cm 0 * Dt.βs m ^ (-(2 * u) + ε₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
      _ = _ := by ring_nf
  have ha : ENNReal.ofReal (36 / Real.sqrt cΓ * (1 + Real.log (Dt.βs m)) ^ 8) ≤
      ENNReal.ofReal (36 / Real.sqrt cΓ * ((1 + 1 / (ε₁ / 16)) * Dt.βs m ^ (ε₁ / 16)) ^ 8) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [Real.log_nonneg hβ1]) (one_add_log_le_rpow hβ1 (by positivity)) 8) hc36)
  refine (core hβ1 (Dt.R m) e hdec hZ hT hcΓ hlow D hAA).trans (assemble ha (hmom A hA) (hmom A' hA')
    (far_l1 (Dt.R m) e A Z D hfar) (far_l1 (Dt.R m) e A' Z D hfar)
    (mul_nonneg hc36 (pow_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hβ0.le _)) _))
    (mul_nonneg hκ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hβ0.le _))
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0.le _))))
    (mul_nonneg hκ (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0.le _)))
    (arithU hβ1 hε₁ (le_max_right _ _) hc36 hκ) (le_of_eq (by ring)))

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Covariance.Stmt N ε K) →
    _root_.YMFlow.M2.Smoothing.Stmt N ε K := by
  intro N ε K hloc hK hF hC
  obtain ⟨cΓ, CF, hcΓ, hset⟩ := setup hK hF hC
  exact ⟨defined hset, lipschitz hloc hcΓ hset, lipschitzU hloc hcΓ hset⟩

end YMFlow.M2.Proofs.Smoothing
