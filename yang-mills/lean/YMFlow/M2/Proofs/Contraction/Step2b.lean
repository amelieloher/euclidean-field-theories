module

public import YMFlow.M2.Proofs.Contraction.Step2
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Series.Series03

/-!
# t.contraction, Step 2, the bounds (10:370-382)

`|λ_m| ≤ Cβ_m^{-u-1/2+ε}` and `‖F_{m+1} − J_m^*F_m‖_{e,4} ≤ Cβ_m^{-u-1/2+ε}` (`step2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The coefficient function `(β'/β)F_{m+1} − J_m^*F_m + λ_mK_{m+1}⟨·,·⟩`. -/
@[expose] def tcoef (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) : ℝ :=
  βm1 / βm * hessF R1 es Xs - formPullK (Jseq p m) (hessF R0) es Xs + lam * kcoef (Kseq p (m + 1)) es Xs

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- `|1 − β_{m+1}/β_m| β_{m+1}^{-u+ε} ≤ Cβ_m^{-u-1/2+ε}`. -/
theorem ratio_le (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m < Dt.M) (ε₁ : ℝ) :
    |1 - Dt.βs (m + 1) / Dt.βs m| * Dt.βs (m + 1) ^ (-u + ε₁) ≤
      Lib.Laplace.kb_ThirdStep K * max 1 (Lib.Laplace.Kβ K ^ (-(-u + ε₁))) * Dt.βs m ^ (-(u + 1 / 2) + ε₁) := by
  have h3 := Dt.hyp.three_le m hm.le
  have h3' := Dt.hyp.three_le (m + 1) hm
  have hβ0 : 0 < Dt.βs m := by linarith
  have h1 : |1 - Dt.βs (m + 1) / Dt.βs m| ≤ Lib.Laplace.kb_ThirdStep K * Dt.βs m ^ (-1 : ℝ) := by
    have e : 1 - Dt.βs (m + 1) / Dt.βs m = (Dt.βs m - Dt.βs (m + 1)) / Dt.βs m := by field_simp
    rw [e, abs_div, abs_of_pos hβ0, abs_of_nonneg (by linarith [Lib.Laplace.beta_succ_le Dt hm]),
      Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [Lib.Laplace.beta_le_add_ThirdStep Dt hm]) (by positivity)
  have hkb := Lib.Laplace.kb_nonneg (K := K)
  calc |1 - Dt.βs (m + 1) / Dt.βs m| * Dt.βs (m + 1) ^ (-u + ε₁)
      ≤ (Lib.Laplace.kb_ThirdStep K * Dt.βs m ^ (-1 : ℝ)) * (max 1 (Lib.Laplace.Kβ K ^ (-(-u + ε₁))) * Dt.βs m ^ (-u + ε₁)) :=
        mul_le_mul h1 (Lib.Laplace.beta_rpow_cmp Dt hm _).2 (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = Lib.Laplace.kb_ThirdStep K * max 1 (Lib.Laplace.Kβ K ^ (-(-u + ε₁))) * (Dt.βs m ^ (-1 : ℝ) * Dt.βs m ^ (-u + ε₁)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hβ0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

section

variable (h3 : _root_.YMFlow.M2.ThirdOrder.Stmt N ε K)
  (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) (hS : ScalingAll.PartII4 N K.params)
  (hKm : _root_.YMFlow.M2.KmAll.Stmt N ε K) (hPb : _root_.YMFlow.M2.Pullback.Stmt N ε K)
  (hO : _root_.YMFlow.M2.Orbit.Stmt N) (hC : _root_.YMFlow.Covariance.Stmt N ε K)
  (hU : _root_.YMFlow.Uniform.Stmt N ε K)

include h3 hloc hS hKm hPb hO hC hU

/-- The row norm of `tcoef` is of order `u + 1/2`. -/
theorem tcoef_row (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M, ∀ e : Link ℤ,
      coefRowNorm (l' := 1) (tcoef K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1))) e 4 ≤
        ENNReal.ofReal (s * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨CF, hset⟩ := Lib.Misc.setup hU hC
  obtain ⟨c, CU, hc, hCU, hJ, hJ0⟩ := Lib.Resolvent.unif hU
  obtain ⟨Cg, hCg0, hCg⟩ := step1 h3 hloc hset u cdec Cdec C2 C3 (by norm_num : (1 : ℝ) ≤ 4) hε
  obtain ⟨Cp, hCp0, hCp⟩ := pull_le_sup hPb (by norm_num : (0 : ℝ) ≤ 4) hc hCU.le hJ hJ0
  obtain ⟨CS, -, hpull⟩ := pull_ok hS
  obtain ⟨-, -, cK, ν, CK, -, -, -, -, hB, -⟩ := hKm
  refine ⟨max (C3 4 ε₁) 0 + Cp * Cg, by positivity, fun Dt m hm e => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  have hpow : 0 ≤ Dt.βs m ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg (by linarith) _
  obtain ⟨hQ, hfin, -⟩ := hess_ok hO Dt hm.le
  have hA := (hpull 1 _ (Lib.Misc.jseq_mem K.params m) _ hQ hfin).1
  have hsymm : (Kseq K.params (m + 1)).IsSymm := (hB (m + 1) 0).1.2.1.isSymm
  have hdom := (Dt.hyp.onestep_dom 1 le_rfl m hm 0 (zero_small hβ3 1)).1 1 (by norm_num)
  have h1 := Lib.Gaussian.coefRowNorm_le_add (l' := 1) (a1 := 1) (a2 := 1)
    (d := tcoef K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)))
    (d1 := fun es Xs => onestepDeriv K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) 0 es Xs)
    (d2 := Lib.OneStep.pullC (Jseq K.params m) fun es Xs =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK 0 es Xs - (Dt.R m).deriv 0 es Xs) e 4
    fun es as => by
      rw [one_mul, one_mul]
      unfold tcoef
      rw [basis_id K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) hsymm hA _ as (hdom _ _).2.2.2]
      exact enorm_add_le _ _
  rw [one_mul, one_mul] at h1
  refine h1.trans ?_
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · refine (row_onestep_le K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) 4 (zero_small hβ3 4) e).trans
      ((Dt.hyp.onestep 4 (by norm_num) ε₁ hε m hm).trans ?_)
    exact ofReal_pow_mono (by linarith) (le_max_left _ _) (le_max_right _ _) le_rfl
  · refine (hCp m _ e).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul hCp0]
    exact mul_le_mul_right (iSup_le fun f => hCg Dt m hm.le f) _

/-- **Step 2.** -/
theorem step2 (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      |Dt.lam m| ≤ C * Dt.βs m ^ (-(u + 1 / 2) + ε₁) ∧ ∀ e : Link ℤ,
        (hessF (Dt.R (m + 1)) - formPullK (Jseq K.params m) (hessF (Dt.R m))).rowNorm e 4 ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨s, hs0, hs⟩ := tcoef_row h3 hloc hS hKm hPb hO hC hU u cdec Cdec C2 C3 hε
  obtain ⟨CS, -, hpull⟩ := pull_ok hS
  obtain ⟨-, -, cK, ν, CK, -, -, hν, hCK, hB, -⟩ := hKm
  have hkb := Lib.Laplace.kb_nonneg (K := K)
  set KB := (Lib.Series.bigB (3 * ν) CK 4).toReal
  set T := max (C2 4 ε₁) 0 * (Lib.Laplace.kb_ThirdStep K * max 1 (Lib.Laplace.Kβ K ^ (-(-u + ε₁))))
  have hT : 0 ≤ T := by positivity
  have hKB : 0 ≤ KB := ENNReal.toReal_nonneg
  refine ⟨4 * s + 4 * s * KB + T, by positivity, fun Dt m hm => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  set q := Dt.βs m ^ (-(u + 1 / 2) + ε₁)
  have hq : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  obtain ⟨hQ, hfin, hM0⟩ := hess_ok hO Dt hm.le
  obtain ⟨-, -, hM1⟩ := hess_ok hO Dt (Nat.succ_le_of_lt hm)
  have hMp := ((hpull 1 _ (Lib.Misc.jseq_mem K.params m) _ hQ hfin).2.2.2 hM0).1
  have hbody := (hB (m + 1) 0).1
  have hlam : |Dt.lam m| ≤ 4 * (s * q) :=
    lam_le K.two_le_N hM1 hMp hbody.2.2.2.2.2.2.1 (Dt.βs (m + 1) / Dt.βs m) (Dt.lam m)
      (fun _ _ => rfl) (by positivity) (hs Dt m hm (0, 1))
  refine ⟨hlam.trans ?_, fun e => ?_⟩
  · have : 0 ≤ (4 * s * KB + T) * q := by positivity
    linarith
  have hK := kcoef_row (N := N) (by positivity : 0 < 3 * ν) hCK.le hbody.2.2.1 e
  rw [← ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top (by positivity : 0 < 3 * ν) CK 4)] at hK
  have h1 := Lib.Gaussian.coefRowNorm_le_add3 (l' := 1) (a1 := 1) (a2 := ENNReal.ofReal |Dt.lam m|)
    (a3 := ENNReal.ofReal |1 - Dt.βs (m + 1) / Dt.βs m|)
    (d := fun es Xs => (hessF (Dt.R (m + 1)) - formPullK (Jseq K.params m) (hessF (Dt.R m))) es Xs)
    (d1 := tcoef K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1))) (d2 := kcoef (Kseq K.params (m + 1)))
    (d3 := fun es Xs => hessF (Dt.R (m + 1)) es Xs) e 4 fun es as => by
      rw [one_mul, ← Real.enorm_eq_ofReal_abs, ← Real.enorm_eq_ofReal_abs, ← enorm_mul, ← enorm_mul]
      have e1 : (hessF (Dt.R (m + 1)) - formPullK (Jseq K.params m) (hessF (Dt.R m))) (Fin.cons e es)
          (Lib.Gaussian.bas as) = tcoef K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) (Fin.cons e es) (Lib.Gaussian.bas as) -
            Dt.lam m * kcoef (Kseq K.params (m + 1)) (Fin.cons e es) (Lib.Gaussian.bas as) +
            (1 - Dt.βs (m + 1) / Dt.βs m) * hessF (Dt.R (m + 1)) (Fin.cons e es) (Lib.Gaussian.bas as) := by
        unfold tcoef
        rw [Pi.sub_apply, sub_apply]
        ring
      rw [e1]
      exact (enorm_add_le _ _).trans (add_le_add enorm_sub_le le_rfl)
  rw [rowNorm_eq]
  refine h1.trans ?_
  have h4 := hess_row_le Dt (Nat.succ_le_of_lt hm) hε e
  rw [rowNorm_eq] at h4
  have hpos' : 0 ≤ Dt.βs (m + 1) ^ (-u + ε₁) :=
    Real.rpow_nonneg (by linarith [Dt.hyp.three_le (m + 1) hm]) _
  calc _ ≤ 1 * ENNReal.ofReal (s * q) + ENNReal.ofReal (4 * (s * q)) * ENNReal.ofReal KB +
        ENNReal.ofReal |1 - Dt.βs (m + 1) / Dt.βs m| *
          ENNReal.ofReal (max (C2 4 ε₁) 0 * Dt.βs (m + 1) ^ (-u + ε₁)) := by
        refine add_le_add (add_le_add (mul_le_mul_right (hs Dt m hm e) _)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hlam) hK)) (mul_le_mul_right (h4.trans ?_) _)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos')
    _ = ENNReal.ofReal (s * q + 4 * (s * q) * KB + |1 - Dt.βs (m + 1) / Dt.βs m| *
          (max (C2 4 ε₁) 0 * Dt.βs (m + 1) ^ (-u + ε₁))) := by
        rw [one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := mul_le_mul_of_nonneg_left (ratio_le Dt hm ε₁) (le_max_right (C2 4 ε₁) 0)
        have h6 : 0 ≤ s * q := by positivity
        have h7 : |1 - Dt.βs (m + 1) / Dt.βs m| * (max (C2 4 ε₁) 0 * Dt.βs (m + 1) ^ (-u + ε₁)) ≤
            T * q := by
          refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
          · ring
          · simp only [T, q]; ring
        have h8 : (4 * s + 4 * s * KB + T) * q = 4 * (s * q) + 4 * (s * q) * KB + T * q := by ring
        rw [h8]
        linarith

end

end YMFlow.M2.Proofs.Contraction
