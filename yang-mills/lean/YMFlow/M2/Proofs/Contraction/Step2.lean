module

public import YMFlow.M2.Proofs.Contraction.Step1
public import YMFlow.M2.Proofs.Contraction.Hess
public import YMFlow.M2.Proofs.Contraction.FormNorm
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Laplace.Laplace07
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series06
import YMFlow.Lib.Series.Series07

/-!
# t.contraction, Step 2 (10:370-382): `λ_m` and `F_{m+1} − J_m^*F_m` are of order `u + 1/2`

On the basis tuples `(β'/β)F_{m+1} − J_m^*F_m + λ_mK_{m+1}⟨·,·⟩` is the second derivative of (e.onestep) at
`B = 0` plus `J_m^*(E[D²𝓡_m(Z_m)] − F_m)` (`basis_id`), so its row norm is of order `u + 1/2`. Its scalar
kernel has the Maxwell coefficient `λ_m`, which is bounded by the row norm (`maxwell_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## The forms `F_m` -/

theorem hess_row {β : ℝ} (R : WeaklyLocal N β) (e : Link ℤ) (D : ℝ) :
    (hessF R).rowNorm e D = wlRowNorm R 1 0 e D := Lib.OneStep.rowNorm_formOf _ e D

theorem wlRow_le_normD {β : ℝ} (R : WeaklyLocal N β) {D : ℝ} {l' : ℕ} (hl : l' < 3)
    {A : Field ℤ (Lie N)} (hA : ∀ f, ‖A f‖ ≤ Real.log β ^ D) (e : Link ℤ) :
    wlRowNorm R l' A e D ≤ R.normD D := by
  unfold WeaklyLocal.normD normDOf
  exact le_iSup₂_of_le l' (Finset.mem_range.2 hl) (le_iSup₂_of_le A hA (le_iSup_of_le e le_rfl))

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

theorem zero_small {β : ℝ} (hβ : 3 ≤ β) (D : ℝ) : ∀ f : Link ℤ, ‖(0 : Field ℤ (Lie N)) f‖ ≤ Real.log β ^ D :=
  fun f => by
    rw [Pi.zero_apply, norm_zero]
    exact Real.rpow_nonneg (by linarith [Lib.Gaussian.one_le_log hβ]) _

theorem hess_row_le (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m ≤ Dt.M) {ε₁ : ℝ}
    (hε : 0 < ε₁) (e : Link ℤ) :
    (hessF (Dt.R m)).rowNorm e 4 ≤ ENNReal.ofReal (C2 4 ε₁ * Dt.βs m ^ (-u + ε₁)) := by
  rw [hess_row]
  exact (wlRow_le_normD _ (by norm_num) (zero_small (Dt.hyp.three_le m hm) 4) e).trans
    (Dt.hyp.norm 4 (by norm_num) ε₁ hε m hm)

/-- The form `F_m` satisfies the assumptions of l.quadratic and has the Maxwell coefficient `0`. -/
theorem hess_ok (hO : _root_.YMFlow.M2.Orbit.Stmt N) (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ}
    (hm : m ≤ Dt.M) : Q2 (hessF (Dt.R m)) ∧ QuadForm.formNorm4 (hessF (Dt.R m)) ≠ ⊤ ∧
      (QuadForm.formKern (hessF (Dt.R m))).HasMaxwell 0 := by
  have hdec := Dt.hyp.decay m hm
  refine ⟨q2_hess _ hdec K.two_le_N (Dt.hyp.three_le m hm) hO (Dt.hyp.first m hm), ?_, ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (formNorm4_le _ (hess_row_le Dt hm one_pos))
  · rw [formKern_hess _ hdec]
    exact Dt.hyp.maxwell m hm

/-- l.scaling (ii) under `‖F‖_(4) < ∞`. -/
theorem pull_ok {p : BlockParams} (hS : ScalingAll.PartII4 N p) : ∃ C : ℝ, 0 < C ∧
    ∀ (j : ℕ) (J : Kern), J ∈ ScalingAll.JFam p j → ∀ F : Form N 2, Q2 F →
      QuadForm.formNorm4 F ≠ ⊤ →
      ScalingAll.AbsConv J F ∧ Q2 (formPullK J F) ∧ QuadForm.formNorm4 (formPullK J F) ≠ ⊤ ∧
      ((QuadForm.formKern F).HasMaxwell 0 → (QuadForm.formKern (formPullK J F)).HasMaxwell 0 ∧
        ∀ k : Dir → ℝ, mnorm ((QuadForm.formKern (formPullK J F)).symbolK k) ≤
          C * ((p.b : ℝ)⁻¹) ^ (2 * j) * kEuc k ^ 4 * (QuadForm.formNorm4 F).toReal) := by
  obtain ⟨C, hC, h⟩ := hS
  refine ⟨C, hC, fun j J hJ F hF hfin => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h j J hJ F hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2 hfin
  exact ⟨h1, ⟨h2, h3, h4, h5, h6⟩, h7, fun hM => ⟨h8 0 hM, h9 hM⟩⟩

/-! ## The identity on the basis tuples -/

/-- The quadratic form `K⟨·,·⟩` as a coefficient function. -/
@[expose] def kcoef (Kk : Kern) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) : ℝ :=
  Kk (es 0) (es 1) * inner ℝ (Xs 0) (Xs 1)

theorem pull_hess_bas {β : ℝ} (R : WeaklyLocal N β) {J : Kern} (hA : ScalingAll.AbsConv J (hessF R))
    (es : Fin 2 → Link ℤ) (as : Fin 2 → LieIdx N) :
    formPullK J (hessF R) es (Lib.Gaussian.bas as) = Lib.OneStep.pullC J (fun es Xs => R.deriv 0 es Xs) es (Lib.Gaussian.bas as) ∧
      Summable fun e' : Fin 2 → Link ℤ => (∏ s, J (e' s) (es s)) * R.deriv 0 e' (Lib.Gaussian.bas as) := by
  have hs : Summable fun fs : Fin 2 → Link ℤ => (∏ s, J (fs s) (es s)) • Lib.OneStep.formOf
      (fun es Xs => R.deriv 0 es Xs) fs := Lib.Series.summable_pull hA es
  refine ⟨Lib.OneStep.formPullK_bas J _ es hs as, ?_⟩
  refine (ContinuousMultilinearMap.hasSum_eval hs.hasSum (Lib.Gaussian.bas as)).summable.congr fun fs => ?_
  rw [smul_apply, smul_eq_mul, Lib.OneStep.formOf_bas]

/-- The second derivative of (e.onestep) at `B = 0`. -/
theorem basis_id (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (hsymm : (Kseq p (m + 1)).IsSymm)
    (hA : ScalingAll.AbsConv (Jseq p m) (hessF R0)) (es : Fin 2 → Link ℤ) (as : Fin 2 → LieIdx N)
    (hG : GaussDerivSummable R0 (Gseq p m) (Jseq p m) 0 es (Lib.Gaussian.bas as)) :
    βm1 / βm * hessF R1 es (Lib.Gaussian.bas as) - formPullK (Jseq p m) (hessF R0) es (Lib.Gaussian.bas as) +
        lam * kcoef (Kseq p (m + 1)) es (Lib.Gaussian.bas as) =
      onestepDeriv p m lam R0 R1 0 es (Lib.Gaussian.bas as) + Lib.OneStep.pullC (Jseq p m) (fun es Xs =>
        R0.gaussDeriv (Gseq p m) Kern.idK 0 es Xs - R0.deriv 0 es Xs) es (Lib.Gaussian.bas as) := by
  obtain ⟨h1, h2⟩ := pull_hess_bas R0 hA es as
  have h0 : (Jseq p m).act (0 : Field ℤ (Lie N)) = 0 := by funext f; simp [Kern.act]
  have h3 := gaussDeriv_eq_pullC R0 hG
  have h4 := summable_pullC_gauss R0 hG
  rw [h0] at h3 h4
  have h5 : Lib.OneStep.pullC (Jseq p m) (fun es Xs => R0.gaussDeriv (Gseq p m) Kern.idK 0 es Xs -
      R0.deriv 0 es Xs) es (Lib.Gaussian.bas as) = Lib.OneStep.pullC (Jseq p m) (fun es Xs =>
        R0.gaussDeriv (Gseq p m) Kern.idK 0 es Xs) es (Lib.Gaussian.bas as) -
        Lib.OneStep.pullC (Jseq p m) (fun es Xs => R0.deriv 0 es Xs) es (Lib.Gaussian.bas as) := by
    unfold Lib.OneStep.pullC
    rw [← h4.tsum_sub h2]
    exact tsum_congr fun e' => by ring
  have h6 : hessF R1 es (Lib.Gaussian.bas as) = R1.deriv 0 es (Lib.Gaussian.bas as) := Lib.OneStep.formOf_bas _ es as
  have h7 : (βm1 / βm) ^ (((2 : ℕ) : ℝ) / 2) = βm1 / βm := by norm_num
  have h8 : quadDeriv (Kseq p (m + 1)) (0 : Field ℤ (Lie N)) 2 es (Lib.Gaussian.bas as) =
      2 * kcoef (Kseq p (m + 1)) es (Lib.Gaussian.bas as) := by
    show (Kseq p (m + 1) (es 0) (es 1) + Kseq p (m + 1) (es 1) (es 0)) * _ = _
    rw [hsymm (es 1) (es 0)]
    unfold kcoef; ring
  unfold onestepDeriv
  rw [h5, h3, h1, h6, h7, h8, smul_zero]
  ring

theorem row_onestep_le (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (lam : ℝ) (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (D : ℝ) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log βm ^ D)
    (e : Link ℤ) :
    coefRowNorm (l' := 1) (fun es Xs => onestepDeriv p m lam R0 R1 A es Xs) e D ≤
      onestepNorm p m lam R0 R1 D := by
  unfold onestepNorm normDOf
  refine le_iSup₂_of_le 1 (by simp) (le_iSup₂_of_le A hA (le_iSup_of_le e ?_))
  exact le_rfl

/-- The row norm of `K⟨·,·⟩`. -/
theorem kcoef_row {Kk : Kern} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hK : ∀ e e' : Link ℤ, |Kk e e'| ≤ C * Real.exp (-(c * (ldist e e' : ℝ)))) (e : Link ℤ) :
    coefRowNorm (l' := 1) (kcoef (N := N) Kk) e 4 ≤ Lib.Series.bigB c C 4 := by
  have h1 : ∀ x : Pt ℤ, coarseZ 1 x = x := fun x => by funext i; simp [coarseZ]
  refine le_trans ?_ (Lib.Series.row_le (J := Kk) (b := 1) (D := 4) le_rfl hc hC
    (fun e e' => by rw [h1]; exact hK e e') e)
  rw [coefRowNorm_two]
  refine ENNReal.tsum_le_tsum fun e' => ?_
  rw [h1, mul_comm |Kk e e'|, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))) ?_
  · show (1 : ℝ) + (pdist e.1 e'.1 : ℝ) ≤ 1 + 2 * (pdist e.1 e'.1 : ℝ)
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (pdist e.1 e'.1 : ℝ))]
  · rw [Lib.Gaussian.coordDerivMax_eq]
    refine iSup_le fun as => ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    show |Kk e e' * inner ℝ (lieBasis N (as 0)) (lieBasis N (as 1))| ≤ _
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
    rw [Lib.SUChart.norm_lieBasis, Lib.SUChart.norm_lieBasis, one_mul]

/-! ## The scalar kernel and `λ_m` -/

theorem scalarPart_kcoef (hN : 2 ≤ N) (Kk : Kern) :
    scalarPart (fun e e' X Y => kcoef (N := N) Kk ![e, e'] ![X, Y]) = Kk := by
  funext e e'
  unfold scalarPart kcoef
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq,
    (stdOrthonormalBasis ℝ (Lie N)).orthonormal.1, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Lib.Resolvent.finrank_Lie_ne_zero hN), one_mul]

/-- The Maxwell coefficient of `rF₁ − F₀ + λK⟨·,·⟩` is `λ`, so `|λ|` is at most `4` times the row norm. -/
theorem lam_le (hN : 2 ≤ N) {F1 F0 : Form N 2} {Kk : Kern} (h1 : (QuadForm.formKern F1).HasMaxwell 0)
    (h0 : (QuadForm.formKern F0).HasMaxwell 0) (hK : Kk.HasMaxwell 1) (r lam : ℝ)
    {d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ}
    (hd : ∀ es as, d es (Lib.Gaussian.bas as) = r * F1 es (Lib.Gaussian.bas as) - F0 es (Lib.Gaussian.bas as) + lam * kcoef Kk es (Lib.Gaussian.bas as))
    {S : ℝ} (hS0 : 0 ≤ S) (hS : coefRowNorm (l' := 1) d (0, 1) 4 ≤ ENNReal.ofReal S) :
    |lam| ≤ 4 * S := by
  have hker : scalarPart (fun e e' X Y => d ![e, e'] ![X, Y]) =
      r • QuadForm.formKern F1 + ((-1 : ℝ) • QuadForm.formKern F0 + lam • Kk) := by
    conv_rhs => rw [← scalarPart_kcoef hN Kk]
    funext e e'
    simp only [QuadForm.formKern, scalarPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : ∀ a, d ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] =
        r * F1 ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] -
        F0 ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] +
        lam * kcoef Kk ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] :=
      fun a => by
        have h3 : (![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] :
            Fin 2 → Lie N) = Lib.Gaussian.bas (fun _ => a) := by
          funext i; fin_cases i <;> rfl
        rw [h3]; exact hd _ _
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hM := Lib.Laplace.hasMaxwell_add (Lib.Laplace.hasMaxwell_smul r h1) (Lib.Laplace.hasMaxwell_add (Lib.Laplace.hasMaxwell_smul (-1) h0)
    (Lib.Laplace.hasMaxwell_smul lam hK))
  rw [← hker] at hM
  have := maxwell_le hM hS0 ((scalar_row_le d hN _).trans hS)
  simpa using this

end YMFlow.M2.Proofs.Contraction
