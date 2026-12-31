module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Taylor.Taylor34

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.StatG`
- `YMFlow.M3.Proofs.Spin.Bnd`
- `YMFlow.M3.Proofs.Ward.Inv3`
- `YMFlow.M3.Proofs.Spin.Inv`
- `YMFlow.M3.Proofs.Spin.Shift`
- `YMFlow.M3.Proofs.Spin.Tc`
- `YMFlow.M3.Proofs.Spin.TK`
- `YMFlow.M3.Proofs.Ward.Tay`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The stationary gauge identity at the order `0`** for a local action stationary at the flat field. -/
theorem stationaryGauge_zero (W : LocalTerms N c Cj) (X : Lie N)
    (hst : ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X 0) (expMul (s • atLink e Y) (magField X 0))) 0 0) :
    M3.StationaryGauge W X 0 := by
  intro φ₀ i j
  have hc : ∀ f g : Fin 3 → ℝ, coefProd ![f, g] 0 = f 0 * g 0 :=
    fun f g => (coefProd_two_explicit f g).1
  simp only [hc, phiVert_eq, YMFlow.Lib.Taylor.Kker_eq_Ward, Dker_eq, Dker0, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  rw [tsum_FLab_eq φ₀.1 _ fun k hk => by rw [dF_off X _ hk, mul_zero],
    tsum_FLab_eq φ₀.1 _ fun k hk => by rw [dF_off X _ hk, zero_mul],
    tsum_FLab_eq φ₀.1 _ fun k hk => by rw [dF_off X _ hk, mul_zero]]
  have h := stat_fun W X 0 hst φ₀.1 (lieBasis N φ₀.2) (dirOf i) (dirOf j)
  have hsym : ∀ e γ, kF W X (e, γ) j 0 = kF W X j (e, γ) 0 := by
    intro e γ
    unfold kF
    refine tsum_congr fun p => ?_
    exact dD_swap _ 0 _ _ [] (term_SmL W X 0 p _ _)
  try simp only [List.ofFn_zero, List.ofFn_succ, Matrix.cons_val_zero]
  have h' : (∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, phi3F W X i j (e, γ) 0 * dF X [] (e, γ) φ₀ 0) +
      (∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, kF W X i (e, γ) 0 * dF X [dirOf j] (e, γ) φ₀ 0) +
      (∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, dF X [dirOf i] (e, γ) φ₀ 0 * kF W X (e, γ) j 0) = 0 := by
    refine Eq.trans ?_ h
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [hsym]
    simp only [phi3F, kF, dF, dirOf, Gd]
    ring
  linarith [h']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_tcM_Hp_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ)
    (p : Pt ℤ × Finset (Link ℤ)) {l : ℕ} (hl : l ≤ 2) (γ δ : LieIdx N) :
    |tcM l (Hp W X e e' p) γ δ| ≤ hbf W e e' p := by
  show |taylorCoeff l (fun t => Hp W X e e' p t γ δ)| ≤ _
  unfold hbf
  split_ifs with h
  · unfold taylorCoeff
    exact (abs_div_factorial_le _ _).trans (abs_iteratedDeriv_Hp_le W hX e e' p γ δ hl 0)
  · have h0 : (fun t => Hp W X e e' p t γ δ) = fun _ => (0 : ℝ) := by
      funext t; rw [Hp_zero_right W X e h t]; rfl
    rw [h0, YMFlow.Lib.Misc.tc_const]
    simp

theorem abs_tcM_HH_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {l : ℕ} (hl : l ≤ 2)
    (γ δ : LieIdx N) : |tcM l (HH W X e e') γ δ| ≤ hb W e e' := by
  rw [tcM_HH W hX e e' hl, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (summable_hbf W e e').hasSum fun p => by
    rw [Real.norm_eq_abs]; exact abs_tcM_Hp_le W hX e e' p hl γ δ

theorem mx_tcM_HH_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {l : ℕ} (hl : l ≤ 2) :
    mx (tcM l (HH W X e e')) ≤ nC N * (nC N * hb W e e') := by
  unfold mx
  calc ∑ γ, ∑ δ, |tcM l (HH W X e e') γ δ| ≤ ∑ _γ : LieIdx N, ∑ _δ : LieIdx N, hb W e e' :=
        Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun δ _ => abs_tcM_HH_le W hX e e' hl γ δ
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nC]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Qd_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {v : Field ℤ (Lie N)} (hv : FinSupp v) :
    Qd W X t v = ∑' p, D3 W X t p v v v ∧ Summable fun p => D3 W X t p v v v := by
  obtain ⟨S, hS⟩ := hv
  obtain ⟨h1, h2⟩ := iteratedDeriv_diff_smul W X t hS (k := 3) (by norm_num) le_rfl
  simp only [← D3_diag] at h1 h2
  exact ⟨h1, h2⟩

theorem tsum_D3_polar (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {a b c' : Field ℤ (Lie N)}
    (ha : FinSupp a) (hb : FinSupp b) (hc : FinSupp c') :
    24 * ∑' p, D3 W X t p a b c' = Qd W X t (a + b + c') - Qd W X t (a + b - c') - Qd W X t (a - b + c') +
      Qd W X t (a - b - c') := by
  obtain ⟨q1, s1⟩ := Qd_eq W X t ((ha.add hb).add hc)
  obtain ⟨q2, s2⟩ := Qd_eq W X t ((ha.add hb).sub hc)
  obtain ⟨q3, s3⟩ := Qd_eq W X t ((ha.sub hb).add hc)
  obtain ⟨q4, s4⟩ := Qd_eq W X t ((ha.sub hb).sub hc)
  rw [q1, q2, q3, q4, ← tsum_mul_left, ← s1.tsum_sub s2, ← (s1.sub s2).tsum_sub s3,
    ← ((s1.sub s2).sub s3).tsum_add s4]
  exact tsum_congr fun p => D3_polar W X t p a b c'

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem adSU_atLink_inv (V : Field ℤ (SU N)) (e f : Link ℤ) (v : Lie N) :
    adSU (V (YMFlow.Lib.Torus.flipLink f))⁻¹ (atLink e v (YMFlow.Lib.Torus.flipLink f)) = atLink (YMFlow.Lib.Torus.flipLink e) (adSU (V e)⁻¹ v) f := by
  by_cases h : f = YMFlow.Lib.Torus.flipLink e
  · subst h
    simp [atLink, YMFlow.Lib.Resolvent.linkInv_linkInv]
  · have h' : YMFlow.Lib.Torus.flipLink f ≠ e := fun h'' => h (by rw [← h'', YMFlow.Lib.Resolvent.linkInv_linkInv])
    simp [atLink, h, h', YMFlow.Lib.SUChart.adSU_zero]

theorem invSym_pull_expMul (V : Field ℤ (SU N)) (s : ℝ) (e e' : Link ℤ) (v w : Lie N) :
    YMFlow.Lib.Resolvent.invSym.pull (expMul (s • z2 e e' v w) V) =
      expMul ((-s) • z2 (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') (adSU (V e)⁻¹ v) (adSU (V e')⁻¹ w)) (YMFlow.Lib.Resolvent.invSym.pull V) := by
  funext f
  show YMFlow.Lib.Resolvent.invSym.pull (expMul (s • z2 e e' v w) V) f = expSU (((-s) • z2 (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e')
    (adSU (V e)⁻¹ v) (adSU (V e')⁻¹ w)) f) * YMFlow.Lib.Resolvent.invSym.pull V f
  rw [YMFlow.Lib.Resolvent.invSym_pull, YMFlow.Lib.Resolvent.invSym_pull]
  show (expSU ((s • z2 e e' v w) (YMFlow.Lib.Torus.flipLink f)) * V (YMFlow.Lib.Torus.flipLink f))⁻¹ =
    expSU (((-s) • z2 (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') (adSU (V e)⁻¹ v) (adSU (V e')⁻¹ w)) f) * (V (YMFlow.Lib.Torus.flipLink f))⁻¹
  rw [mul_inv_rev, ← YMFlow.Lib.SUChart.expSU_neg, YMFlow.Lib.SUChart.mul_expSU]
  congr 2
  simp only [z2, Pi.smul_apply, Pi.add_apply, smul_add, neg_add, YMFlow.Lib.SUChart.adSU_add, YMFlow.Lib.SUChart.adSU_neg, YMFlow.Lib.SUChart.adSU_smul,
    adSU_atLink_inv, neg_smul]

theorem Q_inv (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (v w : Lie N) :
    Qf W.toLocalTerms X t e e' v w = Qf W.toLocalTerms X t (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e')
      (adSU (magField X t e)⁻¹ v) (adSU (magField X t e')⁻¹ w) := by
  unfold Qf
  rw [← iteratedDeriv_diff, ← iteratedDeriv_diff]
  let g : ℝ → ℝ := fun s' => W.toLocalTerms.diff (magField X t) (expMul (s' • z2 (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e')
    (adSU (magField X t e)⁻¹ v) (adSU (magField X t e')⁻¹ w)) (magField X t))
  have h : (fun s : ℝ => W.toLocalTerms.diff (magField X t) (expMul (s • z2 e e' v w) (magField X t))) =
      fun s => g (-s) := by
    funext s
    show _ = W.toLocalTerms.diff (magField X t) (expMul ((-s) • z2 (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e')
      (adSU (magField X t e)⁻¹ v) (adSU (magField X t e')⁻¹ w)) (magField X t))
    rw [← W.symm YMFlow.Lib.Resolvent.invSym _ _ (finDiff_z2 (magField X t) s e e' v w), invSym_pull_expMul, YMFlow.Lib.Resolvent.pull_magField]
  rw [h]
  exact iteratedDeriv_two_neg g

theorem B_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) (x y : Lie N) :
    ∑' p, hess2 (YMFlow.Lib.Series.fT W.toLocalTerms p) (magField X t) (atLink e x) (atLink e' y) =
      ∑' p, hess2 (YMFlow.Lib.Series.fT W.toLocalTerms p) (magField X t) (atLink (YMFlow.Lib.Torus.flipLink e) (adSU (magField X t e)⁻¹ x))
        (atLink (YMFlow.Lib.Torus.flipLink e') (adSU (magField X t e')⁻¹ y)) := by
  have h1 := polar W.toLocalTerms hX t e e' x y
  have h2 := polar W.toLocalTerms hX t (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') (adSU (magField X t e)⁻¹ x)
    (adSU (magField X t e')⁻¹ y)
  rw [Q_inv W X t e e' x y, Q_inv W X t e e' x 0, Q_inv W X t e e' 0 y, YMFlow.Lib.SUChart.adSU_zero, YMFlow.Lib.SUChart.adSU_zero] at h1
  linarith

/-- **Inversion symmetry of `H(t)`**. -/
theorem HH_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    HH W.toLocalTerms X e e' t = (YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 e))).transpose *
      HH W.toLocalTerms X (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') t * YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 e')) := by
  ext γ δ
  have hA : ∀ f : Link ℤ, ∀ x : Lie N, adSU (magField X t f)⁻¹ x = matAct (YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 f))) x := by
    intro f x
    rw [YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.adSU_expSU_eq]
  have h := B_inv W hX t e e' (lieBasis N γ) (lieBasis N δ)
  rw [hA, hA] at h
  simp only [hess2_mat (hT_dep W.toLocalTerms _) (hT_smooth W.toLocalTerms _)] at h
  have h3 := tsum_sandwich_apply (fun p => Hp W.toLocalTerms X (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') p t)
    (summable_Hp W.toLocalTerms hX _ _ t) (YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 e))) (YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 e'))) γ δ
  exact h.trans h3

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem linkInv_fst (f : Link ℤ) : (YMFlow.Lib.Torus.flipLink f).1 = -f.tgt := by
  simp only [YMFlow.Lib.Torus.flipLink, Link.tgt]
  abel

theorem linkInv_tgt (f : Link ℤ) : (YMFlow.Lib.Torus.flipLink f).tgt = -f.1 := by
  simp only [YMFlow.Lib.Torus.flipLink, Link.tgt]
  abel

theorem sg_linkInv (f : Link ℤ) (x : Pt ℤ) : sg (YMFlow.Lib.Torus.flipLink f) (-x) = -sg f x := by
  unfold sg
  rw [linkInv_tgt, linkInv_fst]
  simp only [neg_inj]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.FinSupp

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem invA {v : Field ℤ (Lie N)} (hv : FinSupp v) : FinSupp (YMFlow.Lib.Misc.invA v) := by
  obtain ⟨S, hS⟩ := hv
  refine ⟨S.image YMFlow.Lib.Torus.flipLink, fun e he => ?_⟩
  have : YMFlow.Lib.Torus.flipLink e ∉ S := fun h => he (Finset.mem_image.2 ⟨YMFlow.Lib.Torus.flipLink e, h, YMFlow.Lib.Resolvent.linkInv_linkInv e⟩)
  simp [YMFlow.Lib.Misc.invA, hS _ this]

end YMFlow.Lib.Taylor.FinSupp

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open YMFlow
variable {N : ℕ}

theorem tcM_add {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) {j : ℕ} (hj : j ≤ 2) :
    tcM j (fun t => F t + G t) = tcM j F + tcM j G := by
  ext α β
  simp only [tcM, Matrix.add_apply]
  exact YMFlow.Lib.Torus.taylorCoeff_fun_add (hF.at hj α β) (hG.at hj α β)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem P_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : Fin 3) (e e' : Link ℤ) :
    (Kker W X + (Dker0 X).mul (Dker0 X).adj) n e e' = tcM n (fun t => Ptt W X t e e') := by
  show Kker W X n e e' + (Dker0 X).mul (Dker0 X).adj n e e' = _
  rw [Kker_eq W hX, DD_mul]
  exact (tcM_add (smoothM_Kt W hX e e') (smoothM_DDt X e e') (by omega)).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem tay_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    tay (fun t => f t + g t) = fun n => tay f n + tay g n :=
  funext fun n => YMFlow.Lib.Torus.taylorCoeff_fun_add (hf.of_le (by exact_mod_cast (show (n : ℕ) ≤ 2 by omega)))
    (hg.of_le (by exact_mod_cast (show (n : ℕ) ≤ 2 by omega)))

end YMFlow.Lib.Taylor
