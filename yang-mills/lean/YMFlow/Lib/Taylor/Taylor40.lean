module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Misc.Misc33
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Torus.Torus12

/-!
# YMFlow.Lib.Taylor.Taylor40

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Shift`
- `YMFlow.M3.Proofs.Ward.Inv3`
- `YMFlow.M3.Proofs.Spin.Bnd`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem theta_tgt (f : Link ℤ) : theta f = ((f.tgt 1 : ℝ) - midpt f 1) * midpt f 0 := by
  unfold theta YMFlow.Lib.Laplace.th1
  rw [midpt_zero, midpt_one]
  simp only [Link.tgt, Pi.add_apply, Int.cast_add, YMFlow.Lib.Torus.unit_apply']
  by_cases h1 : f.2 = 1
  · simp [h1]; ring
  · have h1' : ¬ (1 : Dir) = f.2 := fun h => h1 h.symm
    simp [h1, h1']

theorem midpt_linkInv (f : Link ℤ) (a : Dir) : midpt (YMFlow.Lib.Torus.flipLink f) a = -midpt f a := by
  simp only [midpt, ptR, YMFlow.Lib.Torus.flipLink, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_sub,
    Int.cast_neg, smul_eq_mul, YMFlow.Lib.Torus.unit_apply']
  simp only [Pi.single_apply]
  split_ifs <;> ring

theorem bx_linkInv (e e' : Link ℤ) (x : Pt ℤ) : bx (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') (-x) = bx e e' x := by
  unfold bx rho
  simp only [midpt_linkInv, Pi.neg_apply, Int.cast_neg]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Qd_invA (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) {v : Field ℤ (Lie N)} (hv : FinSupp v) :
    Qd W.toLocalTerms X t (YMFlow.Lib.Misc.invA v) = Qd W.toLocalTerms X t v := by
  unfold Qd
  congr 1
  funext s
  obtain ⟨S, hS⟩ := hv.smul s
  rw [← YMFlow.Lib.Misc.invA_smul, YMFlow.Lib.Misc.diff_invA W X t hS]

theorem tsum_D3_invA (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) {a b c' : Field ℤ (Lie N)}
    (ha : FinSupp a) (hb : FinSupp b) (hc : FinSupp c') :
    ∑' p, D3 W.toLocalTerms X t p (YMFlow.Lib.Misc.invA a) (YMFlow.Lib.Misc.invA b) (YMFlow.Lib.Misc.invA c') = ∑' p, D3 W.toLocalTerms X t p a b c' := by
  have h1 := tsum_D3_polar W.toLocalTerms X t ha.invA hb.invA hc.invA
  have h2 := tsum_D3_polar W.toLocalTerms X t ha hb hc
  simp only [← YMFlow.Lib.Misc.invA_add, ← YMFlow.Lib.Misc.invA_sub] at h1
  rw [Qd_invA W X t ((ha.add hb).add hc), Qd_invA W X t ((ha.add hb).sub hc), Qd_invA W X t ((ha.sub hb).add hc),
    Qd_invA W X t ((ha.sub hb).sub hc), ← h2] at h1
  linarith

/-- **The third derivatives are odd under the inversion.** -/
theorem transDerivW_linkInv (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (es : Fin 3 → Link ℤ)
    (Ys : Fin 3 → Lie N) :
    transDerivW W.toLocalTerms X t (fun m => YMFlow.Lib.Torus.flipLink (es m)) Ys = -transDerivW W.toLocalTerms X t es Ys := by
  rw [transDerivW_three, transDerivW_three]
  have h := tsum_D3_invA W X t (finSupp_atLink (es 0) (Ys 0)) (finSupp_atLink (es 1) (Ys 1))
    (finSupp_atLink (es 2) (Ys 2))
  simp only [YMFlow.Lib.Misc.invA_atLink] at h
  have hn : ∀ (e : Link ℤ) (Y : Lie N), atLink e (-Y) = -atLink e Y := fun e Y => by
    funext f; simp [atLink, Pi.single_apply]; split_ifs <;> simp
  simp only [hn, D3_neg_all, tsum_neg] at h
  linarith

/-- **`Φ'''_{ιi,ιj,ιk} = -Φ'''_{ijk}`** at every order in `t`, for a local action. -/
theorem phiVert_linkInv (W : LocalAction N c Cj) (X : Lie N) (is : Fin 3 → FLab N) (n : Fin 3) :
    phiVert W.toLocalTerms X (fun m => ((YMFlow.Lib.Torus.flipLink (is m).1, (is m).2) : FLab N)) n =
      -phiVert W.toLocalTerms X is n := by
  unfold phiVert
  rw [← YMFlow.Lib.Torus.taylorCoeff_fun_neg]
  congr 1
  funext t
  exact transDerivW_linkInv W X t (fun m => (is m).1) _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Dm_sg (X : Lie N) (t : ℝ) (f : Link ℤ) (x : Pt ℤ) :
    Dm X t f x = sg f x • YMFlow.Lib.SUChart.Ex X (((x 1 : ℝ) - midpt f 1) * midpt f 0 * t) := by
  unfold Dm sg
  by_cases ht : x = f.tgt
  · have hs : x ≠ f.1 := ht ▸ YMFlow.Lib.Torus.tgt_ne f
    rw [if_pos ht, if_pos ht, if_neg hs, if_neg hs, ht, ← theta_tgt]
    simp
  · by_cases hs : x = f.1
    · rw [if_neg ht, if_neg ht, if_pos hs, if_pos hs, hs, ← theta_src]
      simp
    · simp [ht, hs]

/-- The normal form of `Φ`. -/
theorem Phi_nf (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Phi W X t e e' = HH W X e e' t * YMFlow.Lib.SUChart.Ex X ((rho e e' + theta e' - theta e) * t) +
      ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), (sg e x * sg e' x) • YMFlow.Lib.SUChart.Ex X (bx e e' x * t) := by
  unfold Phi Ptt Kt DDt
  rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex, Matrix.mul_add, Matrix.mul_sum, Th_eq, Th_eq, YMFlow.Lib.SUChart.Ex_transpose]
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add, HH_commute W hX, Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add]
    congr 2
    unfold rho
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Dm_sg, Dm_sg]
    have h := Ex_smul_mul_smul_transpose X (sg e x) (sg e' x)
      ((1 / 2 : ℝ) * (midpt e' 0 + midpt e 0) * (midpt e 1 - midpt e' 1) * t)
      (((x 1 : ℝ) - midpt e 1) * midpt e 0 * t) (((x 1 : ℝ) - midpt e' 1) * midpt e' 0 * t)
    rw [h]
    congr 2
    unfold bx rho
    ring

theorem sum_pair_link (f : Link ℤ) (g : Pt ℤ → LieEnd N) :
    ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), g x = g f.1 + g f.tgt :=
  Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne f).symm

/-- **Translation covariance**: `Φ(t)(e+u,e'+u) = Φ(t)(e,e')`. -/
theorem Phi_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (u : Pt ℤ) (e e' : Link ℤ) :
    Phi W X t (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') = Phi W X t e e' := by
  rw [Phi_nf W hX, Phi_nf W hX, sum_pair_link, sum_pair_link, HH_shift W hX, YMFlow.Lib.SUChart.Ex_transpose, HH_commute W hX,
    Matrix.mul_assoc, Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add, ← YMFlow.Lib.SUChart.Ex_add, tgt_shL]
  show _ + ((sg (YMFlow.Lib.Misc.tl u e) (e.1 + u) * sg (YMFlow.Lib.Misc.tl u e') (e.1 + u)) • YMFlow.Lib.SUChart.Ex X (bx (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') (e.1 + u) * t) +
    _) = _
  rw [sg_shL, sg_shL, sg_shL, sg_shL, bx_shL, bx_shL]
  congr 3
  unfold rho
  simp only [midpt_shL, theta_shL]
  rw [midpt_one, midpt_one]
  split_ifs <;> ring

/-- **Inversion invariance**: `Φ(t)(ιe,ιe') = Φ(t)(e,e')`. -/
theorem Phi_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Phi W.toLocalTerms X t (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') = Phi W.toLocalTerms X t e e' := by
  have hH := HH_inv W hX t (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e')
  rw [YMFlow.Lib.Resolvent.linkInv_linkInv, YMFlow.Lib.Resolvent.linkInv_linkInv, YMFlow.Lib.Resolvent.psi_linkInv, YMFlow.Lib.Resolvent.psi_linkInv, YMFlow.Lib.SUChart.Ex_transpose] at hH
  rw [Phi_nf _ hX, Phi_nf _ hX, sum_pair_link, sum_pair_link, hH, HH_commute W.toLocalTerms hX,
    Matrix.mul_assoc, Matrix.mul_assoc, ← YMFlow.Lib.SUChart.Ex_add, ← YMFlow.Lib.SUChart.Ex_add, linkInv_tgt, linkInv_fst]
  rw [add_comm (_ • YMFlow.Lib.SUChart.Ex X (bx (YMFlow.Lib.Torus.flipLink e) (YMFlow.Lib.Torus.flipLink e') (-e.tgt) * t))]
  rw [sg_linkInv, sg_linkInv, sg_linkInv, sg_linkInv, bx_linkInv, bx_linkInv, neg_mul_neg, neg_mul_neg]
  congr 3
  unfold rho
  simp only [midpt_linkInv, theta, YMFlow.Lib.Resolvent.psi_linkInv]
  ring

theorem tcM_Phi (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {j : ℕ} (hj : j ≤ 2) :
    tcM j (fun t => Phi W X t e e') =
      ∑ l ∈ Finset.range (j + 1), tcM l (HH W X e e') * tcM (j - l) (fun t => YMFlow.Lib.SUChart.Ex X (aE e e' * t)) +
      ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), (sg e x * sg e' x) • tcM j (fun t => YMFlow.Lib.SUChart.Ex X (bx e e' x * t)) := by
  have hf : (fun t => Phi W X t e e') = fun t => HH W X e e' t * YMFlow.Lib.SUChart.Ex X (aE e e' * t) +
      ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), (sg e x * sg e' x) • YMFlow.Lib.SUChart.Ex X (bx e e' x * t) := by
    funext t; rw [Phi_nf W hX]; rfl
  have hs : ∀ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)),
      SmoothM fun t => (sg e x * sg e' x) • YMFlow.Lib.SUChart.Ex X (bx e e' x * t) :=
    fun x _ => SmoothM.smul contDiff_const (smoothM_Ex X _)
  rw [hf, tcM_add ((HH_smooth W hX e e').mul (smoothM_Ex X _)) (SmoothM.sum _ hs) hj,
    tcM_mul (HH_smooth W hX e e') (smoothM_Ex X _) hj, tcM_sum _ hs hj]
  congr 1
  exact Finset.sum_congr rfl fun x _ => tcM_smul_const _ (smoothM_Ex X _) hj

theorem mx_tcM_Phi_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {j : ℕ} (hj : j ≤ 2) :
    mx (tcM j (fun t => Phi W X t e e')) ≤ dom W e e' := by
  rw [tcM_Phi W hX e e' hj]
  have hm := mx_nonneg (1 : LieEnd N)
  have hK := KA_nonneg (N := N)
  refine (mx_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (mx_sum_le _ _).trans ?_
    have hterm : ∀ l ∈ Finset.range (j + 1), mx (tcM l (HH W X e e') * tcM (j - l) (fun t => YMFlow.Lib.SUChart.Ex X (aE e e' * t))) ≤
        (nC N * (nC N * hb W e e')) * (mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2) := by
      intro l hl
      have hl2 : l ≤ 2 := by rw [Finset.mem_range] at hl; omega
      refine (mx_mul_le _ _).trans (mul_le_mul (mx_tcM_HH_le W hX e e' hl2) ?_ (mx_nonneg _)
        (mul_nonneg nC_nonneg (mul_nonneg nC_nonneg (hb_nonneg W e e'))))
      exact (mx_tcM_Ex_le hX _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_one_add_sq (mul_nonneg (abs_nonneg _) hK) (by omega)) hm)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : j + 1 ≤ 3)
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg nC_nonneg
      (mul_nonneg nC_nonneg (hb_nonneg W e e'))) (mul_nonneg hm (sq_nonneg (1 + |aE e e'| * KA N))))) ?_
    ring
  · refine (mx_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [mx_smul]
    exact mul_le_mul_of_nonneg_left ((mx_tcM_Ex_le hX _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_one_add_sq (mul_nonneg (abs_nonneg _) hK) hj) hm)) (abs_nonneg _)

theorem abs_tcM_Phi_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {j : ℕ} (hj : j ≤ 2)
    (α β : LieIdx N) : |tcM j (fun t => Phi W X t e e') α β| ≤ dom W e e' :=
  (abs_le_mx _ α β).trans (mx_tcM_Phi_le W hX e e' hj)

end YMFlow.Lib.Taylor
