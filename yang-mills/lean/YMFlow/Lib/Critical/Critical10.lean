module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Critical.Critical04
public import YMFlow.Lib.Critical.Critical08
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor37
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Ward.Ward05

/-!
# YMFlow.Lib.Critical.Critical10

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Kc`
- `YMFlow.M3.Proofs.PolyGen.Pair`
- `YMFlow.M3.Proofs.PolyGen.Gen`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Kker_split (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : Kker W X = PPk W X - DDk X := by
  funext n e e''
  rw [YMFlow.Lib.Taylor.Kker_eq W hX, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  simp only [Kt_eq]
  exact YMFlow.Lib.Taylor.tcM_sub' (smoothM_PPt W hX e e'') (YMFlow.Lib.Taylor.smoothM_DDt X e'' e).transpose (by omega)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem midpt_inv (e : Link ℤ) : midpt (-e.1 - unit e.2, e.2) = -midpt e := by
  funext a; exact YMFlow.Lib.Taylor.midpt_linkInv e a

theorem Dm_tgt (X : Lie N) (t : ℝ) (e : Link ℤ) : YMFlow.Lib.Taylor.Dm X t e e.tgt = YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.theta e * t) := by
  simp [YMFlow.Lib.Taylor.Dm, YMFlow.Lib.Torus.tgt_ne e]

theorem Dm_src (X : Lie N) (t : ℝ) (e : Link ℤ) : YMFlow.Lib.Taylor.Dm X t e e.1 = -YMFlow.Lib.SUChart.Ex X (-YMFlow.Lib.Taylor.theta e * t) := by
  simp [YMFlow.Lib.Taylor.Dm, (YMFlow.Lib.Torus.tgt_ne e).symm, neg_mul]

theorem UG_eq (X : Lie N) (t : ℝ) (e e' : Link ℤ) :
    Upsilon X t (midpt e') (midpt e) * Gt X t e e' =
      -(-EP X (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (-YMFlow.Lib.Taylor.theta e + rr e.1 e')) (pp e.1 e') (qq e.1 e') t +
        EP X (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + (YMFlow.Lib.Taylor.theta e + rr e.tgt e')) (pp e.tgt e') (qq e.tgt e') t) -
      (-EP X (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + -(-YMFlow.Lib.Taylor.theta e' + rr e'.1 e)) (-pp e'.1 e) (qq e'.1 e) t +
        EP X (YMFlow.Lib.Misc.kU (midpt e') (midpt e) + -(YMFlow.Lib.Taylor.theta e' + rr e'.tgt e)) (-pp e'.tgt e) (qq e'.tgt e) t) := by
  unfold Gt
  rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e).symm, Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e').symm, ← Matrix.transpose_mul,
    ← Matrix.transpose_mul, Dm_src, Dm_tgt, Dm_src, Dm_tgt, Mt_eq, Mt_eq, Mt_eq, Mt_eq, Matrix.neg_mul,
    Matrix.neg_mul, Ex_mul_EP, Ex_mul_EP, Ex_mul_EP, Ex_mul_EP, Matrix.transpose_neg, EP_transpose,
    EP_transpose, Upsilon_rh]
  simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_add, Ex_mul_EP]
  rfl

/-- **(e.polygen)**: `-𝒟ℳ̇ - ℳ̇*𝒟*` in transport frames is `polygenRHS` up to `t²`. -/
theorem polygen_eq (X : Lie N) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj).frame X
        linkSites linkSites t e e' α β) =
      taylorCoeff j (fun t => YMFlow.M3.polygenRHS X t e.2 e'.2 (midpt e - midpt e') α β) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  rw [YMFlow.Lib.Taylor.tc_frame X _ _ e e' (fun n => DM_coef X n e e') (smoothM_Gt X e e') hj α β]
  show _ = YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.M3.polygenRHS X t e.2 e'.2 (midpt e - midpt e')) α β
  rw [funext fun t => UG_eq X t e e', tcM_comb X _ _ _ _ _ _ _ _ _ _ _ _ hj,
    funext fun t => polygenRHS_eq X t e.2 e'.2 (midpt e - midpt e'), tcM_Pf X _ _ hj, gen_scalar]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mx_PPk_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : Fin 3) (e e'' : Link ℤ) :
    YMFlow.Lib.Taylor.mx (PPk W X n e e'') ≤
      3 * YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2) := by
  have hn : (n : ℕ) ≤ 2 := by omega
  have hm := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have hK := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hd := YMFlow.Lib.Taylor.dom_nonneg W e'' e
  show YMFlow.Lib.Taylor.mx (YMFlow.Lib.Taylor.tcM n (fun t => (YMFlow.Lib.Taylor.Phi W X t e'' e).transpose * YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t))) ≤ _
  rw [YMFlow.Lib.Taylor.tcM_mul (smoothM_Phi W hX e'' e).transpose (YMFlow.Lib.Taylor.smoothM_Ex X _) hn]
  refine (YMFlow.Lib.Taylor.mx_sum_le _ _).trans ?_
  have hterm : ∀ l ∈ Finset.range ((n : ℕ) + 1),
      YMFlow.Lib.Taylor.mx (YMFlow.Lib.Taylor.tcM l (fun t => (YMFlow.Lib.Taylor.Phi W X t e'' e).transpose) * YMFlow.Lib.Taylor.tcM ((n : ℕ) - l)
        (fun t => YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Misc.kU (midpt e) (midpt e'') * t))) ≤
      YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2) := by
    intro l hl
    have hl2 : l ≤ 2 := by rw [Finset.mem_range] at hl; omega
    rw [YMFlow.Lib.Taylor.tcM_transpose]
    exact (YMFlow.Lib.Taylor.mx_mul_le _ _).trans (mul_le_mul ((mx_transpose _).trans_le (YMFlow.Lib.Taylor.mx_tcM_Phi_le W hX e'' e hl2))
      ((YMFlow.Lib.Taylor.mx_tcM_Ex_le hX _ _).trans (mul_le_mul_of_nonneg_left
        (YMFlow.Lib.Taylor.pow_le_one_add_sq (mul_nonneg (abs_nonneg _) hK) (by omega)) hm)) (YMFlow.Lib.Taylor.mx_nonneg _) hd)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : (((n : ℕ) + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (n : ℕ) + 1 ≤ 3)
  have h0 : 0 ≤ YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2) :=
    mul_nonneg hd (mul_nonneg hm (sq_nonneg _))
  calc (((n : ℕ) + 1 : ℕ) : ℝ) * (YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2)) ≤
        3 * (YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2)) :=
        mul_le_mul_of_nonneg_right h3 h0
    _ = _ := by ring

theorem mx_MP_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (a b : Fin 3) (x : Pt ℤ) (e'' : Link ℤ) :
    ∃ K : ℝ, ∀ e, YMFlow.Lib.Taylor.mx (MdotKer X a x e * PPk W X b e e'') ≤
      K * (YMFlow.Lib.Taylor.dom W e'' e * (1 + ‖midpt e'' - midpt e‖) ^ 7) := by
  have hPn : 0 ≤ ‖midpt e''‖ := norm_nonneg _
  have hE0 : 0 ≤ enorm4 (ptR x) := Real.sqrt_nonneg _
  have hm1 := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have hA := YMFlow.Lib.Taylor.mx_nonneg (adMat X ^ (a : ℕ))
  have hK := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  refine ⟨9 * (3 + enorm4 (ptR x) + 2 * ‖midpt e''‖) ^ 3 * YMFlow.Lib.Taylor.mx (adMat X ^ (a : ℕ)) * YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
    (1 + (1 + ‖midpt e''‖) * YMFlow.Lib.Taylor.KA N) ^ 2, fun e => ?_⟩
  have hD : 0 ≤ ‖midpt e'' - midpt e‖ := norm_nonneg _
  have hcoord : ∀ i, |midpt e'' i - midpt e i| ≤ ‖midpt e'' - midpt e‖ := fun i => by
    have := norm_le_pi_norm (midpt e'' - midpt e) i
    rwa [Real.norm_eq_abs, Pi.sub_apply] at this
  have hP : ∀ i, |midpt e'' i| ≤ ‖midpt e''‖ := fun i => by
    have := norm_le_pi_norm (midpt e'') i
    rwa [Real.norm_eq_abs] at this
  have hm : ∀ i, |midpt e i| ≤ ‖midpt e''‖ + ‖midpt e'' - midpt e‖ := fun i => by
    have h1 := hcoord i
    have h2 := hP i
    calc |midpt e i| = |midpt e'' i - (midpt e'' i - midpt e i)| := by ring_nf
      _ ≤ |midpt e'' i| + |midpt e'' i - midpt e i| := abs_sub _ _
      _ ≤ _ := add_le_add h2 h1
  have hen : enorm4 (midpt e) ≤ 2 * (‖midpt e''‖ + ‖midpt e'' - midpt e‖) := YMFlow.Lib.Misc.enorm4_le_of (by linarith) hm
  have hB : 1 + enorm4 (ptR x) + enorm4 (midpt e) ≤
      (3 + enorm4 (ptR x) + 2 * ‖midpt e''‖) * (1 + ‖midpt e'' - midpt e‖) := by
    nlinarith [mul_nonneg hE0 hD, mul_nonneg hPn hD]
  have hK1 : 0 ≤ (3 + enorm4 (ptR x) + 2 * ‖midpt e''‖) * (1 + ‖midpt e'' - midpt e‖) :=
    mul_nonneg (by linarith) (by linarith)
  have hMx : YMFlow.Lib.Taylor.mx (MdotKer X a x e) ≤
      3 * ((3 + enorm4 (ptR x) + 2 * ‖midpt e''‖) * (1 + ‖midpt e'' - midpt e‖)) ^ 3 *
        YMFlow.Lib.Taylor.mx (adMat X ^ (a : ℕ)) := by
    rw [MdotKer_eq, YMFlow.Lib.Taylor.mx_smul]
    refine mul_le_mul_of_nonneg_right ((abs_ecM_le _ _ _ _).trans ?_) hA
    have h0 : 0 ≤ enorm4 (midpt e) := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hB 3) (by norm_num)
  have hρ : |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| ≤ (1 + ‖midpt e''‖) * (1 + ‖midpt e'' - midpt e‖) ^ 2 := by
    have h1 : |midpt e 0 + midpt e'' 0| ≤ 2 * ‖midpt e''‖ + ‖midpt e'' - midpt e‖ := by
      linarith [abs_add_le (midpt e 0) (midpt e'' 0), hm 0, hP 0]
    have h2 : |midpt e'' 1 - midpt e 1| ≤ ‖midpt e'' - midpt e‖ := hcoord 1
    rw [YMFlow.Lib.Misc.kU, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    nlinarith [mul_nonneg hPn hD, mul_nonneg hPn (sq_nonneg ‖midpt e'' - midpt e‖), sq_nonneg ‖midpt e'' - midpt e‖]
  have hq : (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2 ≤
      ((1 + (1 + ‖midpt e''‖) * YMFlow.Lib.Taylor.KA N) * (1 + ‖midpt e'' - midpt e‖) ^ 2) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 := mul_le_mul_of_nonneg_right hρ hK
    have hu2 : 1 ≤ (1 + ‖midpt e'' - midpt e‖) ^ 2 := by nlinarith
    nlinarith
  have hPP := mx_PPk_le W hX b e e''
  have hdom := YMFlow.Lib.Taylor.dom_nonneg W e'' e
  calc YMFlow.Lib.Taylor.mx (MdotKer X a x e * PPk W X b e e'') ≤ YMFlow.Lib.Taylor.mx (MdotKer X a x e) * YMFlow.Lib.Taylor.mx (PPk W X b e e'') := YMFlow.Lib.Taylor.mx_mul_le _ _
    _ ≤ (3 * ((3 + enorm4 (ptR x) + 2 * ‖midpt e''‖) * (1 + ‖midpt e'' - midpt e‖)) ^ 3 *
          YMFlow.Lib.Taylor.mx (adMat X ^ (a : ℕ))) * (3 * YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
          ((1 + (1 + ‖midpt e''‖) * YMFlow.Lib.Taylor.KA N) * (1 + ‖midpt e'' - midpt e‖) ^ 2) ^ 2)) := by
        refine mul_le_mul hMx (hPP.trans ?_) (YMFlow.Lib.Taylor.mx_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK1 3)) hA)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hm1) (by positivity)
    _ = _ := by ring

theorem mulSummable_MP (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    (MdotKer X).MulSummable (PPk W X) := by
  intro a b x e'' α β
  obtain ⟨K, hK⟩ := mx_MP_le W hX a b x e''
  refine Summable.of_norm_bounded ((YMFlow.Lib.Taylor.summable_dom_weight W e'' 7).mul_left K) fun e => ?_
  rw [Real.norm_eq_abs]
  exact (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (hK e)

/-- **`ℳ̇𝒦` converges absolutely.** -/
theorem mulSummable_MK (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    (MdotKer X).MulSummable (Kker W X) := by
  intro a b x e'' α β
  rw [Kker_split W hX]
  simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.sub_apply]
  exact (mulSummable_MP W hX a b x e'' α β).sub (mulSummable_MD X a b x e'' α β)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem m2_neg (j : Dir) (y : Dir → ℝ) : m2 j (-y) = -m2 j y := by
  simp only [m2, YMFlow.Lib.Ward.esq_neg, Pi.neg_apply]; ring

theorem m1_neg (j : Dir) (y : Dir → ℝ) : m1 j (-y) = -m1 j y := by
  simp only [m1, YMFlow.Lib.Ward.perpV_neg, Pi.neg_apply]; ring

theorem Mdot_commInversion (X : Lie N) : (MdotKer X).CommInversion ptSites linkSites := by
  intro n s s'
  show ((1 : ℝ) * (-1)) • MdotKer X n (-s) (-s'.1 - unit s'.2, s'.2) = MdotKer X n s s'
  have hy : ptR (-s) - midpt (-s'.1 - unit s'.2, s'.2) = -(ptR s - midpt s') := by
    rw [YMFlow.Lib.Misc.ptR_neg, midpt_inv]; abel
  rw [MdotKer_eq, MdotKer_eq, hy]
  simp only [m1_neg, m2_neg, ec_neg, YMFlow.Lib.Misc.ptR_neg, midpt_inv, YMFlow.Lib.Misc.rh_neg]
  rw [neg_smul, smul_neg, one_mul, neg_one_smul, neg_neg]

/-- **`ℳ̇` has the symmetries of a pair.** -/
theorem Mdot_pairSymm (X : Lie N) : (MdotKer X).PairSymm X ptSites linkSites :=
  ⟨Mdot_commMagnetic X, Mdot_commColour X, Mdot_commInversion X, Mdot_polyGrowth X⟩

end YMFlow.Lib.Critical
