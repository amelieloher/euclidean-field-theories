module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Series.Series09
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Taylor.Taylor33

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.TS3`
- `YMFlow.M3.Proofs.Ward.PhiT`
- `YMFlow.M3.Proofs.Ward.VB`
- `YMFlow.M3.Proofs.Ward.Maj`
- `YMFlow.M3.Proofs.Spin.Term`
- `YMFlow.M3.Proofs.Spin.Hess`
- `YMFlow.M3.Proofs.Spin.Cov`
- `YMFlow.M3.Proofs.Ward.Stat`
- `YMFlow.M3.Proofs.Spin.Inv`
- `YMFlow.M3.Proofs.Spin.TK`
- `YMFlow.M3.Proofs.Ward.OneP`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_vT (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (m k : ℕ) :
    Summable (YMFlow.Lib.Taylor.vT_Ward W X a m k) := by
  unfold YMFlow.Lib.Taylor.vT_Ward
  refine Summable.mul_left _ ?_
  refine YMFlow.Lib.Taylor.summable_mem_weight_Ward a.1 (fun X => (1 + (dOrigin X : ℝ)) ^ (k + m) * (cNorm (W.a X) X (k + m)).toReal)
    (fun X => by positivity) ?_
  refine Summable.of_nonneg_of_le (fun X => by positivity) (fun X => ?_)
    ((YMFlow.Lib.OneStep.summable_pow_cNorm W (k + m + 4) (k + m)).mul_left 64)
  set d : ℝ := (dOrigin X : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ≤ 64 * (1 + d) ^ 4 := by
    have h3 := YMFlow.Lib.Graphs.card_le_ball X
    have h2 : (2 * d + 1) ^ 4 ≤ (2 * (1 + d)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    nlinarith
  have hcn : 0 ≤ (cNorm (W.a X) X (k + m)).toReal := ENNReal.toReal_nonneg
  calc (X.card : ℝ) * ((1 + d) ^ (k + m) * (cNorm (W.a X) X (k + m)).toReal)
      ≤ (64 * (1 + d) ^ 4) * ((1 + d) ^ (k + m) * (cNorm (W.a X) X (k + m)).toReal) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 64 * ((1 + d) ^ (k + m + 4) * (cNorm (W.a X) X (k + m)).toReal) := by ring

theorem norm_iteratedFDeriv_hT_wrL_le (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ))
    (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) (r : Fin (a :: l).length → LieIdx N) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (hT W X p (wrL p (a :: l) r)) t‖ ≤ YMFlow.Lib.Taylor.vT_Ward W X a (a :: l).length k p := by
  by_cases ha : a.1 ∈ shiftLinks p.1 p.2
  · set K : ℝ := |(a.1.1 0 : ℝ)| + 2 * (dOrigin p.2 : ℝ)
    have hK : 0 ≤ K := by positivity
    have hκ : ∀ f : shiftLinks p.1 p.2, |YMFlow.Lib.Laplace.th1 f.1| ≤ K := fun f => abs_kap_le ha f.2
    refine (norm_iteratedFDeriv_hT_le W X p _ hK hκ k t).trans ?_
    have hw : ∏ i, ‖wrL p (a :: l) r i‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ =>
        (norm_rawDir_le _ _ _).trans ((lieBasis N).norm_eq_one _).le
    set j := k + (a :: l).length
    set M := MLg N j
    have hM : 1 ≤ M := one_le_MLg N j
    set x := ‖X‖
    have hx : 0 ≤ x := norm_nonneg _
    set e0 := |(a.1.1 0 : ℝ)|
    have he0 : 0 ≤ e0 := abs_nonneg _
    set d : ℝ := (dOrigin p.2 : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hbase : M * (1 + K * x) ≤ M * ((1 + e0 * x) * (1 + 2 * x)) * (1 + d) := by
      have : 1 + K * x ≤ (1 + e0 * x) * (1 + 2 * x) * (1 + d) := by
        simp only [K]
        nlinarith [mul_nonneg he0 hx, mul_nonneg hd hx, mul_nonneg (mul_nonneg he0 hx) hx,
          mul_nonneg (mul_nonneg he0 hx) hd, mul_nonneg (mul_nonneg (mul_nonneg he0 hx) hx) hd]
      nlinarith
    have hpow : (M * (1 + K * x)) ^ j ≤ (M * ((1 + e0 * x) * (1 + 2 * x))) ^ j * (1 + d) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase j
    have hcn : 0 ≤ (cNorm (W.a p.2) p.2 j).toReal := ENNReal.toReal_nonneg
    have hf : (0 : ℝ) ≤ j.factorial := Nat.cast_nonneg _
    simp only [YMFlow.Lib.Taylor.vT_Ward, ha, if_true]
    calc (∏ i, ‖wrL p (a :: l) r i‖) * ((j.factorial : ℝ) * (cNorm (W.a p.2) p.2 j).toReal * (M * (1 + K * x)) ^ j)
        ≤ 1 * ((j.factorial : ℝ) * (cNorm (W.a p.2) p.2 j).toReal * (M * (1 + K * x)) ^ j) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ (j.factorial : ℝ) * (cNorm (W.a p.2) p.2 j).toReal *
            ((M * ((1 + e0 * x) * (1 + 2 * x))) ^ j * (1 + d) ^ j) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  · have hz : hT W X p (wrL p (a :: l) r) = fun _ => 0 := by
      funext t
      exact ContinuousMultilinearMap.map_coord_zero _ (⟨0, by simp⟩ : Fin (a :: l).length)
        (rawDir_of_not_mem _ ha)
    rw [hz]
    simp [YMFlow.Lib.Taylor.vT_Ward, ha]

theorem contDiff_tsum_hT (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (r : Fin (a :: l).length → LieIdx N) (n : ℕ) :
    ContDiff ℝ n (fun t => ∑' p, hT W X p (wrL p (a :: l) r) t) := by
  have := contDiff_tsum (𝕜 := ℝ) (N := (n : ℕ∞)) (v := fun k => YMFlow.Lib.Taylor.vT_Ward W X a (a :: l).length k)
    (f := fun p => hT W X p (wrL p (a :: l) r)) (fun p => contDiff_hT W X p _ n)
    (fun k _ => summable_vT W X a _ k) (fun k p t _ => norm_iteratedFDeriv_hT_wrL_le W X p a l r k t)
  exact this

theorem summable_hT (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (r : Fin (a :: l).length → LieIdx N) (t : ℝ) :
    Summable fun p => hT W X p (wrL p (a :: l) r) t := by
  refine Summable.of_norm_bounded (summable_vT W X a (a :: l).length 0) fun p => ?_
  have := norm_iteratedFDeriv_hT_wrL_le W X p a l r 0 t
  rwa [norm_iteratedFDeriv_zero] at this

/-- **The sums over the terms are smooth in `t`.** -/
theorem contDiff_tsum_dD (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (n : ℕ) : ContDiff ℝ n (fun t => ∑' p, dD (tTerm W X t p) 0 (a :: l)) := by
  have h : (fun t => ∑' p, dD (tTerm W X t p) 0 (a :: l)) = fun t =>
      ∑ r : Fin (a :: l).length → LieIdx N, (∏ i, YMFlow.Lib.Taylor.cfL_Ward X t (a :: l) i (r i)) *
        ∑' p, hT W X p (wrL p (a :: l) r) t := by
    funext t
    simp_rw [dD_tTerm_expand]
    rw [Summable.tsum_finsetSum fun r _ => (summable_hT W X a l r t).mul_left _]
    simp_rw [tsum_mul_left]
  rw [h]
  exact ContDiff.sum fun r _ => ContDiff.mul (contDiff_prod fun i _ => contDiff_cfL X _ i (r i))
    (contDiff_tsum_hT W X a l r n)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_dirDeriv_tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k]
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) => dirDeriv (tTerm W X t p) 0 es Ys := by
  have hl : (List.ofFn fun i => (es i, Ys i)) ≠ [] := by
    rw [Ne, List.ofFn_eq_nil_iff]; exact NeZero.ne k
  refine (summable_dD_tTerm W X t _ hl).congr fun p => ?_
  rw [dD_ofFn_dirDeriv]

/-- **The vertices are multilinear in the directions.** -/
theorem transDerivW_matAct (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {k : ℕ} [NeZero k]
    (es : Fin k → Link ℤ) (M : Fin k → LieEnd N) (r : Fin k → LieIdx N) :
    transDerivW W X t es (fun i => matAct (M i) (lieBasis N (r i))) =
      ∑ r' : Fin k → LieIdx N, (∏ i, M i (r' i) (r i)) * transDerivW W X t es (fun i => lieBasis N (r' i)) := by
  unfold transDerivW
  refine (tsum_congr fun p => dirDeriv_tTerm_matAct W X t p es M r).trans ?_
  rw [Summable.tsum_finsetSum fun r' _ => (summable_dirDeriv_tTerm W X t es _).mul_left _]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [tsum_mul_left]
  rfl

/-- **Translation covariance of the vertices** in the basis. -/
theorem transDerivW_shift_basis (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (u : Pt ℤ) {k : ℕ} [NeZero k]
    (es : Fin k → Link ℤ) (r : Fin k → LieIdx N) :
    transDerivW W X t (fun m => YMFlow.Lib.Misc.tl u (es m)) (fun m => lieBasis N (r m)) =
      ∑ r' : Fin k → LieIdx N, (∏ i, phT X t u (midpt (es i)) (r' i) (r i)) *
        transDerivW W X t es (fun i => lieBasis N (r' i)) := by
  rw [transDerivW_shift, transDerivW_matAct]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_vTa (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (k : ℕ) : Summable (vTa W X a l k) :=
  Summable.of_nonneg_of_le (vTa_nonneg W X a l k) (vTa_le W X a l k) (summable_vT W X a _ k)

theorem norm_D_hT_le (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ))
    (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) (r : Fin (a :: l).length → LieIdx N) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (hT W X p (wrL p (a :: l) r)) t‖ ≤ vTa W X a l k p := by
  classical
  by_cases h : AllIn (a :: l) p
  · simp only [vTa, h, if_true]
    exact norm_iteratedFDeriv_hT_wrL_le W X p a l r k t
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have h0 : hT W X p (wrL p (a :: l) r) = fun _ => 0 := funext (hT_wrL_eq_zero W X p (a :: l) r hi)
    rw [h0, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact vTa_nonneg W X a l k p

theorem tsum_dD_eq_sum (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (t : ℝ) : ∑' p, dD (tTerm W X t p) 0 (a :: l) =
      ∑ r : Fin (a :: l).length → LieIdx N, (∏ i, YMFlow.Lib.Taylor.cfL_Ward X t (a :: l) i (r i)) *
        ∑' p, hT W X p (wrL p (a :: l) r) t := by
  simp_rw [dD_tTerm_expand]
  rw [Summable.tsum_finsetSum fun r _ => (summable_hT W X a l r t).mul_left _]
  simp_rw [tsum_mul_left]

theorem t3n_tay_S_le (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (r : Fin (a :: l).length → LieIdx N) :
    t3n (tay fun t => ∑' p, hT W X p (wrL p (a :: l) r) t) ≤
      ∑' p, (vTa W X a l 0 p + vTa W X a l 1 p + vTa W X a l 2 p) := by
  have key : ∀ n : ℕ, n ≤ 2 → |taylorCoeff n (fun t => ∑' p, hT W X p (wrL p (a :: l) r) t)| ≤
      ∑' p, vTa W X a l n p := by
    intro n hn
    obtain ⟨e1, hs⟩ := YMFlow.Lib.Taylor.taylorCoeff_tsum_Ward (fun p => hT W X p (wrL p (a :: l) r)) (fun k => vTa W X a l k)
      (fun p => contDiff_hT W X p _ 2) (fun k _ => summable_vTa W X a l k)
      (fun k p t _ => norm_D_hT_le W X p a l r k t) n hn
    rw [e1]
    have hb : ∀ p, |taylorCoeff n (hT W X p (wrL p (a :: l) r))| ≤ vTa W X a l n p := fun p =>
      (abs_taylorCoeff_le_norm _ n).trans (norm_D_hT_le W X p a l r n 0)
    calc |∑' p, taylorCoeff n (hT W X p (wrL p (a :: l) r))|
        ≤ ∑' p, |taylorCoeff n (hT W X p (wrL p (a :: l) r))| := by
          rw [← Real.norm_eq_abs]
          refine (norm_tsum_le_tsum_norm ?_).trans_eq (by simp only [Real.norm_eq_abs])
          exact Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => by rw [Real.norm_eq_abs]; exact hb p)
            (summable_vTa W X a l n)
      _ ≤ ∑' p, vTa W X a l n p :=
          Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun p => abs_nonneg _) hb (summable_vTa W X a l n))
            (summable_vTa W X a l n)
  have s0 := summable_vTa W X a l 0; have s1 := summable_vTa W X a l 1; have s2 := summable_vTa W X a l 2
  rw [Summable.tsum_add (s0.add s1) s2, Summable.tsum_add s0 s1]
  unfold t3n tay
  have k0 := key 0 (by norm_num); have k1 := key 1 (by norm_num); have k2 := key 2 (by norm_num)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  linarith

/-- **The coefficients of the vertices**: `|[tⁿ]Σ_p∂_lT_p| ≤ |𝔤|^{|l|}Π_i cfB_i · Σ_p(vT₀ + vT₁ + vT₂)(p)1[l ⊂ p]`. -/
theorem abs_tc_vertex_le (W : LocalTerms N c Cj) (X : Lie N) (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N))
    (n : Fin 3) :
    |taylorCoeff n (fun t => ∑' p, dD (tTerm W X t p) 0 (a :: l))| ≤
      (Fintype.card (Fin (a :: l).length → LieIdx N) : ℝ) * (∏ i, cfB X ((a :: l).get i)) *
        ∑' p, (vTa W X a l 0 p + vTa W X a l 1 p + vTa W X a l 2 p) := by
  have hF := funext (tsum_dD_eq_sum W X a l)
  have hS : ∀ r : Fin (a :: l).length → LieIdx N, ContDiff ℝ 2 fun t => ∑' p, hT W X p (wrL p (a :: l) r) t :=
    fun r => contDiff_tsum_hT W X a l r 2
  have hP : ∀ r : Fin (a :: l).length → LieIdx N, ContDiff ℝ 2 fun t => ∏ i, YMFlow.Lib.Taylor.cfL_Ward X t (a :: l) i (r i) :=
    fun r => contDiff_prod fun i _ => contDiff_cfL X _ i (r i)
  have hT0 : ∀ p, 0 ≤ vTa W X a l 0 p + vTa W X a l 1 p + vTa W X a l 2 p := fun p => by
    have := vTa_nonneg W X a l 0 p; have := vTa_nonneg W X a l 1 p; have := vTa_nonneg W X a l 2 p
    linarith
  refine (abs_le_t3n (tay fun t => ∑' p, dD (tTerm W X t p) 0 (a :: l)) n).trans ?_
  rw [hF, tay_sum _ _ fun r => ((hP r).mul (hS r)).contDiffAt]
  refine (t3n_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  refine (t3n_tay_mul_le (hP r).contDiffAt (hS r).contDiffAt).trans ?_
  refine mul_le_mul ?_ (t3n_tay_S_le W X a l r) (t3n_nonneg _) (Finset.prod_nonneg fun i _ => cfB_nonneg X _)
  refine (t3n_tay_prod _ _ fun i => contDiff_cfL X _ i (r i)).trans ?_
  exact Finset.prod_le_prod (fun i _ => t3n_nonneg _) fun i _ => t3n_tay_cfL_le X _ i (r i)

theorem summable_mem_pow_cNorm (W : LocalTerms N c Cj) (e : Link ℤ) (Q k : ℕ) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      if e ∈ shiftLinks p.1 p.2 then (1 + (dOrigin p.2 : ℝ)) ^ Q * (cNorm (W.a p.2) p.2 k).toReal else 0 := by
  refine YMFlow.Lib.Taylor.summable_mem_weight_Ward e (fun X => (1 + (dOrigin X : ℝ)) ^ Q * (cNorm (W.a X) X k).toReal)
    (fun X => by positivity) ?_
  refine Summable.of_nonneg_of_le (fun X => by positivity) (fun X => ?_)
    ((YMFlow.Lib.OneStep.summable_pow_cNorm W (Q + 4) k).mul_left 64)
  set d : ℝ := (dOrigin X : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ≤ 64 * (1 + d) ^ 4 := by
    have h3 := YMFlow.Lib.Graphs.card_le_ball X
    have h2 : (2 * d + 1) ^ 4 ≤ (2 * (1 + d)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    nlinarith
  have hcn : 0 ≤ (cNorm (W.a X) X k).toReal := ENNReal.toReal_nonneg
  calc (X.card : ℝ) * ((1 + d) ^ Q * (cNorm (W.a X) X k).toReal)
      ≤ (64 * (1 + d) ^ 4) * ((1 + d) ^ Q * (cNorm (W.a X) X k).toReal) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 64 * ((1 + d) ^ (Q + 4) * (cNorm (W.a X) X k).toReal) := by ring

theorem summable_Mv_pow (W : LocalTerms N c Cj) (X : Lie N) (L : ℕ) (e : Link ℤ) (q : ℕ) :
    Summable fun p => Mv W X L e p * (1 + (dOrigin p.2 : ℝ)) ^ q := by
  set A := (3 * cA (adMat X) * Fintype.card (LieIdx N)) ^ L * (2 * (1 + |(e.1 0 : ℝ)|)) ^ (2 * L)
  have hA : 0 ≤ A := by have := cA_nonneg (adMat X); positivity
  have key : ∀ k : ℕ, Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      A * (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L k p * (1 + (dOrigin p.2 : ℝ)) ^ (2 * L + q)) := by
    intro k
    refine Summable.mul_left A ?_
    set B := ((k + L).factorial : ℝ) * (MLg N (k + L) * ((1 + |(e.1 0 : ℝ)| * ‖X‖) * (1 + 2 * ‖X‖))) ^ (k + L)
    refine ((summable_mem_pow_cNorm W e (k + L + (2 * L + q)) (k + L)).mul_left B).congr fun p => ?_
    unfold YMFlow.Lib.Taylor.vT_Ward
    split_ifs <;> ring
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Mv_nonneg W X L e p) (by positivity)) (fun p => ?_)
    (((key 0).add (key 1)).add (key 2))
  set d : ℝ := (dOrigin p.2 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (2 + |(e.1 0 : ℝ)| + 2 * d) ^ (2 * L) ≤ (2 * (1 + |(e.1 0 : ℝ)|)) ^ (2 * L) * (1 + d) ^ (2 * L) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [abs_nonneg (e.1 0 : ℝ)]
  have v0 := vT_nonneg W X (e, 0) L 0 p; have v1 := vT_nonneg W X (e, 0) L 1 p
  have v2 := vT_nonneg W X (e, 0) L 2 p
  have hc := cA_nonneg (adMat X)
  unfold Mv
  calc (3 * cA (adMat X) * Fintype.card (LieIdx N)) ^ L * (2 + |(e.1 0 : ℝ)| + 2 * d) ^ (2 * L) *
        (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 0 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 1 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 2 p) * (1 + d) ^ q
      ≤ (3 * cA (adMat X) * Fintype.card (LieIdx N)) ^ L *
          ((2 * (1 + |(e.1 0 : ℝ)|)) ^ (2 * L) * (1 + d) ^ (2 * L)) *
        (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 0 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 1 p + YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 2 p) * (1 + d) ^ q := by
        gcongr
    _ = A * (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 0 p * (1 + d) ^ (2 * L + q)) + A * (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 1 p * (1 + d) ^ (2 * L + q)) +
          A * (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L 2 p * (1 + d) ^ (2 * L + q)) := by
        simp only [A, pow_add]; ring

theorem summable_Mv (W : LocalTerms N c Cj) (X : Lie N) (L : ℕ) (e : Link ℤ) :
    Summable (Mv W X L e) :=
  (summable_Mv_pow W X L e 0).congr fun p => by simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}

theorem jointF_local {g : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn g (T : Set (Link ℤ)))
    (V0 : Field ℤ (SU N)) (Y v w : Field ℤ (Lie N)) (t0 : ℝ) :
    ∀ᶠ x in 𝓝 (0 : E3), jointF g V0 Y v w (t0 • vT + x) =
      chart g T (expMul (t0 • Y) V0) (zLinks T Y v w x) := by
  have h : ∀ᶠ x in 𝓝 (0 : E3), ∀ f : T, expSU (YMFlow.Lib.SUChart.Gam (linF (v f) (w f) (Y f) x)) =
      expSU (linF (v f) (w f) (Y f) x).1 * expSU (linF (v f) (w f) (Y f) x).2 := by
    refine Filter.eventually_all.2 fun f => ?_
    have := (linF (v f) (w f) (Y f)).continuous.tendsto 0
    rw [map_zero] at this
    exact this.eventually YMFlow.Lib.SUChart.expSU_Gam
  filter_upwards [h] with x hx
  unfold jointF chart
  apply hdep
  intro e he
  have he' : e ∈ T := he
  have hxe := hx ⟨e, he'⟩
  simp only [linF_apply] at hxe
  simp only [expMul, extendZero, he', dite_true, zLinks, linF_apply, Pi.add_apply, Pi.smul_apply]
  have h1 : (t0 • vT + x).1 = t0 + x.1 := by simp [vT]
  have h2 : (t0 • vT + x).2 = x.2 := by simp [vT]
  rw [h1, h2, hxe, YMFlow.Lib.Torus.expSU_add_smul (Y e) t0 x.1, mul_assoc, mul_assoc]

theorem contDiffAt_jointF {g : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn g (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) g T) (V0 : Field ℤ (SU N)) (Y v w : Field ℤ (Lie N)) (t0 : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointF g V0 Y v w) (t0 • vT) := by
  have hΨ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => chart g T (expMul (t0 • Y) V0) (zLinks T Y v w x)) 0 := by
    have h := hsm (expMul (t0 • Y) V0)
    rw [← zLinks_zero T Y v w] at h
    exact h.comp 0 (contDiffAt_zLinks T Y v w)
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => jointF g V0 Y v w (t0 • vT + x)) 0 :=
    hΨ.congr_of_eventuallyEq (jointF_local hdep V0 Y v w t0)
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E3 => y - t0 • vT) (t0 • vT) :=
    contDiffAt_id.sub contDiffAt_const
  have h3 : (fun y : E3 => y - t0 • vT) (t0 • vT) = 0 := sub_self _
  rw [← h3] at h1
  have h4 := ContDiffAt.comp (f := fun y : E3 => y - t0 • vT) (t0 • vT) h1 h2
  have e : ((fun x => jointF g V0 Y v w (t0 • vT + x)) ∘ fun y : E3 => y - t0 • vT) =
      jointF g V0 Y v w := by
    funext y; simp
  rwa [e] at h4

/-- **Faà di Bruno at `(t₀, 0)`.** -/
theorem norm_iteratedFDeriv_jointF_le {g : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn g (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) g T)
    {n : ℕ} (hfin : cNorm g T n ≠ ⊤) (hn : n ≤ 4)
    (V0 : Field ℤ (SU N)) (Y v w : Field ℤ (Lie N)) (t0 : ℝ) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ f : T, ‖v f‖ + ‖w f‖ + ‖Y f‖ ≤ ℓ) :
    ‖iteratedFDeriv ℝ n (jointF g V0 Y v w) (t0 • vT)‖ ≤
      n.factorial * (cNorm g T n).toReal * (gamC N * ℓ) ^ n := by
  have e1 : iteratedFDeriv ℝ n (jointF g V0 Y v w) (t0 • vT) =
      iteratedFDeriv ℝ n (fun x => chart g T (expMul (t0 • Y) V0) (zLinks T Y v w x)) 0 := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := jointF g V0 Y v w) n (t0 • vT) 0
    rw [add_zero] at this
    rw [← this]
    have hl : (fun x => jointF g V0 Y v w (t0 • vT + x)) =ᶠ[𝓝 (0 : E3)]
        (fun x => chart g T (expMul (t0 • Y) V0) (zLinks T Y v w x)) := jointF_local hdep V0 Y v w t0
    exact (hl.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  rw [e1]
  set V := expMul (t0 • Y) V0
  have hc4 : ContDiffAt ℝ (4 : ℕ) (chart g T V) 0 := (hsm V).of_le (YMFlow.Lib.Taylor.le_smooth 4)
  have hz4 : ContDiffAt ℝ (4 : ℕ) (zLinks T Y v w) 0 := (contDiffAt_zLinks T Y v w).of_le (YMFlow.Lib.Taylor.le_smooth 4)
  obtain ⟨u, hu, h0u, hcu⟩ := exists_open_contDiffOn hc4
  obtain ⟨s0, hs0, h0s0, hcs0⟩ := exists_open_contDiffOn hz4
  set s := s0 ∩ zLinks T Y v w ⁻¹' u with hs_def
  have hs : IsOpen s := hcs0.continuousOn.isOpen_inter_preimage hs0 hu
  have h0s : (0 : E3) ∈ s := ⟨h0s0, by simp [zLinks_zero, h0u]⟩
  have hmaps : Set.MapsTo (zLinks T Y v w) s u := fun x hx => hx.2
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i (chart g T V) u (zLinks T Y v w 0)‖ ≤
      (cNorm g T n).toReal := by
    intro i hi
    rw [zLinks_zero, iteratedFDerivWithin_of_isOpen i hu h0u]
    exact norm_derivX_le_cNorm g T hfin V hi
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i (zLinks T Y v w) s 0‖ ≤ (gamC N * ℓ) ^ i := by
    intro i hi1 hin
    rw [iteratedFDerivWithin_of_isOpen i hs h0s]
    have hzi : ContDiffAt ℝ i (zLinks T Y v w) 0 := (contDiffAt_zLinks T Y v w).of_le (YMFlow.Lib.Taylor.le_smooth i)
    refine norm_iteratedFDeriv_pi_le hzi (pow_nonneg (mul_nonneg (by linarith [one_le_gamC (N := N)]) hℓ0) _)
      fun f => ?_
    exact norm_iteratedFDeriv_Gam_lin_le (v f) (w f) (Y f) (hℓ f) hi1 (by omega)
  have h := norm_iteratedFDerivWithin_comp_le hcu (hcs0.mono Set.inter_subset_left) (by exact_mod_cast hn)
    hu.uniqueDiffOn hs.uniqueDiffOn hmaps h0s hC hD
  rw [iteratedFDerivWithin_of_isOpen n hs h0s] at h
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Hp_smooth (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ))
    (γ δ : LieIdx N) :
    ContDiff ℝ 2 (fun t => Hp W X e e' p t γ δ) ∧ ∀ k, k ≤ 2 → ∀ t,
      iteratedDeriv k (fun t => Hp W X e e' p t γ δ) t = hk (jF W X e e' p γ δ) k t := by
  have h := sliceH_smooth (F := jF W X e e' p γ δ) fun t =>
    (contDiffAt_jointF (hT_dep W p) (hT_smooth W p) 1 _ _ _ t).of_le (YMFlow.Lib.Taylor.le_smooth 4)
  have e1 : (fun t => Hp W X e e' p t γ δ) = sliceH (jF W X e e' p γ δ) := funext fun t => Hp_eq W X e e' p γ δ t
  rw [e1]
  exact h

theorem abs_iteratedDeriv_Hp_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ)
    (p : Pt ℤ × Finset (Link ℤ)) (γ δ : LieIdx N) {k : ℕ} (hk : k ≤ 2) (t : ℝ) :
    |iteratedDeriv k (fun t => Hp W X e e' p t γ δ) t| ≤ bnd W e p := by
  by_cases he : e ∈ YMFlow.Lib.Misc.supp p
  · rw [(Hp_smooth W X e e' p γ δ).2 k hk t]
    refine (norm_hk_le _ k t).trans ?_
    have hℓ : ∀ f : YMFlow.Lib.Misc.supp p, ‖atLink e (lieBasis N γ) f‖ + ‖atLink e' (lieBasis N δ) f‖ + ‖magA1 X f‖ ≤
        rad e p := by
      intro f
      have h1 := norm_atLink_basis_le e f γ
      have h2 := norm_atLink_basis_le e' f δ
      have h3 := norm_magA1_le X hX f
      have h4 : (pdist (f : Link ℤ).1 0 : ℝ) ≤ (pdist e.1 0 : ℝ) + 2 * (dOrigin p.2 : ℝ) := by
        exact_mod_cast pdist_le_of_mem he f.2
      unfold rad; linarith
    have hb := norm_iteratedFDeriv_jointF_le (hT_dep W p) (hT_smooth W p) (cNorm_hT_ne_top W p (k + 2))
      (by omega) 1 (magA1 X) (atLink e (lieBasis N γ)) (atLink e' (lieBasis N δ)) t
      (by linarith [one_le_rad e p]) hℓ
    refine hb.trans ?_
    rw [bnd, if_pos he]
    have hg : 1 ≤ gamC N * rad e p := one_le_mul_of_one_le_of_one_le one_le_gamC (one_le_rad e p)
    have hf : ((k + 2).factorial : ℝ) ≤ 24 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num [Nat.factorial]
    have hc : (cNorm (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) (k + 2)).toReal ≤ (cNorm (W.a p.2) p.2 4).toReal :=
      cNorm_hT_toReal_le W p (by omega)
    have hp : (gamC N * rad e p) ^ (k + 2) ≤ (gamC N * rad e p) ^ 4 := pow_le_pow_right₀ hg (by omega)
    have h0 : 0 ≤ (cNorm (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) (k + 2)).toReal := ENNReal.toReal_nonneg
    exact mul_le_mul (mul_le_mul hf hc h0 (by norm_num)) hp (pow_nonneg (by linarith) _)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  · have h0 : (fun t => Hp W X e e' p t γ δ) = fun _ => 0 := by
      funext t; rw [Hp_zero_left W X e' he t]; rfl
    rw [h0, bnd, if_neg he]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp

theorem HH_smooth (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    SmoothM (HH W X e e') := fun γ δ =>
  (tsum_C2 (fun p => (Hp_smooth W X e e' p γ δ).1) (summable_bnd W e)
    fun p _ _ hk => abs_iteratedDeriv_Hp_le W hX e e' p γ δ hk _).1

theorem tcM_HH (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {j : ℕ} (hj : j ≤ 2)
    (γ δ : LieIdx N) : tcM j (HH W X e e') γ δ = ∑' p, tcM j (Hp W X e e' p) γ δ :=
  tc_tsum (fun p => (Hp_smooth W X e e' p γ δ).1) (summable_bnd W e)
    (fun p _ _ hk => abs_iteratedDeriv_Hp_le W hX e e' p γ δ hk _) hj

theorem summable_Hp (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (t : ℝ)
    (γ δ : LieIdx N) : Summable fun p => Hp W X e e' p t γ δ := by
  refine Summable.of_norm_bounded (summable_bnd W e) fun p => ?_
  have h := abs_iteratedDeriv_Hp_le W hX e e' p γ δ (k := 0) (by omega) t
  rw [iteratedDeriv_zero] at h
  exact h

/-- **`𝒦(t)(e,e') = Θ_eᵀ H(t) Θ_{e'}`** in `lieBasis`. -/
theorem transK_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ)
    (α β : LieIdx N) :
    transK W X t e e' (lieBasis N α) (lieBasis N β) = ((Th X t e).transpose * HH W X e e' t * Th X t e') α β := by
  unfold transK
  simp only [term_basis]
  have hkey : ∀ M : LieEnd N, ((Th X t e).transpose * M * Th X t e') α β =
      ∑ δ, ∑ γ, Th X t e γ α * Th X t e' δ β * M γ δ := by
    intro M
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring
  simp only [hkey, HH]
  rw [Summable.tsum_finsetSum (fun δ _ => summable_sum fun γ _ => (summable_Hp W hX e e' t γ δ).mul_left _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Summable.tsum_finsetSum (fun γ _ => (summable_Hp W hX e e' t γ δ).mul_left _)]
  exact Finset.sum_congr rfl fun γ _ => tsum_mul_left

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem HH_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (t : ℝ) (u : Pt ℤ) :
    HH W X (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') t =
      (YMFlow.Lib.SUChart.Ex X (t * (u 0 : ℝ) * (e.1 1 : ℝ))).transpose * HH W X e e' t *
        YMFlow.Lib.SUChart.Ex X (t * (u 0 : ℝ) * (e'.1 1 : ℝ)) := by
  let σ : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) :=
    Equiv.prodCongr (Equiv.addRight u) (Equiv.refl _)
  have h1 : HH W X (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') t =
      tsumM fun p : Pt ℤ × Finset (Link ℤ) => Hp W X (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') (p.1 + u, p.2) t := by
    ext γ δ
    exact (σ.tsum_eq (fun p => Hp W X (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') p t γ δ)).symm
  rw [h1]
  simp only [Hp_shift]
  rw [tsum_sandwich _ (fun a b => summable_Hp W hX e e' t a b)]
  rfl

theorem HH_const (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (t r : ℝ) :
    HH W X e e' t = (YMFlow.Lib.SUChart.Ex X (-r)).transpose * HH W X e e' t * YMFlow.Lib.SUChart.Ex X (-r) := by
  have h1 : HH W X e e' t = tsumM fun p => (YMFlow.Lib.SUChart.Ex X (-r)).transpose * Hp W X e e' p t * YMFlow.Lib.SUChart.Ex X (-r) := by
    ext γ δ
    exact tsum_congr fun p => congrFun (congrFun (Hp_const W X e e' p t r) γ) δ
  conv_lhs => rw [h1]
  rw [tsum_sandwich _ (fun a b => summable_Hp W hX e e' t a b)]
  rfl

theorem HH_commute (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (t r : ℝ) :
    YMFlow.Lib.SUChart.Ex X r * HH W X e e' t = HH W X e e' t * YMFlow.Lib.SUChart.Ex X r := by
  have h := HH_const W hX e e' t r
  rw [YMFlow.Lib.SUChart.Ex_transpose, neg_neg] at h
  calc YMFlow.Lib.SUChart.Ex X r * HH W X e e' t = YMFlow.Lib.SUChart.Ex X r * HH W X e e' t * (YMFlow.Lib.SUChart.Ex X (-r) * YMFlow.Lib.SUChart.Ex X r) := by
        rw [YMFlow.Lib.SUChart.Ex_neg_mul, Matrix.mul_one]
    _ = (YMFlow.Lib.SUChart.Ex X r * HH W X e e' t * YMFlow.Lib.SUChart.Ex X (-r)) * YMFlow.Lib.SUChart.Ex X r := by simp only [Matrix.mul_assoc]
    _ = HH W X e e' t * YMFlow.Lib.SUChart.Ex X r := by rw [← h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **`Σ_p ∂_{(e,Y)}T_p(0) = 0`** if `W` is stationary at `U^{(t)}` (l.image (ii)). -/
theorem tsum_dD_one (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ)
    (hst : ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (e : Link ℤ) (Y' : Lie N) : ∑' p, dD (tTerm W X t p) 0 [(e, Y')] = 0 := by
  set U := magField X t
  set Y := matAct (Upsilon X t (ptR e.1) (midpt e)) Y'
  have hU : ∀ σ : ℝ, expMul ((0 : ℝ) • atLink e Y) U = U := fun _ => by
    funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  have hu : Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      ‖Y‖ * (if e ∈ shiftLinks p.1 p.2 then (cNorm (W.a p.2) p.2 1).toReal else 0) :=
    (YMFlow.Lib.Series.summable_mem_cNorm W e 1).mul_left _
  have hg0 : Summable fun p => YMFlow.Lib.Series.phi W U (atLink e Y) p 0 := by
    have : (fun p => YMFlow.Lib.Series.phi W U (atLink e Y) p 0) = fun _ => 0 := by
      funext p
      simp only [YMFlow.Lib.Series.phi, hU 0, sub_self]
    rw [this]; exact summable_zero
  have hd := hasDerivAt_tsum hu (fun p y => YMFlow.Lib.Series.phi_hasDerivAt W U _ p y)
    (fun p y => YMFlow.Lib.Series.norm_deriv_phi_le W U e Y p y) hg0 0
  have h1 : (∑' p, fderiv ℝ (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul ((0 : ℝ) • atLink e Y) U)) 0
      (YMFlow.Lib.Series.BY_Image (atLink e Y) (shiftLinks p.1 p.2))) = 0 := by
    refine hd.unique ?_
    have := hst e Y
    simpa [YMFlow.Lib.Series.diff_eq_tsum_Image] using this
  rw [← h1]
  refine tsum_congr fun p => ?_
  rw [dD_tTerm, hU 0]
  show (iteratedFDeriv ℝ 1 (chartT W X t p) 0) _ = _
  rw [iteratedFDeriv_one_apply]
  congr 1
  funext f
  simp only [fieldsL, List.get_eq_getElem, List.length_cons, restr_atI, YMFlow.Lib.Series.BY_Image, atLink, Y]
  by_cases h : f.1 = e
  · simp [h]
  · simp [h]

/-- **The stationary gauge identity at `t`** (sums over the terms): for two directions `a`, `b`,
`Σ_{k,γ} (Φ'''_{abk}(𝒟φ)_k + 𝒦_{ak}∂_b(𝒟φ)_k + 𝒦_{bk}∂_a(𝒟φ)_k) = 0`. -/
theorem stat_fun (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ)
    (hst : ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (x : Pt ℤ) (Z : Lie N) (a b : Link ℤ × Lie N) :
    ∑ k ∈ YMFlow.Lib.Misc.sL x, ∑ γ : LieIdx N,
      ((∑' p, dD (tTerm W X t p) 0 [a, b, (k, lieBasis N γ)]) * Gd X t x Z k γ [] +
        (∑' p, dD (tTerm W X t p) 0 [a, (k, lieBasis N γ)]) * Gd X t x Z k γ [b] +
        (∑' p, dD (tTerm W X t p) 0 [b, (k, lieBasis N γ)]) * Gd X t x Z k γ [a]) = 0 := by
  have hterm : ∀ p : Pt ℤ × Finset (Link ℤ), ∑ k ∈ YMFlow.Lib.Misc.sL x, ∑ γ : LieIdx N,
      (dD (tTerm W X t p) 0 [a, b, (k, lieBasis N γ)] * Gd X t x Z k γ [] +
        dD (tTerm W X t p) 0 [a, (k, lieBasis N γ)] * Gd X t x Z k γ [b] +
        dD (tTerm W X t p) 0 [b, (k, lieBasis N γ)] * Gd X t x Z k γ [a] +
        dD (tTerm W X t p) 0 [(k, lieBasis N γ)] * Gd X t x Z k γ [a, b]) = 0 := by
    intro p
    have h := term_split_sum W X t p x Z [a, b] fun k _ γ => D_SmL X t x Z k γ _ _
    rw [split_two] at h
    simpa [add_assoc] using h
  have hs : ∀ l : List (Link ℤ × Lie N), l ≠ [] → ∀ r : ℝ,
      Summable fun p : Pt ℤ × Finset (Link ℤ) => dD (tTerm W X t p) 0 l * r :=
    fun l hl r => (summable_dD_tTerm W X t l hl).mul_right r
  have h0 : ∑' p : Pt ℤ × Finset (Link ℤ), ∑ k ∈ YMFlow.Lib.Misc.sL x, ∑ γ : LieIdx N,
      (dD (tTerm W X t p) 0 [a, b, (k, lieBasis N γ)] * Gd X t x Z k γ [] +
        dD (tTerm W X t p) 0 [a, (k, lieBasis N γ)] * Gd X t x Z k γ [b] +
        dD (tTerm W X t p) 0 [b, (k, lieBasis N γ)] * Gd X t x Z k γ [a] +
        dD (tTerm W X t p) 0 [(k, lieBasis N γ)] * Gd X t x Z k γ [a, b]) = 0 := by
    simp [hterm]
  rw [Summable.tsum_finsetSum fun k _ => summable_sum fun γ _ =>
    (((hs _ (by simp) _).add (hs _ (by simp) _)).add (hs _ (by simp) _)).add (hs _ (by simp) _)] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_finsetSum fun γ _ =>
    (((hs _ (by simp) _).add (hs _ (by simp) _)).add (hs _ (by simp) _)).add (hs _ (by simp) _)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Summable.tsum_add (((hs _ (by simp) _).add (hs _ (by simp) _)).add (hs _ (by simp) _)) (hs _ (by simp) _),
    Summable.tsum_add ((hs _ (by simp) _).add (hs _ (by simp) _)) (hs _ (by simp) _),
    Summable.tsum_add (hs _ (by simp) _) (hs _ (by simp) _), tsum_mul_right, tsum_mul_right, tsum_mul_right,
    tsum_mul_right, tsum_dD_one W X t hst, zero_mul, add_zero]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Fz_eq {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (V : Field ℤ (SU N)) (z : Field ℤ (Lie N)) (s₀ s : ℝ) :
    Fz h V z s = chart h T (expMul (s₀ • z) V) ((s - s₀) • rT T z) := by
  unfold Fz chart
  apply hdep
  intro f hf
  have hf' : f ∈ T := hf
  simp only [expMul, extendZero, hf', dite_true, Pi.smul_apply, rT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← YMFlow.Lib.Torus.expSU_add_smul (z f) s₀ (s - s₀), add_sub_cancel]

theorem iteratedDeriv_Fz {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (V : Field ℤ (SU N)) (z : Field ℤ (Lie N)) (s₀ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    iteratedDeriv k (Fz h V z) s₀ =
      iteratedFDeriv ℝ k (chart h T (expMul (s₀ • z) V)) 0 (fun _ => rT T z) := by
  set G : ℝ → ℝ := fun σ => chart h T (expMul (s₀ • z) V) (0 + lineL T z σ) with hG
  have e1 : Fz h V z = fun s => G (s - s₀) := by
    funext s
    rw [Fz_eq hdep V z s₀ s, hG]
    simp [lineL]
  rw [e1, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rw [iteratedDeriv_eq_iteratedFDeriv, hG,
    iteratedFDeriv_slice ((hsm _).of_le (YMFlow.Lib.Taylor.le_smooth 2)) (lineL T z) hk]
  simp [lineL]

theorem contDiff_Fz {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (V : Field ℤ (SU N)) (z : Field ℤ (Lie N)) : ContDiff ℝ 2 (Fz h V z) := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  have e1 : Fz h V z = fun s => chart h T (expMul (s₀ • z) V) ((s - s₀) • rT T z) :=
    funext (Fz_eq hdep V z s₀)
  rw [e1]
  have hc : ContDiffAt ℝ 2 (chart h T (expMul (s₀ • z) V)) ((s₀ - s₀) • rT T z) := by
    rw [sub_self, zero_smul]; exact (hsm _).of_le (YMFlow.Lib.Taylor.le_smooth 2)
  exact ContDiffAt.comp (g := chart h T (expMul (s₀ • z) V)) (f := fun s : ℝ => (s - s₀) • rT T z) s₀ hc
    ((contDiff_id.sub contDiff_const).smul contDiff_const).contDiffAt

theorem abs_iteratedDeriv_Fz_le {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (hfin : cNorm h T 2 ≠ ⊤) (V : Field ℤ (SU N)) (z : Field ℤ (Lie N)) (s₀ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    |iteratedDeriv k (Fz h V z) s₀| ≤ (cNorm h T 2).toReal * (1 + ‖rT T z‖) ^ 2 := by
  rw [iteratedDeriv_Fz hdep hsm V z s₀ hk, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ k (chart h T (expMul (s₀ • z) V)) 0).le_opNorm (fun _ => rT T z)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖iteratedFDeriv ℝ k (chart h T (expMul (s₀ • z) V)) 0‖ ≤ (cNorm h T 2).toReal :=
    norm_derivX_le_cNorm h T hfin _ hk
  have h2 : ‖rT T z‖ ^ k ≤ (1 + ‖rT T z‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg (rT T z)]) hk)
  exact mul_le_mul h1 h2 (by positivity) ENNReal.toReal_nonneg

/-- `s ↦ W(exp(s z)V) - W(V)` and `Q(z) = Σ_p D²h_p[z,z]` (`z = v@e + w@e'`). -/
theorem iteratedDeriv_diff (W : LocalTerms N c Cj) (V : Field ℤ (SU N)) (e e' : Link ℤ) (v w : Lie N) :
    iteratedDeriv 2 (fun s : ℝ => W.diff V (expMul (s • z2 e e' v w) V)) (0 : ℝ) =
      ∑' p, hess2 (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) (z2 e e' v w) := by
  let f : Pt ℤ × Finset (Link ℤ) → ℝ → ℝ := fun p s => Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) s - YMFlow.Lib.Series.fT W p V
  have hf : ∀ p, ContDiff ℝ 2 (f p) := fun p =>
    (contDiff_Fz (hT_dep W p) (hT_smooth W p) V _).sub contDiff_const
  have hid : ∀ p k x, 1 ≤ k → k ≤ 2 →
      iteratedDeriv k (f p) x = iteratedDeriv k (Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w)) x := by
    intro p k x hk hk2
    have := iteratedDeriv_sub (n := k) (x := x)
      ((contDiff_Fz (hT_dep W p) (hT_smooth W p) V (z2 e e' v w)).contDiffAt.of_le
        (by exact_mod_cast hk2))
      (contDiffAt_const (c := YMFlow.Lib.Series.fT W p V))
    simp only [Pi.sub_def] at this
    rw [this, iteratedDeriv_const]
    simp [show k ≠ 0 by omega]
  have hb : ∀ p k x, k ≤ 2 → |iteratedDeriv k (f p) x| ≤ ubd W e e' v w p := by
    intro p k x hk
    by_cases hp : e ∈ YMFlow.Lib.Misc.supp p ∨ e' ∈ YMFlow.Lib.Misc.supp p
    · have hc := cNorm_hT_toReal_le W p (j := 2) le_rfl
      have hfin := cNorm_hT_ne_top W p 2
      have hz := norm_rT_z2_le (YMFlow.Lib.Misc.supp p) e e' v w
      have hpow : (1 + ‖rT (YMFlow.Lib.Misc.supp p) (z2 e e' v w)‖) ^ 2 ≤ (1 + (‖v‖ + ‖w‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hB : ∀ s k, k ≤ 2 → |iteratedDeriv k (Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w)) s| ≤
          (cNorm (W.a p.2) p.2 2).toReal * (1 + (‖v‖ + ‖w‖)) ^ 2 := by
        intro s k hk
        refine (abs_iteratedDeriv_Fz_le (hT_dep W p) (hT_smooth W p) hfin V _ s hk).trans ?_
        exact mul_le_mul hc hpow (by positivity) ENNReal.toReal_nonneg
      have h0 : 0 ≤ (cNorm (W.a p.2) p.2 2).toReal * (1 + (‖v‖ + ‖w‖)) ^ 2 := by
        have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 2); positivity
      rw [ubd, if_pos hp]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [iteratedDeriv_zero, f]
        have h1 := hB x 0 (by omega)
        have h2 := hB 0 0 (by omega)
        simp only [iteratedDeriv_zero] at h1 h2
        have h3 : Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) 0 = YMFlow.Lib.Series.fT W p V := by
          unfold Fz; rw [zero_smul, expMul_zero]
        rw [h3] at h2
        calc |Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) x - YMFlow.Lib.Series.fT W p V|
            ≤ |Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) x| + |YMFlow.Lib.Series.fT W p V| := abs_sub _ _
          _ ≤ _ := by linarith
      · rw [hid p k x hk1 hk]
        have := hB x k hk
        linarith
    · have hz : f p = fun _ => 0 := by
        funext s
        show Fz (YMFlow.Lib.Series.fT W p) V (z2 e e' v w) s - YMFlow.Lib.Series.fT W p V = 0
        rw [Fz_z2_const W V e e' v w p hp s, sub_self]
      rw [hz, ubd, if_neg hp]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp
  have hdiff : (fun s : ℝ => W.diff V (expMul (s • z2 e e' v w) V)) = fun s => ∑' p, f p s := rfl
  rw [hdiff, (tsum_C2 hf (summable_ubd W e e' v w) hb).2 2 le_rfl 0]
  refine tsum_congr fun p => ?_
  rw [hid p 2 0 (by omega) le_rfl,
    iteratedDeriv_Fz (hT_dep W p) (hT_smooth W p) V (z2 e e' v w) 0 le_rfl,
    hess2_eq (hT_dep W p) (hT_smooth W p), iteratedFDeriv_two_apply, zero_smul, expMul_zero]

theorem summable_hess2 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ)
    (x y : Lie N) : Summable fun p => hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e x) (atLink e' y) := by
  rw [YMFlow.Lib.SUChart.lie_eq_sum x, YMFlow.Lib.SUChart.lie_eq_sum y]
  simp only [hess2_sum (hT_dep W _) (hT_smooth W _)]
  exact summable_sum fun i _ => summable_sum fun j _ => (summable_Hp W hX e e' t i j).mul_left _

theorem polar (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) (x y : Lie N) :
    2 * ∑' p, hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e x) (atLink e' y) =
      Qf W X t e e' x y - Qf W X t e e' x 0 - Qf W X t e e' 0 y := by
  have hp : ∀ p, hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (z2 e e' x y) (z2 e e' x y) =
      hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e x) (atLink e x) +
        2 * hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e x) (atLink e' y) +
        hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e' y) (atLink e' y) := by
    intro p
    rw [z2, hess2_add_left (hT_dep W p) (hT_smooth W p), hess2_add_right (hT_dep W p) (hT_smooth W p),
      hess2_add_right (hT_dep W p) (hT_smooth W p),
      hess2_comm (hT_dep W p) (hT_smooth W p) _ (atLink e' y) (atLink e x)]
    ring
  have h0 : ∀ p, hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (z2 e e' x 0) (z2 e e' x 0) =
      hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e x) (atLink e x) := by
    intro p; simp only [z2, atLink, Pi.single_zero, add_zero]
  have h0' : ∀ p, hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (z2 e e' 0 y) (z2 e e' 0 y) =
      hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e' y) (atLink e' y) := by
    intro p; simp only [z2, atLink, Pi.single_zero, zero_add]
  have sA := summable_hess2 W hX t e e x x
  have sB := summable_hess2 W hX t e e' x y
  have sC := summable_hess2 W hX t e' e' y y
  unfold Qf
  simp only [hp, h0, h0']
  rw [(sA.add (sB.mul_left 2)).tsum_add sC, sA.tsum_add (sB.mul_left 2), tsum_mul_left]
  ring

theorem smoothM_Kt (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    SmoothM fun t => Kt W X t e e' :=
  ((smoothM_Th X e).transpose.mul (HH_smooth W hX e e')).mul (smoothM_Th X e')

theorem Kker_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : Fin 3) (e e' : Link ℤ) :
    Kker W X n e e' = tcM n (fun t => Kt W X t e e') := by
  ext α β
  show taylorCoeff n (fun t => transK W X t e e' (lieBasis N α) (lieBasis N β)) =
    taylorCoeff n (fun t => Kt W X t e e' α β)
  congr 1
  funext t
  exact transK_eq W hX t e e' α β

theorem KD_mul (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e : Link ℤ) (x : Pt ℤ) (n : Fin 3) :
    (Kker W X).mul (Dker0 X) n e x = tcM n (fun t => ∑ e' ∈ YMFlow.Lib.Misc.sL x, Kt W X t e e' * Dm X t e' x) :=
  mul_eq_tcM _ _ e x (fun t e' => Kt W X t e e') (fun t e' => Dm X t e' x) (YMFlow.Lib.Misc.sL x)
    (fun n e' => Kker_eq W hX n e e') (fun n e' => Dker0_eq X n e' x) (fun e' => smoothM_Kt W hX e e')
    (fun e' => smoothM_Dm X e' x) (fun _ he' => Or.inr fun t => Dm_eq_zero X t he') n

theorem smoothM_Ptt (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    SmoothM fun t => Ptt W X t e e' :=
  (smoothM_Kt W hX e e').add (smoothM_DDt X e e')

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phi_eq' (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (p : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    YMFlow.Lib.Series.phi W U A p = fun s => chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s₀ • A) U)
      (0 + ((ContinuousLinearMap.id ℝ ℝ).smulRight (YMFlow.Lib.Series.BY_Image A (shiftLinks p.1 p.2))) (s - s₀)) - YMFlow.Lib.Series.fT W p U := by
  funext s
  have h := YMFlow.Lib.Series.phi_eq W U A p s₀ (s - s₀)
  rw [add_sub_cancel] at h
  rw [h]
  simp

theorem contDiff_phi_Ward (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (p : Pt ℤ × Finset (Link ℤ)) {n : ℕ∞} : ContDiff ℝ n (YMFlow.Lib.Series.phi W U A p) := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  rw [phi_eq' W U A p s₀]
  refine ContDiffAt.sub ?_ contDiffAt_const
  set L := (ContinuousLinearMap.id ℝ ℝ).smulRight (YMFlow.Lib.Series.BY_Image A (shiftLinks p.1 p.2))
  have h1 : ContDiffAt ℝ n (fun σ : ℝ => chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s₀ • A) U) (0 + L σ))
      (s₀ - s₀) := by
    refine contDiffAt_comp_affine L ?_
    rw [sub_self, map_zero, add_zero]
    exact contDiffAt_chart_fT W p _
  exact h1.comp (f := fun s => s - s₀) s₀ (contDiffAt_id.sub contDiffAt_const)

/-- `φ_p^{(k)}(s₀)` is the derivative of the chart at `exp(s₀A)U` along `A`. -/
theorem iteratedDeriv_phi (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (p : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (YMFlow.Lib.Series.phi W U A p) s₀ = iteratedFDeriv ℝ k (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2)
      (expMul (s₀ • A) U)) 0 (fun _ => YMFlow.Lib.Series.BY_Image A (shiftLinks p.1 p.2)) := by
  set L := (ContinuousLinearMap.id ℝ ℝ).smulRight (YMFlow.Lib.Series.BY_Image A (shiftLinks p.1 p.2))
  set G : ℝ → ℝ := fun σ => chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s₀ • A) U) (0 + L σ)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : deriv (YMFlow.Lib.Series.phi W U A p) = deriv (fun s => G (s - s₀)) := by
    rw [phi_eq' W U A p s₀]
    funext s
    exact deriv_sub_const _
  rw [iteratedDeriv_succ', e1, ← iteratedDeriv_succ', iteratedDeriv_comp_sub_const]
  dsimp only
  rw [sub_self, iteratedDeriv_eq_iteratedFDeriv]
  have hc : ContDiffAt ℝ ((k' + 1 : ℕ) : ℕ∞) (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s₀ • A) U)) (0 + L 0) := by
    rw [map_zero, add_zero]; exact contDiffAt_chart_fT W p _
  rw [iteratedFDeriv_comp_affine' L hc, map_zero, add_zero]
  simp [L]

theorem norm_iteratedFDeriv_phi_le (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {S : Finset (Link ℤ)}
    {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) (p : Pt ℤ × Finset (Link ℤ)) (s : ℝ) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (YMFlow.Lib.Series.phi W U A p) s‖ ≤ vB W S (YMFlow.Lib.Misc.massS S A) p := by
  have hM : 0 ≤ YMFlow.Lib.Misc.massS S A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv0 : 0 ≤ vB W S (YMFlow.Lib.Misc.massS S A) p := by
    unfold vB
    refine Finset.sum_nonneg fun f _ => ?_
    split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 3); positivity
    · exact le_rfl
  by_cases hp : ∃ e ∈ S, e ∈ shiftLinks p.1 p.2
  · obtain ⟨e, he, hep⟩ := hp
    refine le_trans ?_ (le_vB W hM p he hep)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hc : 0 ≤ (cNorm (W.a p.2) p.2 3).toReal := ENNReal.toReal_nonneg
    have h1M : 1 ≤ (1 + YMFlow.Lib.Misc.massS S A) ^ 3 := one_le_pow₀ (by linarith)
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [iteratedDeriv_zero]
      unfold YMFlow.Lib.Series.phi
      have h1 := YMFlow.Lib.SUChart.abs_fT_le W p (expMul (s • A) U) 3
      have h2 := YMFlow.Lib.SUChart.abs_fT_le W p U 3
      unfold YMFlow.Lib.Series.fT at h1 h2
      calc _ ≤ |W.a p.2 (translate p.1 (expMul (s • A) U))| + |W.a p.2 (translate p.1 U)| := abs_sub _ _
        _ ≤ 2 * (cNorm (W.a p.2) p.2 3).toReal * 1 := by linarith
        _ ≤ _ := by gcongr
    · rw [iteratedDeriv_phi W U A p s hk1, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ k (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s • A) U)) 0).le_opNorm
        _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hB := YMFlow.Lib.Misc.norm_BY_le hA (shiftLinks p.1 p.2)
      have h2 : ‖YMFlow.Lib.Series.BY_Image A (shiftLinks p.1 p.2)‖ ^ k ≤ (1 + YMFlow.Lib.Misc.massS S A) ^ 3 :=
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
          (pow_le_pow_right₀ (by linarith) hk)
      calc _ ≤ (cNorm (W.a p.2) p.2 3).toReal * (1 + YMFlow.Lib.Misc.massS S A) ^ 3 :=
            mul_le_mul (YMFlow.Lib.SUChart.norm_chart_fT_le W p _ hk) h2 (by positivity) hc
        _ ≤ _ := by nlinarith
  · simp only [not_exists, not_and] at hp
    have hz : YMFlow.Lib.Series.phi W U A p = fun _ => 0 := funext (YMFlow.Lib.Misc.phi_eq_zero_of_disjoint W U hA p hp)
    rw [hz]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simpa using hv0
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simpa using hv0

/-- **`d^k/ds^k W(U^{(t)}, sA)|_{s=0} = Σ_p D^k(chart_p)(0)[A,…,A]`** for `1 ≤ k ≤ 3`, the sum converging
absolutely. -/
theorem iteratedDeriv_diff_smul (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {S : Finset (Link ℤ)}
    {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 3) :
    iteratedDeriv k (fun s : ℝ => W.diff (magField X t) (transField X t (s • A))) 0 =
      ∑' p, iteratedFDeriv ℝ k (chartT W X t p) 0 (fun _ => restr X t (shiftLinks p.1 p.2) A) ∧
    Summable fun p => iteratedFDeriv ℝ k (chartT W X t p) 0 (fun _ => restr X t (shiftLinks p.1 p.2) A) := by
  have hA' : ∀ e ∉ S, trA X t A e = 0 := fun e he => by simp [trA, hA e he, YMFlow.Lib.Misc.matAct_zero]
  set f := fun p => YMFlow.Lib.Series.phi W (magField X t) (trA X t A) p
  have hf : ∀ p, ContDiff ℝ ((3 : ℕ) : ℕ∞) (f p) := fun p => YMFlow.Lib.Taylor.contDiff_phi_Ward W _ _ p
  have hv : ∀ j : ℕ, (j : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) → Summable (fun p => vB W S (YMFlow.Lib.Misc.massS S (trA X t A)) p) :=
    fun _ _ => summable_vB W S _
  have hb : ∀ (j : ℕ) (p) (x : ℝ), (j : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) →
      ‖iteratedFDeriv ℝ j (f p) x‖ ≤ vB W S (YMFlow.Lib.Misc.massS S (trA X t A)) p :=
    fun j p x hj => norm_iteratedFDeriv_phi_le W _ hA' p x (by exact_mod_cast hj)
  have hkN : (k : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) := by exact_mod_cast hk
  have e0 : ∀ p, iteratedDeriv k (f p) 0 =
      iteratedFDeriv ℝ k (chartT W X t p) 0 (fun _ => restr X t (shiftLinks p.1 p.2) A) := by
    intro p
    rw [iteratedDeriv_phi _ _ _ p 0 hk1, zero_smul]
    have : expMul (0 : Field ℤ (Lie N)) (magField X t) = magField X t := by
      funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
    rw [this]
    rfl
  have hsum : Summable fun p => iteratedFDeriv ℝ k (f p) 0 :=
    .of_norm_bounded (summable_vB W S _) fun p => hb k p 0 hkN
  have hfun : (fun s : ℝ => W.diff (magField X t) (transField X t (s • A))) = fun s => ∑' p, f p s :=
    funext (diff_transField_smul W X t A)
  refine ⟨?_, ?_⟩
  · rw [hfun, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hf hv hb hkN,
      ContinuousMultilinearMap.tsum_eval hsum]
    exact tsum_congr fun p => e0 p
  · refine (Summable.of_norm_bounded (summable_vB W S (YMFlow.Lib.Misc.massS S (trA X t A))) fun p => ?_).congr e0
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb k p 0 hkN

end YMFlow.Lib.Taylor
