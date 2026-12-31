module

public import YMFlow.M3.Proofs.Ends.TreeInv
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.LatticeSym.LatticeSym02

/-!
# l.ends, helper: the second derivative at the flat field in the tree gauge

`critHessZ K W0 1 1`, which is `[t⁰]` of the second derivative at `Ũ^{(t)}` (`hessCoefT_zero`), is invariant under the
coarse translations (`critHess_shift`) and decays exponentially (`critHess_decay`; the terms of `W_{∞,0}` by the weight
`exp(c d(X))` of d.admissible, the coupling has finite range). So `G0` (`IsTreeInv0`) exists as soon as the symbol is
invertible (`exists_treeInv0`).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Graphs YMFlow.Lib.Taylor

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Coarse translations -/

private theorem diff_shift (W : LocalTerms N c Cj) (u : Pt ℤ) (U : Field ℤ (SU N)) :
    W.diff 1 (translate u U) = W.diff 1 U := by
  unfold LocalTerms.diff
  rw [← ((Equiv.addRight u).prodCongr (Equiv.refl (Finset (Link ℤ)))).tsum_eq
    (fun t => W.a t.2 (translate t.1 U) - W.a t.2 (translate t.1 1))]
  refine tsum_congr fun t => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply, YMFlow.Lib.Misc.translate_translate]
  rfl

private theorem phi_shift (K : Construction N ε) (W0 : LocalAction N c Cj) (v : Pt ℤ) (U : Field ℤ (SU N)) :
    PhiDiffZ K W0 1 1 (translate (coarseZ K.b v) U) = PhiDiffZ K W0 1 1 U := by
  unfold PhiDiffZ
  rw [diff_shift]
  congr 1
  rw [← ((Equiv.addRight v).prodCongr (Equiv.refl Dir)).tsum_eq (fun f : Link ℤ =>
    rho ((1 : Field ℤ (SU N)) f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹) -
      rho ((1 : Field ℤ (SU N)) f * (K.q f.2 (translate (coarseZ K.b f.1) 1))⁻¹))]
  refine tsum_congr fun f => ?_
  have h : coarseZ K.b (f.1 + v) = coarseZ K.b f.1 + coarseZ K.b v := by
    funext i; simp [coarseZ, mul_add]
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply, h,
    YMFlow.Lib.Misc.translate_translate]
  rfl

private theorem dirDeriv_shift (K : Construction N ε) (W0 : LocalAction N c Cj) (v : Pt ℤ) (es : Fin 2 → Link ℤ)
    (Ys : Fin 2 → Lie N) :
    dirDeriv (fun A => PhiDiffZ K W0 1 1 (expMul A 1)) 0 (fun i => YMFlow.Lib.Misc.tl (coarseZ K.b v) (es i)) Ys =
      dirDeriv (fun A => PhiDiffZ K W0 1 1 (expMul A 1)) 0 es Ys := by
  unfold dirDeriv
  refine congrArg (fun F => iteratedFDeriv ℝ 2 F 0 _) (funext fun s => ?_)
  refine (phi_shift K W0 v _).symm.trans ?_
  rw [YMFlow.Lib.Torus.translate_expMul]
  refine congrArg (fun A => PhiDiffZ K W0 1 1 (expMul A 1)) ?_
  funext e
  have h := fun i => congrFun (translate_atLink (coarseZ K.b v) (es i) (Ys i)) e
  simp only [translate] at h
  simp only [translate, Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, h]

/-- **The second derivative at the flat field is invariant under the coarse translations.** -/
theorem critHess_shift (K : Construction N ε) (W0 : LocalAction N c Cj) (y z : Pt ℤ) (a a' : FreeIdx K.b N) :
    critHessZ K W0 1 1 (freeOf K.b y a) (freeOf K.b (y + z) a') =
      critHessZ K W0 1 1 (freeOf K.b 0 a) (freeOf K.b z a') := by
  have h1 : (freeOf K.b y a).1.1 = YMFlow.Lib.Misc.tl (coarseZ K.b y) (freeOf K.b 0 a).1.1 := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [freeOf, CellIdx.link, YMFlow.Lib.Misc.tl, coarseZ]; ring
  have h2 : (freeOf K.b (y + z) a').1.1 = YMFlow.Lib.Misc.tl (coarseZ K.b y) (freeOf K.b z a').1.1 := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [freeOf, CellIdx.link, YMFlow.Lib.Misc.tl, coarseZ]; ring
  have h := dirDeriv_shift K W0 y ![(freeOf K.b 0 a).1.1, (freeOf K.b z a').1.1]
    ![lieBasis N a.1.2.2, lieBasis N a'.1.2.2]
  unfold critHessZ
  rw [h1, h2]
  refine Eq.trans (congrArg (fun es => dirDeriv _ 0 es _) (funext fun i => ?_)) h
  fin_cases i <;> rfl

/-! ## Exponential decay -/

/-- The action with the terms `exp(c d(X)/2) a_X`, of the rate `c/2`. -/
private def expW (W : LocalTerms N c Cj) : LocalTerms N (c / 2) Cj where
  c_pos := half_pos W.c_pos
  a X := fun U => Real.exp (c / 2 * dOrigin X) * W.a X U
  dep X := fun U V h => by simp only [W.dep X U V h]
  smooth X := fun U => contDiffAt_const.mul (W.smooth X U)
  gauge X := fun g U => by simp only [W.gauge X g U]
  summable j := by
    refine le_trans (ENNReal.tsum_le_tsum fun X => ?_) (W.summable j)
    refine (mul_le_mul_right (YMFlow.Lib.OneStep.cNorm_smul_le (W.smooth X) _ j) _).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    have h : ((‖Real.exp (c / 2 * dOrigin X)‖₊ : NNReal) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (c / 2 * dOrigin X)) :=
      Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [h, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

/-- A bilinear form at two unit vectors. -/
private theorem contract_le (S : Finset (Link ℤ)) (p : Pt ℤ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => S → Lie N) ℝ) (e x : Link ℤ) {v w : Lie N} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) : |T ![rv S p e v, rv S p x w]| ≤ ‖T‖ := by
  refine (abs_T2_le T _ _).trans ?_
  have h1 := (norm_rv_le S p e v).trans hv
  have h2 := (norm_rv_le S p x w).trans hw
  calc ‖T‖ * ‖rv S p e v‖ * ‖rv S p x w‖ ≤ ‖T‖ * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg T)) h2 (norm_nonneg _) (by positivity)
    _ = ‖T‖ := by ring

/-- It vanishes unless both links lie in the translate of `S`. -/
private theorem contract_zero (S : Finset (Link ℤ)) (p : Pt ℤ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => S → Lie N) ℝ) (e x : Link ℤ) (v w : Lie N)
    (h : ¬ (((e.1 - p, e.2) : Link ℤ) ∈ S ∧ ((x.1 - p, x.2) : Link ℤ) ∈ S)) : T ![rv S p e v, rv S p x w] = 0 := by
  rcases not_and_or.1 h with h | h
  · rw [rv_eq_zero _ _ _ _ h]; exact T.map_coord_zero (0 : Fin 2) (by simp)
  · rw [rv_eq_zero _ _ _ _ h]; exact T.map_coord_zero (1 : Fin 2) (by simp)

private theorem hess_expW (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) :
    iteratedFDeriv ℝ 2 (chart ((expW W).a S) S 1) 0 =
      Real.exp (c / 2 * dOrigin S) • iteratedFDeriv ℝ 2 (chart (W.a S) S 1) 0 := by
  have h : chart ((expW W).a S) S 1 = Real.exp (c / 2 * dOrigin S) • chart (W.a S) S 1 := rfl
  rw [h]
  exact iteratedFDeriv_const_smul_apply ((W.smooth S 1).of_le (WithTop.coe_le_coe.2 le_top))

/-- The second derivative of one term, with the exponential weight. -/
private theorem norm_hess_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj) (S : Finset (Link ℤ)),
    ‖iteratedFDeriv ℝ 2 (chart (W.a S) S 1) 0‖ ≤
      C * ((1 + (dOrigin S : ℝ)) ^ 8 * (cNorm ((expW W).a S) S 2).toReal) * Real.exp (-(c / 2 * dOrigin S)) := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := wterm_bound (N := N) (c := c / 2) (Cj := Cj) 0 2
  refine ⟨C, hC, fun W S => ?_⟩
  have h := (hb (expW W) S 1 ![] 0 (by rw [norm_zero]; exact hδ) 2 le_rfl).2
  rw [phiT_nil, hess_expW, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

/-- One term of the action, with the exponential weight. -/
private theorem W_term_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj) (e x : Link ℤ) (v w : Lie N), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    ∀ q : Pt ℤ × Finset (Link ℤ),
      |iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x w]| ≤
        C * wq (expW W) 2 8 e q * Real.exp (-(c / 2 * ldist e x)) := by
  obtain ⟨C, hC, hb⟩ := norm_hess_le (N := N) (c := c) (Cj := Cj)
  refine ⟨C, hC, fun W e x v w hv hw q => ?_⟩
  have h0 := mul_nonneg hC (wq_nonneg (expW W) 2 8 e q)
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((x.1 - q.1, x.2) : Link ℤ) ∈ q.2
  swap
  · rw [contract_zero _ _ _ _ _ _ _ h, abs_zero]
    exact mul_nonneg h0 (Real.exp_pos _).le
  have hd : (ldist e x : ℝ) ≤ dOrigin q.2 := by
    exact_mod_cast YMFlow.Lib.Resolvent.ldist_le_dOrigin (e := e) (e' := x) ⟨q, h⟩
  have hw' : wq (expW W) 2 8 e q = (1 + (dOrigin q.2 : ℝ)) ^ 8 * (cNorm ((expW W).a q.2) q.2 2).toReal := if_pos h.1
  refine (contract_le _ _ _ e x hv hw).trans ((hb W q.2).trans ?_)
  rw [← hw']
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd (half_pos W.c_pos).le))) h0

/-- One term of the coupling: finite range. -/
private theorem rho_term_le (K : Construction N ε) {ν : ℝ} (hν : 0 ≤ ν) (f e x : Link ℤ) (v w : Lie N) (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (XB K) 1) 0
        ![rv (XB K) (coarseZ K.b f.1) e v, rv (XB K) (coarseZ K.b f.1) x w]| ≤
      (∑ i, ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖) * Real.exp (ν * (2 * (K.R₀ * K.b : ℕ))) *
        Real.exp (-(ν * ldist e x)) := by
  set T := iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (XB K) 1) 0 with hT
  have hS : 0 ≤ ∑ i, ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h0 : 0 ≤ (∑ i, ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖) * Real.exp (ν * (2 * (K.R₀ * K.b : ℕ))) *
      Real.exp (-(ν * ldist e x)) := mul_nonneg (mul_nonneg hS (Real.exp_pos _).le) (Real.exp_pos _).le
  by_cases h : ((e.1 - coarseZ K.b f.1, e.2) : Link ℤ) ∈ XB K ∧ ((x.1 - coarseZ K.b f.1, x.2) : Link ℤ) ∈ XB K
  swap
  · rwa [contract_zero _ _ T _ _ _ _ h, abs_zero]
  obtain ⟨he, hx⟩ := h
  have hd : ldist e x ≤ 2 * (K.R₀ * K.b) := by
    have h1 : pdist (e.1 - coarseZ K.b f.1) 0 ≤ K.R₀ * K.b := (YMFlow.Lib.Misc.mem_ball_iff _ e.2 _).2 he
    have h2 : pdist (x.1 - coarseZ K.b f.1) 0 ≤ K.R₀ * K.b := (YMFlow.Lib.Misc.mem_ball_iff _ x.2 _).2 hx
    have h3 := YMFlow.Lib.LatticeSym.pdist_triangle (e.1 - coarseZ K.b f.1) 0 (x.1 - coarseZ K.b f.1)
    rw [YMFlow.Lib.LatticeSym.pdist_comm' 0] at h3
    have h4 : pdist (e.1 - coarseZ K.b f.1) (x.1 - coarseZ K.b f.1) = ldist e x := by
      simp only [ldist, pdist, Pi.sub_apply, sub_sub_sub_cancel_right]
    omega
  have hd' : (ldist e x : ℝ) ≤ 2 * (K.R₀ * K.b : ℕ) := by exact_mod_cast hd
  have hT1 := contract_le (XB K) (coarseZ K.b f.1) T e x hv hw
  have hT2 : ‖T‖ ≤ ∑ i, ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ f.2)
  rw [mul_assoc, ← Real.exp_add]
  refine (hT1.trans hT2).trans (le_mul_of_one_le_right hS (Real.one_le_exp ?_))
  nlinarith

/-- The second derivative at the flat field between two links, for a fixed first link. -/
private theorem critHess_link_le (K : Construction N ε) (W0 : LocalAction N c Cj) (p : FreeLinkZ K.b N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p' : FreeLinkZ K.b N,
      |critHessZ K W0 1 1 p p'| ≤ A * Real.exp (-(c / 2 * ldist p.1.1 p'.1.1)) := by
  obtain ⟨C, hC, hW⟩ := W_term_le (N := N) (c := c) (Cj := Cj)
  have hν := (half_pos W0.c_pos).le
  set M := (∑ i, ‖iteratedFDeriv ℝ 2 (chart (gρ K 1 i) (XB K) 1) 0‖) * Real.exp (c / 2 * (2 * (K.R₀ * K.b : ℕ)))
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  have hs := (summable_wq (expW W0.toLocalTerms) 2 8 p.1.1).mul_left C
  have hs0 : ∀ q, 0 ≤ C * wq (expW W0.toLocalTerms) 2 8 p.1.1 q := fun q => mul_nonneg hC (wq_nonneg _ _ _ _ _)
  refine ⟨∑' q, C * wq (expW W0.toLocalTerms) 2 8 p.1.1 q + (Fbox p.1.1 (K.R₀ * K.b)).card * M,
    add_nonneg (tsum_nonneg hs0) (mul_nonneg (Nat.cast_nonneg _) hM), fun p' => ?_⟩
  have hb : ∀ α : LieIdx N, ‖lieBasis N α‖ ≤ 1 := fun α => ((lieBasis N).orthonormal.1 α).le
  have h := hess_flat K W0 p.1.1 (lieBasis N p.1.2) p'.1
  have e : critHessZ K W0 1 1 p p' = _ := h
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← tsum_mul_right, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hs.mul_right _).hasSum fun q => hW W0.toLocalTerms _ _ _ _ (hb _) (hb _) q
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun f _ => rho_term_le K hν f _ _ _ _ (hb _) (hb _)

/-- **The second derivative at the flat field decays exponentially** in the distance of the cells. -/
theorem critHess_decay (K : Construction N ε) (W0 : LocalAction N c Cj) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 ≤ C' ∧ ∀ (z : Pt ℤ) (a a' : FreeIdx K.b N),
      |critHessZ K W0 1 1 (freeOf K.b 0 a) (freeOf K.b z a')| ≤ C' * Real.exp (-(c' * pdist z 0)) := by
  choose A hA0 hA using fun a : FreeIdx K.b N => critHess_link_le K W0 (freeOf K.b 0 a)
  have hb := YMFlow.Lib.Misc.K_b_pos K
  refine ⟨c / 2, ∑ a, A a, half_pos W0.c_pos, Finset.sum_nonneg fun a _ => hA0 a, fun z a a' => ?_⟩
  have h1 := YMFlow.Lib.LatticeSym.pdist_cellZ_le hb (freeOf K.b 0 a).1.1.1 (freeOf K.b z a').1.1.1
  rw [cellZ_freeOf K.b hb, cellZ_freeOf K.b hb, YMFlow.Lib.LatticeSym.pdist_comm'] at h1
  have h2 : (pdist z 0 : ℝ) ≤ ldist (freeOf K.b 0 a).1.1 (freeOf K.b z a').1.1 := by exact_mod_cast h1
  refine (hA a _).trans (mul_le_mul (Finset.single_le_sum (fun a _ => hA0 a) (Finset.mem_univ a))
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 (half_pos W0.c_pos).le))) (Real.exp_pos _).le
    (Finset.sum_nonneg fun a _ => hA0 a))

/-! ## `G0` -/

/-- `[t⁰]` of the second derivative at `Ũ^{(t)}` is the second derivative at the flat field. -/
theorem hessCoefT_zero (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (p p' : FreeLinkZ K.b N) :
    hessCoefT K W0 X 0 p p' = critHessZ K W0 1 1 p p' := by
  unfold hessCoefT
  rw [taylorCoeff_zero_eq, YMFlow.Lib.Laplace.magField_zero, magTilde_zero]

/-- **`G0` exists if the symbol of the second derivative at the flat field is invertible.** -/
theorem exists_treeInv0 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hu : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => (cellKer (critHessZ K W0 1 1)).toC 0 0 z) k)) :
    ∃ G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ, IsTreeInv0 K W0 X G0 := by
  obtain ⟨G, hG⟩ := exists_invExpZ (YMFlow.Lib.Misc.K_b_pos K) (critHess_shift K W0) (critHess_decay K W0) hu
  refine ⟨G, ?_⟩
  unfold IsTreeInv0
  simp only [hessCoefT_zero]
  exact hG

end YMFlow.M3.Proofs.Ends
