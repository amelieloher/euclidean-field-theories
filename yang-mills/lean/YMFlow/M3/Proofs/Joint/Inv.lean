module

public import YMFlow.M3.Proofs.Joint.Ct
public import YMFlow.M3.Proofs.Joint.Mem

/-!
# x.joint: the inverse of a self-adjoint kernel which is coercive at `t = 0`

`gd_inv`: a self-adjoint kernel `L` of the class `YMFlow.Lib.Resolvent.Gd` (covariant, exponentially decaying in transport frames) whose
coefficient of `t⁰` is coercive has a self-adjoint two-sided inverse in `YMFlow.Lib.Resolvent.Gd` up to `t²`. The inverse at `t⁰` is that of
Combes and Thomas (`ct_inv`); its value in transport frames is the starting point of two Newton steps, after which the
residual is of order `t⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace}

/-! ## The order `t⁰` -/

/-- The kernel constant in `t`. -/
def cst {S S' : Type} (M : S → S' → LieEnd N) : TKer N S S' := fun n s s' => if n = 0 then M s s' else 0

theorem cst_zero {S S' : Type} (M : S → S' → LieEnd N) (s : S) (s' : S') : cst M 0 s s' = M s s' := if_pos rfl

theorem cst_adj {S : Type} {M : S → S → LieEnd N} (h : ∀ s s', (M s' s).transpose = M s s') :
    (cst M).adj = cst M := by
  funext n s s'
  unfold TKer.adj cst
  split_ifs
  · exact h s s'
  · exact Matrix.transpose_zero

theorem cst_mul_cst {S S' S'' : Type} (M : S → S' → LieEnd N) (M' : S' → S'' → LieEnd N) :
    (cst M).mul (cst M') = cst fun s s'' => ∑' s', M s s' * M' s' s'' := by
  funext n s s''
  fin_cases n <;> simp [TKer.mul, Fin.sum_univ_three, cst]

theorem fc_ord0 {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S) (s' : S') :
    fc X dS dS' F 0 s s' = F 0 s s' := by
  ext α β
  show taylorCoeff 0 (fun t => F.frame X dS dS' t s s' α β) = _
  simp [taylorCoeff, TKer.frame, YMFlow.Lib.Misc.Upsilon_zero, TKer.eval, Fin.sum_univ_three]

theorem ord0_shift (hb : 1 ≤ b) {L : TKer N κ.Ty κ'.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ' L) (u : Pt ℤ) (s : κ.Ty) (s' : κ'.Ty) :
    L 0 ((κ.sites b).shift u s) ((κ'.sites b).shift u s') = L 0 s s' := by
  have h := YMFlow.Lib.Resolvent.fc_shift (YMFlow.Lib.Resolvent.pos_shift κ hb)
    (YMFlow.Lib.Resolvent.pos_shift κ' hb) hL.mag hL.col u s s' 0
  rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, fc_ord0, fc_ord0] at h

/-- Exponential decay of the coefficient of `t⁰`. -/
theorem ord0_dec {L : TKer N κ.Ty κ'.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ' L) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ s s' α β,
    |L 0 s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s'))) := by
  obtain ⟨C, c, hC, hc, h⟩ := expDecay_iff.1 hL.dec
  refine ⟨C, c, hC, hc, fun s s' α β => (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans ?_⟩
  have := h 0 s s'
  rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, fc_ord0] at this

/-- The kernel which is `M` in transport frames. -/
theorem lead_cst_dec {M : κ.Ty → κ'.Ty → LieEnd N} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ s s' α β, |M s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s')))) :
    (YMFlow.Lib.Resolvent.leadK X b κ κ' (cst M)).ExpDecay X (κ.sites b) (κ'.sites b) := by
  refine ⟨C, c, hc, fun j s s' α β => ?_⟩
  have e := congrFun (congrFun (YMFlow.Lib.Resolvent.fc_leadK X b κ κ' (cst M) j s s') α) β
  have e1 : taylorCoeff j (fun t => (YMFlow.Lib.Resolvent.leadK X b κ κ' (cst M)).frame X (κ.sites b) (κ'.sites b)
      t s s' α β) = cst M j s s' α β := e
  rw [e1]
  unfold cst
  split_ifs
  · exact h s s' α β
  · rw [Matrix.zero_apply, abs_zero]; positivity

theorem lead_cst_ord0 (M : κ.Ty → κ'.Ty → LieEnd N) (s : κ.Ty) (s' : κ'.Ty) :
    YMFlow.Lib.Resolvent.leadK X b κ κ' (cst M) 0 s s' = M s s' := by
  have h := YMFlow.Lib.Resolvent.fc_leadK X b κ κ' (cst M) 0 s s'
  rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, fc_ord0, cst_zero] at h

/-- A decaying kernel constant in `t` is local. -/
theorem loc_cst {M : κ.Ty → κ'.Ty → LieEnd N} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ s s' α β, |M s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s')))) :
    YMFlow.Lib.Resolvent.Loc (κ.sites b) (κ'.sites b) (cst M) := by
  refine YMFlow.Lib.Resolvent.LL.of_le (YMFlow.Lib.Resolvent.ll_of_exp (lead_cst_dec (X := 0) hc hC h)) (fun p q => ?_) (fun p => YMFlow.Lib.Resolvent.wS_nonneg _ p)
    fun p => YMFlow.Lib.Resolvent.wS_nonneg _ p
  unfold n3
  simp only [YMFlow.Lib.Resolvent.tl_lab_apply, lead_cst_ord0]
  have e1 : cst M 1 p.1 q.1 = 0 := if_neg (by decide)
  have e2 : cst M 2 p.1 q.1 = 0 := if_neg (by decide)
  rw [e1, e2, cst_zero]
  simp only [Matrix.zero_apply, abs_zero, add_zero]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)

/-! ## Uniqueness -/

/-- A left and a right inverse of a local kernel agree. -/
theorem inv_unique {S : Type} [DecidableEq S] {dS : SiteData S} (hw : IsWt (wS (N := N) dS)) {A B L : TKer N S S}
    (hA : YMFlow.Lib.Resolvent.Loc dS dS A) (hL : YMFlow.Lib.Resolvent.Loc dS dS L) (hB : YMFlow.Lib.Resolvent.Loc dS dS B) (h1 : A.mul L = TKer.one) (h2 : L.mul B = TKer.one) :
    A = B := by
  rw [← YMFlow.Lib.Resolvent.mul_one' A, ← h2, ← YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hA.rd hw) hL (hB.cd hw).cg, h1, YMFlow.Lib.Resolvent.one_mul']

/-! ## The inverse at `t⁰` -/

/-- A labelling of sites and colours by links, comparable with the distance of the positions. -/
structure Code (κ : JSpace) (b : ℕ) (f : κ.Ty × LieIdx N → Link ℤ) (a : ℝ) : Prop where
  inj : Function.Injective f
  pos : 0 < a
  up : ∀ p q, (ldist (f p) (f q) : ℝ) ≤ a * enorm4 ((κ.sites b).pos p.1 - (κ.sites b).pos q.1) + a
  lo : ∀ p q, enorm4 ((κ.sites b).pos p.1 - (κ.sites b).pos q.1) ≤ a * ldist (f p) (f q) + a

/-- Coercivity of the coefficient of `t⁰` on the functions of finite support. -/
def Coer {S : Type} (L : TKer N S S) (m : ℝ) : Prop := ∀ (s : Finset (S × LieIdx N)) (v : S × LieIdx N → ℝ),
  m * ∑ p ∈ s, v p ^ 2 ≤ ∑ p ∈ s, v p * ∑ q ∈ s, L 0 p.1 q.1 p.2 q.2 * v q

private theorem exp_trade {C c a x y : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (ha : 0 < a) (h : y ≤ a * x + a) :
    C * Real.exp (-(c * x)) ≤ C * Real.exp c * Real.exp (-(c / a * y)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : c / a * y ≤ c / a * (a * x + a) := mul_le_mul_of_nonneg_left h (div_pos hc ha).le
  have h2 : c / a * (a * x + a) = c * x + c := by field_simp
  linarith

open scoped Classical in
/-- The scalar inverse at `t⁰`. -/
theorem exists_z (hCT : YMFlow.CombesThomas.Stmt) {f : κ.Ty × LieIdx N → Link ℤ} {a : ℝ} (hf : Code κ b f a)
    {L : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L) (hs : L.adj = L) {m : ℝ} (hm : 0 < m) (hco : Coer L m) :
    ∃ z : κ.Ty × LieIdx N → κ.Ty × LieIdx N → ℝ, (∀ p q, z p q = z q p) ∧
      (∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
        ∀ p q, |z p q| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos p.1 - (κ.sites b).pos q.1)))) ∧
      ∀ p q, ∑' r, L 0 p.1 r.1 p.2 r.2 * z r q = if p = q then 1 else 0 := by
  obtain ⟨C, c, hC, hc, hd⟩ := ord0_dec hL
  let e := Equiv.ofInjective f hf.inj
  have he : ∀ i : Set.range f, f (e.symm i) = i := fun i => Equiv.apply_ofInjective_symm hf.inj i
  have hsym : ∀ p q : κ.Ty × LieIdx N, L 0 p.1 q.1 p.2 q.2 = L 0 q.1 p.1 q.2 p.2 := fun p q => by
    conv_lhs => rw [← hs]
    rfl
  obtain ⟨z, h1, ⟨C', c', hC', hc', h2⟩, h3⟩ := ct_inv (I := Set.range f)
    (y := fun i j => L 0 (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2) (C := C * Real.exp c) (c := c / a) (m := m)
    hCT (fun i j => hsym _ _) (by positivity) (div_pos hc hf.pos)
    (fun i j => by
      refine (hd _ _ _ _).trans (exp_trade hC hc hf.pos ?_)
      have := hf.up (e.symm i) (e.symm j)
      rwa [he, he] at this) hm
    (fun s v => by
      have := hco (s.map e.symm.toEmbedding) fun p => v (e p)
      simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using this)
  refine ⟨fun p q => z (e p) (e q), fun p q => h1 _ _, ⟨C' * Real.exp c', c' / a, by positivity, div_pos hc' hf.pos,
    fun p q => (h2 _ _).trans (exp_trade hC' hc' hf.pos ?_)⟩, fun p q => ?_⟩
  · exact hf.lo p q
  · have := h3 (e p) (e q)
    rw [← e.tsum_eq] at this
    simp only [Equiv.symm_apply_apply, e.apply_eq_iff_eq] at this
    exact this

/-- The blocks of a scalar kernel. -/
def blk {S : Type} (z : S × LieIdx N → S × LieIdx N → ℝ) (s s' : S) : LieEnd N := fun α β => z (s, α) (s', β)

open scoped Classical in
/-- The inverse at `t⁰` as a kernel constant in `t`, with its symmetries. -/
theorem exists_t0 (hCT : YMFlow.CombesThomas.Stmt) (hb : 1 ≤ b) {f : κ.Ty × LieIdx N → Link ℤ} {a : ℝ}
    (hf : Code κ b f a) {L : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L) (hs : L.adj = L) {m : ℝ} (hm : 0 < m)
    (hco : Coer L m) : ∃ M : κ.Ty → κ.Ty → LieEnd N, (∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ s s' α β,
        |M s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s')))) ∧
      (cst (L 0)).mul (cst M) = TKer.one ∧ (cst M).mul (cst (L 0)) = TKer.one := by
  obtain ⟨z, h1, ⟨C, c, hC, hc, h2⟩, h3⟩ := exists_z hCT hf hL hs hm hco
  have hd : ∀ s s' α β, |blk z s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s'))) :=
    fun s s' α β => h2 _ _
  obtain ⟨C₀, c₀, hC₀, hc₀, hd₀⟩ := ord0_dec hL
  have hw := isWt_sites (N := N) hb κ
  have hnn : NN (cst (L 0)) (cst (blk z)) := YMFlow.Lib.Resolvent.nn_dg hw ((loc_cst hc₀ hC₀ hd₀).rd hw) ((loc_cst hc hC hd).cd hw).cg
  have e1 : (cst (L 0)).mul (cst (blk z)) = TKer.one := by
    rw [cst_mul_cst]
    funext n s s'
    by_cases hn : n = 0
    · subst hn
      rw [cst_zero]
      ext α β
      have hs0 := YMFlow.Lib.Resolvent.summable_mat_of_mulSummable hnn.mulSummable 0 0 s s'
      simp only [cst_zero] at hs0
      rw [YMFlow.Lib.Misc.mat_tsum_apply_real hs0]
      have h4 := h3 (s, α) (s', β)
      have hs1 : Summable fun r : κ.Ty × LieIdx N => L 0 s r.1 α r.2 * z r (s', β) := by
        have := hnn.pt 0 0 (s, α) (s', β)
        simp only [cst_zero] at this
        exact this
      rw [hs1.tsum_prod' fun _ => (hasSum_fintype _).summable] at h4
      simp only [tsum_fintype] at h4
      refine Eq.trans (tsum_congr fun r => ?_) (h4.trans ?_)
      · rfl
      · simp only [Prod.mk.injEq, TKer.one, true_and]
        by_cases h : s = s'
        · simp [h, Matrix.one_apply]
        · simp [h]
    · simp [cst, TKer.one, hn]
  refine ⟨blk z, ⟨C, c, hC, hc, hd⟩, e1, ?_⟩
  have h5 := congrArg TKer.adj e1
  have e2 : (cst (L 0)).adj = cst (L 0) := cst_adj fun s s' => congrFun (congrFun (congrFun hs 0) s) s'
  have e3 : (cst (blk z)).adj = cst (blk z) := cst_adj fun s s' => by ext α β; exact h1 _ _
  rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.adj_one, e2, e3] at h5

/-- The inverse at `t⁰` is invariant under the coarse translations. -/
theorem t0_shift (hb : 1 ≤ b) [DecidableEq κ.Ty] {L : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L)
    {M : κ.Ty → κ.Ty → LieEnd N} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hd : ∀ s s' α β, |M s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s'))))
    (h1 : (cst (L 0)).mul (cst M) = TKer.one) (h2 : (cst M).mul (cst (L 0)) = TKer.one) (u : Pt ℤ) (s s' : κ.Ty) :
    M ((κ.sites b).shift u s) ((κ.sites b).shift u s') = M s s' := by
  have hw := isWt_sites (N := N) hb κ
  obtain ⟨C₀, c₀, hC₀, hc₀, hd₀⟩ := ord0_dec hL
  set M' : κ.Ty → κ.Ty → LieEnd N := fun s s' => M ((κ.sites b).shift u s) ((κ.sites b).shift u s')
  have hp := YMFlow.Lib.Resolvent.pos_shift (b := b) κ hb u
  have hd' : ∀ s s' α β, |M' s s' α β| ≤
      C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s'))) := fun s s' α β => by
    have := hd ((κ.sites b).shift u s) ((κ.sites b).shift u s') α β
    rwa [hp, hp, add_sub_add_right_eq_sub] at this
  have h3 : (cst M').mul (cst (L 0)) = TKer.one := by
    rw [cst_mul_cst] at h2 ⊢
    funext n s s''
    have h4 := congrFun (congrFun (congrFun h2 n) ((κ.sites b).shift u s)) ((κ.sites b).shift u s'')
    have e : ∑' r, M ((κ.sites b).shift u s) r * L 0 r ((κ.sites b).shift u s'') =
        ∑' r, M' s r * L 0 r s'' := by
      rw [← (YMFlow.Lib.Resolvent.shiftEquiv κ b u).tsum_eq]
      refine tsum_congr fun r => ?_
      show M _ ((κ.sites b).shift u r) * L 0 ((κ.sites b).shift u r) _ = _
      rw [ord0_shift hb hL]
    simp only [cst, e, TKer.one, shift_inj] at h4 ⊢
    exact h4
  have h4 := inv_unique hw (loc_cst hc hC hd') (loc_cst hc₀ hC₀ hd₀) (loc_cst hc hC hd) h3 h1
  have h5 := congrFun (congrFun (congrFun h4 0) s) s'
  rwa [cst_zero, cst_zero] at h5

/-- The inverse at `t⁰` commutes with `ad_X`. -/
theorem t0_col (hb : 1 ≤ b) [DecidableEq κ.Ty] {L : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L)
    {M : κ.Ty → κ.Ty → LieEnd N} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hd : ∀ s s' α β, |M s s' α β| ≤ C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s'))))
    (h1 : (cst (L 0)).mul (cst M) = TKer.one) (h2 : (cst M).mul (cst (L 0)) = TKer.one) (s s' : κ.Ty) :
    Commute (M s s') (adMat X) := by
  have hw := isWt_sites (N := N) hb κ
  obtain ⟨C₀, c₀, hC₀, hc₀, hd₀⟩ := ord0_dec hL
  set D : TKer N κ.Ty κ.Ty := cst fun s s' => if s = s' then adMat X else 0
  have hDf : ∀ s, {s' | ∃ a, D a s s' ≠ 0}.Finite := fun s => (Set.finite_singleton s).subset fun s' ⟨a, ha⟩ => by
    by_contra h
    exact ha (by simp only [D, cst]; split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm h)
  have hDf' : ∀ s', {s | ∃ a, D a s s' ≠ 0}.Finite := fun s' => (Set.finite_singleton s').subset fun s ⟨a, ha⟩ => by
    by_contra h
    exact ha (by simp only [D, cst]; split_ifs with h1 h2 <;> first | rfl | exact absurd h2 h)
  have hl : ∀ F : κ.Ty → κ.Ty → LieEnd N, D.mul (cst F) = cst fun s s' => adMat X * F s s' := fun F => by
    rw [cst_mul_cst]
    congr 1; funext s s'
    rw [tsum_eq_single s fun r hr => by rw [if_neg (Ne.symm hr), Matrix.zero_mul], if_pos rfl]
  have hr : ∀ F : κ.Ty → κ.Ty → LieEnd N, (cst F).mul D = cst fun s s' => F s s' * adMat X := fun F => by
    rw [cst_mul_cst]
    congr 1; funext s s'
    rw [tsum_eq_single s' fun r hr => by rw [if_neg hr, Matrix.mul_zero], if_pos rfl]
  have hLo := loc_cst (κ := κ) (κ' := κ) hc₀ hC₀ hd₀
  have hMo := loc_cst (κ := κ) (κ' := κ) hc hC hd
  have hD : YMFlow.Lib.Resolvent.Loc (κ.sites b) (κ.sites b) D := by
    refine loc_cst one_pos (YMFlow.Lib.Taylor.mx_nonneg (adMat X)) fun s s' α β => ?_
    by_cases h : s = s'
    · rw [if_pos h]
      have h0 : -(1 * enorm4 ((κ.sites b).pos s - (κ.sites b).pos s')) ≥ 0 := by
        have := pos_eq_le (congrArg (κ.sites b).pos h); linarith
      exact (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (le_mul_of_one_le_right (YMFlow.Lib.Taylor.mx_nonneg _) (Real.one_le_exp h0))
    · rw [if_neg h, Matrix.zero_apply, abs_zero]
      exact mul_nonneg (YMFlow.Lib.Taylor.mx_nonneg _) (Real.exp_pos _).le
  have hDL : D.mul (cst (L 0)) = (cst (L 0)).mul D := by
    rw [hl, hr]
    congr 1; funext s s'
    exact hL.col 0 s s'
  have key : (cst M).mul D = D.mul (cst M) := by
    calc (cst M).mul D = (cst M).mul (D.mul ((cst (L 0)).mul (cst M))) := by rw [h1, YMFlow.Lib.Resolvent.mul_one']
      _ = (cst M).mul ((D.mul (cst (L 0))).mul (cst M)) := by
          rw [YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hD.rd hw) hLo (hMo.cd hw).cg]
      _ = ((cst M).mul (cst (L 0))).mul (D.mul (cst M)) := by
          rw [hDL, YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hLo.rd hw) hD (hMo.cd hw).cg,
            YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hMo.rd hw) hLo ((hD.mul hw hw hw hMo).cd hw).cg]
      _ = D.mul (cst M) := by rw [h2, YMFlow.Lib.Resolvent.one_mul']
  rw [hl, hr] at key
  have h5 := congrFun (congrFun (congrFun key 0) s) s'
  rwa [cst_zero, cst_zero] at h5

/-! ## The Newton steps -/

/-- One Newton step squares the residual. -/
theorem newton (hb : 1 ≤ b) [DecidableEq κ.Ty] {L S : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L) (hS : YMFlow.Lib.Resolvent.Gd X b κ κ S) :
    ∃ S', YMFlow.Lib.Resolvent.Gd X b κ κ S' ∧
      TKer.one - L.mul S' = (TKer.one - L.mul S).mul (TKer.one - L.mul S) := by
  have hLS := (Gd.mul (hF := hL)) hb hS
  have h1 : YMFlow.Lib.Resolvent.Gd X b κ κ (TKer.one : TKer N κ.Ty κ.Ty) := gd_one hb κ
  have hR := (Gd.sub (hF := h1)) hLS
  refine ⟨S + S.mul (TKer.one - L.mul S), (Gd.add (hF := hS)) ((Gd.mul (hF := hS)) hb hR), ?_⟩
  rw [YMFlow.Lib.Resolvent.mul_addF ((Gd.nn (hF := hL)) hb hS).mulSummable ((Gd.nn (hF := hL)) hb ((Gd.mul (hF := hS)) hb hR)).mulSummable, ← (Gd.assoc (hF := hL)) hb hS hR,
    YMFlow.Lib.Resolvent.sub_mul_of _ _ _ ((Gd.nn (hF := h1)) hb hR).mulSummable ((Gd.nn (hF := hLS)) hb hR).mulSummable, YMFlow.Lib.Resolvent.one_mul']
  abel

/-- The square of a kernel which vanishes below the order `k` vanishes below the order `2k`. -/
theorem sq_ord {S : Type} {R : TKer N S S} {k : ℕ} (h : ∀ n : Fin 3, (n : ℕ) < k → ∀ s s', R n s s' = 0) (n : Fin 3)
    (hn : (n : ℕ) < 2 * k) (s s' : S) : (R.mul R) n s s' = 0 := by
  unfold TKer.mul
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hac
  · rcases Nat.lt_or_ge (a : ℕ) k with ha | ha
    · simp [h a ha]
    · simp [h c (by omega)]
  · rfl

/-- **The inverse of a coercive self-adjoint kernel of the class `YMFlow.Lib.Resolvent.Gd`.** -/
theorem gd_inv (hCT : YMFlow.CombesThomas.Stmt) (hb : 1 ≤ b) [DecidableEq κ.Ty] {f : κ.Ty × LieIdx N → Link ℤ} {a : ℝ}
    (hf : Code κ b f a) {L : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L) (hs : L.adj = L) {m : ℝ} (hm : 0 < m)
    (hco : Coer L m) :
    ∃ S : TKer N κ.Ty κ.Ty, YMFlow.Lib.Resolvent.Gd X b κ κ S ∧ S.adj = S ∧ L.mul S = TKer.one ∧ S.mul L = TKer.one := by
  obtain ⟨M, ⟨C, c, hC, hc, hd⟩, h1, h2⟩ := exists_t0 hCT hb hf hL hs hm hco
  have h1' : (cst (L 0)).mul (cst M) = TKer.one := by convert h1
  have h2' : (cst M).mul (cst (L 0)) = TKer.one := by convert h2
  have hcol : ∀ j s s', Commute (cst M j s s') (adMat X) := fun j s s' => by
    unfold cst; split_ifs
    · exact t0_col hb hL hC hc hd h1' h2' s s'
    · exact Commute.zero_left _
  have hS₀ : YMFlow.Lib.Resolvent.Gd X b κ κ (YMFlow.Lib.Resolvent.leadK X b κ κ (cst M)) :=
    ⟨YMFlow.Lib.Resolvent.commMagnetic_leadK hb _ hcol fun j u s s' => by
      unfold cst; rw [t0_shift hb hL hC hc hd h1' h2'],
      YMFlow.Lib.Resolvent.commColourX_leadK _ hcol, lead_cst_dec hc hC hd⟩
  have hR₀ : ∀ n : Fin 3, (n : ℕ) < 1 → ∀ s s',
      (TKer.one - L.mul (YMFlow.Lib.Resolvent.leadK X b κ κ (cst M)) : TKer N κ.Ty κ.Ty) n s s' = 0 := fun n hn s s' => by
    have hn0 : n = 0 := Fin.ext (by simpa using hn)
    subst hn0
    have h3 := congrFun (congrFun (congrFun h1' 0) s) s'
    rw [cst_mul_cst, cst_zero] at h3
    show TKer.one 0 s s' - (L.mul _) 0 s s' = 0
    rw [mul_zero_apply, ← h3, sub_eq_zero]
    exact tsum_congr fun r => by rw [lead_cst_ord0]
  obtain ⟨S₁, hS₁, e₁⟩ := newton hb hL hS₀
  obtain ⟨S₂, hS₂, e₂⟩ := newton hb hL hS₁
  have hR₁ := fun n hn => sq_ord hR₀ n hn
  rw [← e₁] at hR₁
  have hR₂ := fun n hn => sq_ord hR₁ n hn
  rw [← e₂] at hR₂
  have e3 : L.mul S₂ = TKer.one := by
    refine (sub_eq_zero.1 ?_).symm
    funext n s s'
    exact hR₂ n (by omega) s s'
  have e4 : S₂.adj.mul L = TKer.one := by
    have := congrArg TKer.adj e3
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.adj_one, hs] at this
  have e5 : S₂.adj = S₂ := inv_unique (isWt_sites hb κ) (Gd.loc (h := ((Gd.adj (hF := hS₂)) hb))) (Gd.loc (h := hL)) (Gd.loc (h := hS₂)) e4 e3
  exact ⟨S₂, hS₂, e5, e3, by rwa [e5] at e4⟩

/-! ## The inversion -/

theorem pos_inv (κ : JSpace) (s : κ.Ty) : (κ.sites b).pos ((κ.sites b).inv s) = -(κ.sites b).pos s := by
  have hl := YMFlow.Lib.Misc.pos_inv_link
  have hf : ∀ e : Link ℤ, (fineLinkSites b).pos ((fineLinkSites b).inv e) = -(fineLinkSites b).pos e := fun e =>
    (congrArg (fun v => (b : ℝ)⁻¹ • v) (hl e)).trans (smul_neg _ _)
  cases κ with
  | joint => rcases s with e | e
             · exact hf e
             · exact hl e
  | fineL => exact hf s
  | coarseL => exact hl s
  | fineP => exact (congrArg (fun v => (b : ℝ)⁻¹ • v) (YMFlow.Lib.Misc.pos_inv_pt s)).trans (smul_neg _ _)
  | coarseP => exact YMFlow.Lib.Misc.pos_inv_pt s

/-- The image of a kernel under the inversion. -/
def conjI (κ κ' : JSpace) (b : ℕ) (F : TKer N κ.Ty κ'.Ty) : TKer N κ.Ty κ'.Ty := fun n s s' =>
  ((κ.sites b).invSign s * (κ'.sites b).invSign s') • F n ((κ.sites b).inv s) ((κ'.sites b).inv s')

theorem conjI_eq {F : TKer N κ.Ty κ'.Ty} (h : F.CommInversion (κ.sites b) (κ'.sites b)) : conjI κ κ' b F = F := by
  funext n s s'; exact h n s s'

theorem conjI_mul (F : TKer N κ.Ty κ₀.Ty) (G : TKer N κ₀.Ty κ'.Ty) :
    conjI κ κ' b (F.mul G) = (conjI κ κ₀ b F).mul (conjI κ₀ κ' b G) := by
  funext n s s''
  unfold conjI TKer.mul
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [← (invE κ₀ b).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun s' => ?_
  show _ • (F a _ ((κ₀.sites b).inv s') * G c ((κ₀.sites b).inv s') _) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := invSign_sq (b := b) κ₀ s'
  linear_combination (-(κ.sites b).invSign s * (κ'.sites b).invSign s'') * this

theorem abs_invSign (κ : JSpace) (s : κ.Ty) : |(κ.sites b).invSign s| = 1 := by
  have h := invSign_sq (b := b) κ s
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg ((κ.sites b).invSign s)]

theorem wS_inv (κ : JSpace) (p : κ.Ty × LieIdx N) : wS (κ.sites b) ((κ.sites b).inv p.1, p.2) = wS (κ.sites b) p := by
  unfold wS
  rw [pos_inv, YMFlow.Lib.Taylor.enorm4_neg]

theorem loc_conjI {F : TKer N κ.Ty κ'.Ty} (h : YMFlow.Lib.Resolvent.Loc (κ.sites b) (κ'.sites b) F) :
    YMFlow.Lib.Resolvent.Loc (κ.sites b) (κ'.sites b) (conjI κ κ' b F) := by
  have e : ∀ p q, n3 (tl (conjI κ κ' b F).lab p q) =
      n3 (tl F.lab ((κ.sites b).inv p.1, p.2) ((κ'.sites b).inv q.1, q.2)) := fun p q => by
    have : tl (conjI κ κ' b F).lab p q = ((κ.sites b).invSign p.1 * (κ'.sites b).invSign q.1) •
      tl F.lab ((κ.sites b).inv p.1, p.2) ((κ'.sites b).inv q.1, q.2) := rfl
    rw [this, n3_smul, abs_mul, abs_invSign, abs_invSign, one_mul, one_mul]
  constructor
  · intro k
    obtain ⟨k', C, hC, h1⟩ := h.1 k
    refine ⟨k', C, hC, fun p q => ?_⟩
    have := h1 ((κ.sites b).inv p.1, p.2) ((κ'.sites b).inv q.1, q.2)
    rw [wS_inv, wS_inv] at this
    simp only [e]
    exact this
  · intro k
    obtain ⟨k', C, hC, h1⟩ := h.2 k
    refine ⟨k', C, hC, fun p q => ?_⟩
    have := h1 ((κ'.sites b).inv p.1, p.2) ((κ.sites b).inv q.1, q.2)
    rw [wS_inv, wS_inv] at this
    simp only [e]
    exact this

/-- The inverse of a kernel commuting with the inversion commutes with the inversion. -/
theorem ci_of_inv (hb : 1 ≤ b) [DecidableEq κ.Ty] {L S : TKer N κ.Ty κ.Ty} (hL : YMFlow.Lib.Resolvent.Gd X b κ κ L)
    (hS : YMFlow.Lib.Resolvent.Gd X b κ κ S) (hLi : L.CommInversion (κ.sites b) (κ.sites b)) (h1 : L.mul S = TKer.one)
    (h2 : S.mul L = TKer.one) : S.CommInversion (κ.sites b) (κ.sites b) := by
  have h3 : (conjI κ κ b S).mul L = TKer.one := by
    have := congrArg (conjI κ κ b) h2
    rwa [conjI_mul, conjI_eq hLi, conjI_eq (ci_one (inv_inv_sites κ) (invSign_sq κ))] at this
  have h4 := inv_unique (isWt_sites hb κ) (loc_conjI (Gd.loc (h := hS))) (Gd.loc (h := hL)) (Gd.loc (h := hS)) h3 h1
  exact fun n s s' => congrFun (congrFun (congrFun h4 n) s) s'

/-! ## The labelling of the fine links and points -/

/-- The number which codes the colours. -/
def Mc (N : ℕ) : ℕ := Fintype.card (LieIdx N) + 1

/-- The point `Mx + k(α)e₀`. -/
def codeP (x : Pt ℤ) (α : LieIdx N) : Pt ℤ := fun i =>
  (Mc N : ℤ) * x i + if i = 0 then ((Fintype.equivFin (LieIdx N) α : ℕ) : ℤ) else 0

theorem codeP_inj {x y : Pt ℤ} {α β : LieIdx N} (h : codeP x α = codeP y β) : x = y ∧ α = β := by
  have hM : (0 : ℤ) < Mc N := by unfold Mc; positivity
  have ha : ∀ α : LieIdx N, ((Fintype.equivFin (LieIdx N) α : ℕ) : ℤ) < Mc N := fun α => by
    have := (Fintype.equivFin (LieIdx N) α).2
    unfold Mc; omega
  have h0 := congrFun h 0
  simp only [codeP, if_true] at h0
  have h1 : x 0 = y 0 := by
    have e1 := congrArg (· / (Mc N : ℤ)) h0
    simp only [Int.mul_add_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (ha _), add_zero] at e1
    exact e1
  refine ⟨funext fun i => ?_, ?_⟩
  · by_cases hi : i = 0
    · rw [hi, h1]
    · have := congrFun h i
      simp only [codeP, if_neg hi, add_zero] at this
      exact mul_left_cancel₀ hM.ne' this
  · rw [h1] at h0
    have h2 : (Fintype.equivFin (LieIdx N) α : ℕ) = Fintype.equivFin (LieIdx N) β := by omega
    exact (Fintype.equivFin (LieIdx N)).injective (Fin.ext h2)

theorem codeP_dist (x y : Pt ℤ) (α β : LieIdx N) :
    (pdist (codeP x α) (codeP y β) : ℝ) ≤ Mc N * ‖ptR x - ptR y‖ + Mc N ∧
      ‖ptR x - ptR y‖ ≤ pdist (codeP x α) (codeP y β) + 1 := by
  have hM : (1 : ℝ) ≤ Mc N := by unfold Mc; push_cast; linarith [(Nat.cast_nonneg (Fintype.card (LieIdx N)) : (0 : ℝ) ≤ _)]
  have hk : ∀ α : LieIdx N, ((Fintype.equivFin (LieIdx N) α : ℕ) : ℝ) < Mc N := fun α => by
    have := (Fintype.equivFin (LieIdx N) α).2
    exact_mod_cast (by unfold Mc; omega : (Fintype.equivFin (LieIdx N) α : ℕ) < Mc N)
  -- one coordinate
  have hc : ∀ i, |((codeP x α i - codeP y β i : ℤ) : ℝ) - Mc N * (ptR x i - ptR y i)| ≤ Mc N := fun i => by
    have h1 := hk α
    have h2 := hk β
    have h3 : (0 : ℝ) ≤ (Fintype.equivFin (LieIdx N) α : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (Fintype.equivFin (LieIdx N) β : ℕ) := Nat.cast_nonneg _
    unfold codeP ptR
    rw [abs_le]
    split_ifs <;> push_cast <;> constructor <;> nlinarith
  have hcab : ∀ i, ((CoordAbs.cabs (codeP x α i - codeP y β i) : ℕ) : ℝ) = |((codeP x α i - codeP y β i : ℤ) : ℝ)| :=
    fun i => by
      show ((Int.natAbs _ : ℕ) : ℝ) = _
      rw [Nat.cast_natAbs, Int.cast_abs]
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => CoordAbs.cabs (codeP x α i - codeP y β i)
    have e : pdist (codeP x α) (codeP y β) = CoordAbs.cabs (codeP x α i - codeP y β i) := hi
    rw [e, hcab]
    have h5 : |ptR x i - ptR y i| ≤ ‖ptR x - ptR y‖ := norm_le_pi_norm (ptR x - ptR y) i
    have h6 := abs_sub_abs_le_abs_sub ((codeP x α i - codeP y β i : ℤ) : ℝ) (Mc N * (ptR x i - ptR y i))
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Mc N)] at h6
    have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ Mc N)
    linarith [hc i]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h5 : ((CoordAbs.cabs (codeP x α i - codeP y β i) : ℕ) : ℝ) ≤ pdist (codeP x α) (codeP y β) := by
      exact_mod_cast Finset.le_sup (f := fun i => CoordAbs.cabs (codeP x α i - codeP y β i)) (Finset.mem_univ i)
    rw [hcab] at h5
    have h6 := abs_sub_abs_le_abs_sub (Mc N * (ptR x i - ptR y i)) ((codeP x α i - codeP y β i : ℤ) : ℝ)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Mc N), abs_sub_comm (Mc N * (ptR x i - ptR y i))] at h6
    have h7 := hc i
    by_contra h8
    rw [not_le] at h8
    nlinarith [(Nat.cast_nonneg (pdist (codeP x α) (codeP y β)) : (0 : ℝ) ≤ _)]

/-- The comparison of the distances for positions near `b⁻¹x`. -/
theorem code_aux (hb : 1 ≤ b) {x y : Pt ℤ} {v w : Dir → ℝ} (h : ‖(v - w) - (ptR x - ptR y)‖ ≤ 1) (α β : LieIdx N) :
    (pdist (codeP x α) (codeP y β) : ℝ) ≤ 4 * Mc N * b * enorm4 ((b : ℝ)⁻¹ • v - (b : ℝ)⁻¹ • w) + 4 * Mc N * b ∧
      enorm4 ((b : ℝ)⁻¹ • v - (b : ℝ)⁻¹ • w) ≤ 4 * Mc N * b * pdist (codeP x α) (codeP y β) + 4 * Mc N * b := by
  obtain ⟨h1, h2⟩ := codeP_dist x y α β
  have hM : (1 : ℝ) ≤ Mc N := by unfold Mc; push_cast; linarith [(Nat.cast_nonneg (Fintype.card (LieIdx N)) : (0 : ℝ) ≤ _)]
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hMb : (1 : ℝ) ≤ Mc N * b := one_le_mul_of_one_le_of_one_le hM hb1
  rw [← smul_sub, YMFlow.Lib.Misc.enorm4_smul (inv_nonneg.2 hb0.le)]
  have h3 := Lib.Poly.norm_le_enorm4 (v - w)
  have h4 := YMFlow.Lib.Poly.enorm4_le (v - w)
  have h5 : ‖ptR x - ptR y‖ ≤ ‖v - w‖ + 1 := by
    have := norm_sub_norm_le (ptR x - ptR y) (v - w)
    rw [norm_sub_rev (ptR x - ptR y) (v - w)] at this
    linarith
  have h6 : ‖v - w‖ ≤ ‖ptR x - ptR y‖ + 1 := by linarith [norm_sub_norm_le (v - w) (ptR x - ptR y)]
  have hE := YMFlow.Lib.Misc.enorm4_nonneg (v - w)
  have hp : (0 : ℝ) ≤ pdist (codeP x α) (codeP y β) := Nat.cast_nonneg _
  constructor
  · have e : 4 * Mc N * b * ((b : ℝ)⁻¹ * enorm4 (v - w)) = 4 * (Mc N * enorm4 (v - w)) := by field_simp
    rw [e]
    have h7 : (Mc N : ℝ) * ‖ptR x - ptR y‖ ≤ Mc N * (enorm4 (v - w) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h8 : 0 ≤ (Mc N : ℝ) * enorm4 (v - w) := mul_nonneg (by linarith) hE
    nlinarith
  · have h7 : (b : ℝ)⁻¹ * enorm4 (v - w) ≤ enorm4 (v - w) := mul_le_of_le_one_left hE (inv_le_one_of_one_le₀ hb1)
    nlinarith [mul_le_mul_of_nonneg_right hMb hp]

theorem code_fineP (hb : 1 ≤ b) : Code (N := N) .fineP b (fun p => (codeP p.1 p.2, 0)) (4 * Mc N * b) where
  inj p q h := by
    obtain ⟨h1, h2⟩ := codeP_inj (congrArg Prod.fst h)
    exact Prod.ext h1 h2
  pos := by
    have : 0 < Mc N := by unfold Mc; positivity
    positivity
  up p q := (code_aux hb (by rw [sub_self, norm_zero]; exact zero_le_one) p.2 q.2).1
  lo p q := (code_aux hb (by rw [sub_self, norm_zero]; exact zero_le_one) p.2 q.2).2

theorem code_fineL (hb : 1 ≤ b) : Code (N := N) .fineL b (fun p => (codeP p.1.1 p.2, p.1.2)) (4 * Mc N * b) := by
  have h : ∀ e e' : Link ℤ, ‖(midpt e - midpt e') - (ptR e.1 - ptR e'.1)‖ ≤ 1 := fun e e' => by
    have e1 : (midpt e - midpt e') - (ptR e.1 - ptR e'.1) =
        (1 / 2 : ℝ) • Pi.single e.2 1 - (1 / 2 : ℝ) • Pi.single e'.2 1 := by unfold midpt; abel
    have e2 : ∀ i : Dir, ‖(1 / 2 : ℝ) • (Pi.single i 1 : Dir → ℝ)‖ ≤ 1 / 2 := fun i => by
      rw [norm_smul, Pi.norm_single]; norm_num
    rw [e1]
    exact (norm_sub_le _ _).trans (by linarith [e2 e.2, e2 e'.2])
  refine ⟨fun p q h => ?_, ?_, fun p q => (code_aux hb (h _ _) p.2 q.2).1, fun p q => (code_aux hb (h _ _) p.2 q.2).2⟩
  · obtain ⟨h1, h2⟩ := codeP_inj (congrArg Prod.fst h)
    have h3 : p.1.2 = q.1.2 := (Prod.ext_iff.1 h).2
    exact Prod.ext (Prod.ext h1 h3) h2
  · have : 0 < Mc N := by unfold Mc; positivity
    positivity

end YMFlow.M3.Proofs.Joint
