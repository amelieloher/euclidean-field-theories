module

public import YMFlow.M3.Proofs.Generator.Lev13
public import YMFlow.M3.Proofs.Generator.Loc
public import YMFlow.M3.Proofs.Generator.Emb
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Laplace.Laplace08
public import Mathlib.Data.Matrix.Basis

/-!
# l.generator, helper: `𝒦` at `t = 0` on the coarse lattice
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Laplace YMFlow.M3

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem eval_zero {S S' : Type} (F : TKer N S S') (s : S) (s' : S') : F.eval 0 s s' = F 0 s s' := by
  unfold TKer.eval
  rw [Fin.sum_univ_three]; simp

theorem DD0_sg (e : Link ℤ) (x : Pt ℤ) : DD0 N e x = YMFlow.Lib.Taylor.sg e x • (1 : LieEnd N) := by
  unfold DD0 YMFlow.Lib.Taylor.sg
  rw [sub_smul]
  simp only [eq_comm (a := x), ite_smul, one_smul, zero_smul]

theorem Dker0_zero (X : Lie N) : Dker0 X 0 = DD0 N := by
  funext e x
  rw [YMFlow.Lib.SUChart.Dker0_apply]
  funext α β
  show taylorCoeff 0 (fun t => YMFlow.Lib.SUChart.Dmat X t e x α β) = _
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  have h1 : YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Laplace.th1 e * 0) = 1 := by
    rw [mul_zero, YMFlow.Lib.SUChart.ex, zero_smul, NormedSpace.exp_zero]
  rw [YMFlow.Lib.SUChart.Dmat, YMFlow.Lib.Misc.Upsilon_zero, h1, one_mul]
  simp only [ite_smul, one_smul, zero_smul]; rfl

/-- The part `𝒟𝒟*`. -/
theorem DDs_apply (X : Lie N) (e e' : Link ℤ) : (Dker0 X).mul (Dker0 X).adj 0 e e' = DDs e e' • (1 : LieEnd N) := by
  rw [Lib.Resolvent.mul_at_zero]
  show Lib.Resolvent.pp (Dker0 X 0) (aj (Dker0 X 0)) e e' = _
  rw [Dker0_zero, DD0_mul]
  have hne : e.1 ≠ e.tgt := fun h => YMFlow.Lib.Misc.unit_ne_zero e.2 (by simpa [Link.tgt] using h)
  have e1 : YMFlow.Lib.Taylor.sg e e.1 = -1 := by unfold YMFlow.Lib.Taylor.sg; rw [if_neg hne, if_pos rfl]; norm_num
  have e2 : YMFlow.Lib.Taylor.sg e e.tgt = 1 := by unfold YMFlow.Lib.Taylor.sg; rw [if_pos rfl, if_neg hne.symm]; norm_num
  show (DD0 N e' e.tgt).transpose - (DD0 N e' e.1).transpose = _
  rw [DD0_sg, DD0_sg, DDs, Finset.sum_pair hne, e1, e2, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, ← sub_smul]
  congr 1; ring

/-- `𝒦` at `t = 0` and the coefficient of the Fourier series. -/
theorem K_cf (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (α β : LieIdx N) :
    Kker W X 0 e e' α β = cf W X 0 e e' α β - DDs e e' * (1 : LieEnd N) α β := by
  have h := cf_eq_tc W hX 0 e e' α β
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, YMFlow.Lib.Taylor.taylorCoeff_zero_eq, TKer.frame,
    YMFlow.Lib.Misc.Upsilon_zero, one_mul, eval_zero] at h
  rw [← h]
  show _ = (Kker W X 0 e e' α β + (Dker0 X).mul (Dker0 X).adj 0 e e' α β) - _
  rw [DDs_apply]
  exact (add_sub_cancel_right _ _).symm

theorem DDs_sg (f e : Link ℤ) : DDs f e = YMFlow.Lib.Taylor.sg e f.tgt - YMFlow.Lib.Taylor.sg e f.1 := by
  have hne : f.1 ≠ f.tgt := fun h => YMFlow.Lib.Misc.unit_ne_zero f.2 (by simpa [Link.tgt] using h)
  have e1 : YMFlow.Lib.Taylor.sg f f.1 = -1 := by unfold YMFlow.Lib.Taylor.sg; rw [if_neg hne, if_pos rfl]; norm_num
  have e2 : YMFlow.Lib.Taylor.sg f f.tgt = 1 := by unfold YMFlow.Lib.Taylor.sg; rw [if_pos rfl, if_neg hne.symm]; norm_num
  rw [DDs, Finset.sum_pair hne, e1, e2]; ring

theorem aff_DDs (f : Link ℤ) (l : Dir) (A : ℝ) (B : (Dir → ℝ) →L[ℝ] ℝ) :
    HasSum (fun e => YMFlow.Lib.OneStep.wv l e * DDs f e * (A + B (midpt f - midpt e))) 0 := by
  have h := (YMFlow.Lib.Laplace.hasSum_sg l f.tgt fun e => A + B (midpt f - midpt e)).sub (YMFlow.Lib.Laplace.hasSum_sg l f.1 fun e => A + B (midpt f - midpt e))
  have e1 : ∀ x : Pt ℤ, (A + B (midpt f - midpt (x - unit l, l))) - (A + B (midpt f - midpt (x, l))) = B (Pi.single l 1) := by
    intro x
    rw [add_sub_add_left_eq_sub, ← map_sub]
    congr 1
    simp only [midpt]
    rw [ptR_sub', ptR_unit]; abel
  rw [e1, e1, sub_self] at h
  refine h.congr_fun fun e => ?_
  rw [DDs_sg]; ring

theorem clm_sum (B : (Dir → ℝ) →L[ℝ] ℝ) (v : Dir → ℝ) : B v = ∑ a, v a * B (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (Pi.single a (v a) : Dir → ℝ) = v a • Pi.single a 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]

theorem aff_cf (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (f : Link ℤ) (β : LieIdx N) (l : Dir) (A : ℝ)
    (B : (Dir → ℝ) →L[ℝ] ℝ) : HasSum (fun e => YMFlow.Lib.OneStep.wv l e * cf (Fd.Winf 0).toLocalTerms X 0 f e β β *
      (A + B (midpt f - midpt e))) 0 := by
  obtain ⟨h0, h1, -⟩ := mom_real Fd hX β f.2 l
  rw [← (shEquiv f.1).hasSum_iff]
  have h2 := (h0.mul_right A).add (hasSum_sum (s := Finset.univ) fun a _ => (h1 a).mul_right (B (Pi.single a 1)))
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at h2
  refine h2.congr_fun fun e => ?_
  show YMFlow.Lib.OneStep.wv l e * cf (Fd.Winf 0).toLocalTerms X 0 f (YMFlow.Lib.Misc.tl f.1 e) β β *
    (A + B (YMFlow.Lib.Misc.dv f (YMFlow.Lib.Misc.tl f.1 e))) = _
  rw [cf_shift _ hX, YMFlow.Lib.Laplace.dv_shift, clm_sum B, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem ti_DD0 : TI lkL lkP (DD0 N) := fun u e x => by
  show (if (lkL.sh u e).tgt = lkP.sh u x then (1 : LieEnd N) else 0) - (if (lkL.sh u e).1 = lkP.sh u x then 1 else 0) =
    (if e.tgt = x then 1 else 0) - if e.1 = x then 1 else 0
  have e1 : lkP.sh u x = x + u := rfl
  have e2 : (lkL.sh u e).1 = e.1 + u := rfl
  have e3 : (lkL.sh u e).tgt = e.tgt + u := by
    show e.1 + u + unit e.2 = e.1 + unit e.2 + u
    abel
  simp only [e1, e2, e3, add_left_inj]

theorem ti_K (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : TI lkL lkL (Kker W X 0) := by
  have h1 : ∀ e e' : Link ℤ, cf W X 0 e e' = cf W X 0 (eO e.2) (YMFlow.Lib.Misc.tl (-e.1) e') := fun e e' => by
    rw [← cf_shift W hX]; congr 1; simp [YMFlow.Lib.Misc.tl]
  have h2 : TI lkL lkL fun e e' => DDs e e' • (1 : LieEnd N) := by
    have e1 : (fun e e' => DDs e e' • (1 : LieEnd N)) = Lib.Resolvent.pp (DD0 N) (aj (DD0 N)) := by
      funext e e'
      rw [← DDs_apply X, Lib.Resolvent.mul_at_zero]
      show Lib.Resolvent.pp (Dker0 X 0) (aj (Dker0 X 0)) e e' = _
      rw [Dker0_zero]
    rw [e1]; exact ti_DD0.pp ti_DD0.aj
  intro u e e'
  funext α β
  have h3 : DDs (lkL.sh u e) (lkL.sh u e') * (1 : LieEnd N) α β = DDs e e' * (1 : LieEnd N) α β :=
    congrFun (congrFun (h2 u e e') α) β
  have h4 : YMFlow.Lib.Misc.tl (-(lkL.sh u e).1) (lkL.sh u e') = YMFlow.Lib.Misc.tl (-e.1) e' := by
    show ((e'.1 + u + -(e.1 + u), e'.2) : Link ℤ) = (e'.1 + -e.1, e'.2)
    congr 1; abel
  rw [K_cf W hX, K_cf W hX, h3, h1, h1 e e', h4]
  rfl

theorem n3_order0 {κ κ' : JSpace} (F : TKer N κ.Ty κ'.Ty) (p : κ.Ty × LieIdx N) (q : κ'.Ty × LieIdx N) :
    n3 (tl (z0 (F 0)).lab p q) ≤ n3 (tl F.lab p q) := by
  rw [n3_z0]
  show |F 0 p.1 q.1 p.2 q.2| ≤ |F 0 p.1 q.1 p.2 q.2| + |F 1 p.1 q.1 p.2 q.2| + |F 2 p.1 q.1 p.2 q.2|
  have := abs_nonneg (F 1 p.1 q.1 p.2 q.2)
  have := abs_nonneg (F 2 p.1 q.1 p.2 q.2)
  linarith

theorem lo_order0 {κ κ' : JSpace} {F : TKer N κ.Ty κ'.Ty} (h : LT 1 κ κ' F) : Lo κ κ' (F 0) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨m, E, hE, hb⟩ := h.1 k
    exact ⟨m, E, hE, fun p q => (mul_le_mul_of_nonneg_right (n3_order0 F p q)
      (pow_nonneg (zero_le_one.trans (wS_one_le _ _)) _)).trans (hb p q)⟩
  · obtain ⟨m, E, hE, hb⟩ := h.2 k
    exact ⟨m, E, hE, fun p q => (mul_le_mul_of_nonneg_right (n3_order0 F q p)
      (pow_nonneg (zero_le_one.trans (wS_one_le _ _)) _)).trans (hb p q)⟩

theorem gr_order0 {κ κ' : JSpace} {F : TKer N κ.Ty κ'.Ty} (h : GT 1 κ κ' F) : Gr κ κ' (F 0) := by
  obtain ⟨m, E, hE, hb⟩ := h
  exact ⟨m, E, hE, fun p q => (n3_order0 F p q).trans (hb p q)⟩

theorem lo_K (W : LocalTerms N c Cj) (X : Lie N) : Lo .coarseL .coarseL (Kker W X 0) :=
  lo_order0 (κ := .coarseL) (κ' := .coarseL) (YMFlow.Lib.Ward.ll_Kker W X)

theorem cf_off (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) {α β : LieIdx N} (h : α ≠ β) :
    cf (Fd.Winf 0).toLocalTerms X 0 e e' α β = 0 := by
  have h1 := cc_offdiag Fd hX e'.2 e h e'
  rw [YMFlow.Lib.Laplace.cc, YMFlow.Lib.OneStep.wv, if_pos rfl, one_mul] at h1
  exact_mod_cast h1

theorem K_row (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (f : Link ℤ) (α β : LieIdx N) :
    Summable fun e => |Kker (Fd.Winf 0).toLocalTerms X 0 f e α β| * (1 + ‖midpt f - midpt e‖) ^ 2 := by
  have h1 := YMFlow.Lib.Taylor.summable_dom_weight (Fd.Winf 0).toLocalTerms f 2
  have h2 : Summable fun e => |DDs f e| * (1 + ‖midpt f - midpt e‖) ^ 2 :=
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL f.tgt ∪ YMFlow.Lib.Misc.sL f.1) fun e he => by
      rw [Finset.mem_union, not_or] at he
      rw [DDs_sg, YMFlow.Lib.Taylor.sg_eq_zero he.1, YMFlow.Lib.Taylor.sg_eq_zero he.2, sub_zero, abs_zero, zero_mul]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e => ?_) (h1.add h2)
  rw [← add_mul, K_cf _ hX]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · exact YMFlow.Lib.Taylor.abs_tcM_Phi_le _ hX f e (by norm_num) α β
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp

/-- **`𝒦` at `t = 0`.** -/
theorem kk_K (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (hs : (Kker (Fd.Winf 0).toLocalTerms X).adj = Kker (Fd.Winf 0).toLocalTerms X) :
    KK (Kker (Fd.Winf 0).toLocalTerms X 0) := by
  set K0 := Kker (Fd.Winf 0).toLocalTerms X 0 with hK0
  have sy : aj K0 = K0 := congrFun hs 0
  have sy' : ∀ e f γ β, K0 e f γ β = K0 f e β γ := fun e f γ β => (congrFun (congrFun (congrFun (congrFun sy e) f) γ) β).symm
  have ti := ti_K (N := N) (Fd.Winf 0).toLocalTerms hX
  refine ⟨⟨⟨∑ p : Dir × LieIdx N × LieIdx N, ∑' e, |K0 (eO p.1) e p.2.1 p.2.2| * (1 + ‖midpt (eO p.1) - midpt e‖) ^ 2,
    Finset.sum_nonneg fun p _ => tsum_nonneg fun e => by positivity, fun f γ β => ?_⟩, fun f γ β l A B => ?_⟩,
    lo_K _ X, sy, ti⟩
  · simp only [sy' _ f γ β]
    refine ⟨K_row Fd hX f β γ, ?_⟩
    rw [← (shEquiv f.1).tsum_eq]
    refine le_trans (le_of_eq (tsum_congr fun e => ?_)) (Finset.single_le_sum (f := fun p : Dir × LieIdx N × LieIdx N =>
      ∑' e, |K0 (eO p.1) e p.2.1 p.2.2| * (1 + ‖midpt (eO p.1) - midpt e‖) ^ 2)
      (fun p _ => tsum_nonneg fun e => by positivity) (Finset.mem_univ (f.2, β, γ)))
    show |K0 f (YMFlow.Lib.Misc.tl f.1 e) β γ| * (1 + ‖YMFlow.Lib.Misc.dv f (YMFlow.Lib.Misc.tl f.1 e)‖) ^ 2 = _
    rw [YMFlow.Lib.Laplace.dv_shift]
    have h1 := ti f.1 (eO f.2) e
    have h2 : lkL.sh f.1 (eO f.2) = f := shL_eO f
    rw [h2] at h1
    rw [show K0 f (YMFlow.Lib.Misc.tl f.1 e) = K0 (eO f.2) e from h1]; rfl
  · by_cases h : β = γ
    · subst h
      have h1 := (aff_cf Fd hX f β l A B).sub (aff_DDs f l A B)
      rw [sub_zero] at h1
      refine h1.congr_fun fun e => ?_
      rw [sy', hK0, K_cf _ hX, Matrix.one_apply_eq]
      unfold YMFlow.Lib.OneStep.wv
      split_ifs <;> ring
    · refine hasSum_zero.congr_fun fun e => ?_
      rw [sy', hK0, K_cf _ hX, cf_off Fd hX f e h, Matrix.one_apply_ne h]; ring

/-- A matrix as a kernel. -/
def zZ (S : Type) [DecidableEq S] (Z : LieEnd N) : S → S → LieEnd N := fun s s' => if s = s' then Z else 0

theorem pp_zZ {S S' : Type} [DecidableEq S'] (F : S → S' → LieEnd N) (Z : LieEnd N) (s : S) (s' : S') :
    Lib.Resolvent.pp F (zZ S' Z) s s' = F s s' * Z := by
  unfold Lib.Resolvent.pp zZ
  refine (tsum_congr fun r => ?_).trans (tsum_ite_eq s' (fun _ => F s s' * Z))
  by_cases h : r = s'
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, mul_zero]

theorem zZ_pp {S S' : Type} [DecidableEq S] (F : S → S' → LieEnd N) (Z : LieEnd N) (s : S) (s' : S') :
    Lib.Resolvent.pp (zZ S Z) F s s' = Z * F s s' := by
  unfold Lib.Resolvent.pp zZ
  refine (tsum_congr fun r => ?_).trans (tsum_ite_eq s (fun _ => Z * F s s'))
  by_cases h : s = r
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

theorem lo_zZ (Z : LieEnd N) : Lo .coarseL .coarseL (zZ (Link ℤ) Z) := by
  refine ll_z0 (B := ∑ α, ∑ β, |Z α β|) (r := 0) (fun e e' α β => ?_) fun e e' hr => if_neg fun h => ?_
  · have h0 : |Z α β| ≤ ∑ α, ∑ β, |Z α β| :=
      (Finset.single_le_sum (f := fun β => |Z α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (f := fun α => ∑ β, |Z α β|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ α))
    by_cases h : e = e'
    · rw [zZ, if_pos h]; exact h0
    · rw [zZ, if_neg h]
      show |(0 : ℝ)| ≤ _
      rw [abs_zero]; exact (abs_nonneg _).trans h0
  · subst h
    rw [sub_self] at hr
    have h1 := Lib.Poly.enorm4_le (0 : Dir → ℝ)
    rw [norm_zero, mul_zero] at h1
    exact absurd hr (not_lt.2 h1)

theorem comm_inv {R : Type} [Ring R] {p z g u : R} (h1 : p * g = u) (h2 : g * p = u) (h3 : z * g = g * z)
    (h4 : u * z = z * u) : p * z * u = z * p * u := by
  have c1 : p * z * g = z * p * g := by rw [mul_assoc, h3, ← mul_assoc, h1, mul_assoc, h1, h4]
  rw [← h2, ← mul_assoc, ← mul_assoc, c1]

/-- A local kernel commutes with what commutes with its inverse. -/
theorem comm_tk {κ : JSpace} [DecidableEq κ.Ty] {P Z G : TKer N κ.Ty κ.Ty} (lP : LT 1 κ κ P) (lZ : LT 1 κ κ Z)
    (hG : GT 1 κ κ G) (sP : P.adj = P) (sG : G.adj = G) (h1 : P.mul G = TKer.one) (h2 : Z.mul G = G.mul Z) :
    P.mul Z = Z.mul P := by
  have b1 : oL 1 κ κ P * oG 1 κ κ G = oG 1 κ κ TKer.one := by rw [oLG_mul lP hG, h1]
  have b2 := congrArg Om.st b1
  rw [Om.st_mul, st_oG hG, st_oG LT.one.gt, st_oL lP, sP, sG, YMFlow.Lib.Resolvent.adj_one] at b2
  have b3 : oL 1 κ κ Z * oG 1 κ κ G = oG 1 κ κ G * oL 1 κ κ Z := by rw [oLG_mul lZ hG, oGL_mul hG lZ, h2]
  have b4 : oG 1 κ κ TKer.one * oL 1 κ κ Z = oL 1 κ κ Z * oG 1 κ κ TKer.one := by rw [oGu_l lZ, oGu_r lZ]
  have l1 := lP.mul lZ
  have l2 := lZ.mul lP
  have c := comm_inv b1 b2 b3 b4
  rw [oL_mul lP lZ, oL_mul lZ lP, oGu_r l1, oGu_r l2] at c
  exact oG_inj l1.gt l2.gt c

theorem z0_id (S : Type) [DecidableEq S] : z0 (id0 N S) = TKer.one := z0_one

/-- A local kernel with a scalar inverse of polynomial growth commutes with every matrix. -/
theorem comm_of_inv {p g : Link ℤ → Link ℤ → LieEnd N} (lp : Lo .coarseL .coarseL p) (hg : Gr .coarseL .coarseL g)
    (sp : aj p = p) (sg : aj g = g) (h1 : Lib.Resolvent.pp p g = id0 N (Link ℤ)) (hs : ∀ e e', ∃ r : ℝ, g e e' = r • (1 : LieEnd N))
    (Z : LieEnd N) : Lib.Resolvent.pp p (zZ (Link ℤ) Z) = Lib.Resolvent.pp (zZ (Link ℤ) Z) p := by
  have a1 : (z0 p).mul (z0 g) = TKer.one := by rw [z0_mul, h1, z0_id]
  have a2 : (z0 (zZ (Link ℤ) Z)).mul (z0 g) = (z0 g).mul (z0 (zZ (Link ℤ) Z)) := by
    rw [z0_mul, z0_mul]
    congr 1
    funext e e'
    rw [pp_zZ, zZ_pp]
    obtain ⟨r, hr⟩ := hs e e'
    rw [hr, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have key := comm_tk (κ := .coarseL) lp (lo_zZ Z) hg (by rw [z0_adj, sp]) (by rw [z0_adj, sg]) a1 a2
  rw [z0_mul, z0_mul] at key
  exact z0_inj key

/-- `𝒫 = 𝒦 + 𝒟𝒟*` at `t = 0` commutes with every matrix, since its inverse does. -/
theorem P_comm {W : LocalTerms N c Cj} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (h : IsFundSol W X G S) (Z : LieEnd N) (e e' : Link ℤ) :
    (Kker W X + (Dker0 X).mul (Dker0 X).adj) 0 e e' * Z = Z * (Kker W X + (Dker0 X).mul (Dker0 X).adj) 0 e e' := by
  obtain ⟨g1, -, -, -, g5, -, -, -, -, -, -, -, -, -, g15, -, -, -, -, -, -, -, -, g24, -⟩ := h.1 2 le_rfl
  have lK : LT 1 .coarseL .coarseL (Kker W X) := YMFlow.Lib.Ward.ll_Kker W X
  have lD : LT 1 .coarseL .coarseP (Dker0 X) := ll_Dker X
  have hg : GT 1 .coarseL .coarseL (G 2) := gg_of_poly g5
  have hP' : (Kker W X + (Dker0 X).mul (Dker0 X).adj).adj = Kker W X + (Dker0 X).mul (Dker0 X).adj := by
    rw [Lib.Resolvent.adj_add', (fund_KD h).2]
    exact congrArg _ (mul_adj_lg (κ := .coarseL) (κ' := .coarseP) (κ'' := .coarseL) lD lD.adj.gt)
  have a1 : Lib.Resolvent.pp ((Kker W X + (Dker0 X).mul (Dker0 X).adj) 0) (G 2 0) = id0 N (Link ℤ) := by
    rw [← Lib.Resolvent.mul_at_zero, g15]
    funext e e'
    show (if (0 : Fin 3) = 0 ∧ e = e' then (1 : LieEnd N) else 0) = if e = e' then 1 else 0
    simp only [true_and]
  have key := comm_of_inv (lo_order0 (κ := .coarseL) (κ' := .coarseL) (lK.add (lD.mul lD.adj)))
    (gr_order0 (κ := .coarseL) (κ' := .coarseL) hg) (congrFun hP' 0) (funext fun e => funext fun e' => (g1 0 e' e).symm) a1
    g24.2.2 Z
  have := congrFun (congrFun key e) e'
  rwa [pp_zZ, zZ_pp] at this

/-- `𝒦` at `t = 0` is scalar in the colours. -/
theorem K_scalar {W : LocalTerms N c Cj} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (h : IsFundSol W X G S) (e e' : Link ℤ) : ∃ r : ℝ, Kker W X 0 e e' = r • (1 : LieEnd N) := by
  classical
  have h1 : Kker W X 0 e e' ∈ Set.range (Matrix.scalar (LieIdx N)) := by
    refine Matrix.mem_range_scalar_of_commute_single fun i j _ => ?_
    have h2 := P_comm h (Matrix.single i j 1) e e'
    have h3 : (Kker W X + (Dker0 X).mul (Dker0 X).adj) 0 e e' = Kker W X 0 e e' + DDs e e' • (1 : LieEnd N) := by
      rw [← DDs_apply X]; rfl
    rw [h3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h2
    exact (add_right_cancel h2).symm
  obtain ⟨r, hr⟩ := h1
  exact ⟨r, by rw [← hr, Matrix.smul_one_eq_diagonal]; rfl⟩

end YMFlow.M3.Proofs.Generator
