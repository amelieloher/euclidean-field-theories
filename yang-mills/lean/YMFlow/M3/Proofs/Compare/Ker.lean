module

public import YMFlow.M3.Proofs.Compare.Tv7
public import YMFlow.M3.Proofs.Compare.Loc3
public import YMFlow.M3.Proofs.Compare.Assoc
public import YMFlow.M3.Proofs.Compare.McL
public import YMFlow.Lib.LatticeSym.XT1

/-!
# l.compare: the kernels of the composed lines

The identity on the slots (`idK`), `𝓘₀` (`i0K`) and `𝒟` (`dK`) as vertices with two slots, and the lines as matrices over the
slots.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.SUChart (Ex)

variable {N : ℕ} {b : ℕ}

open Classical in
/-- The identity on the slots. -/
@[expose] def idK (s : Fin 2 → JSlot N) : T3 := if s 0 = s 1 then 1 else 0

theorem idK_eq {s : Fin 2 → JSlot N} (h : s 0 = s 1) : idK s = 1 := if_pos h

theorem idK_ne {s : Fin 2 → JSlot N} (h : s 0 ≠ s 1) : idK s = 0 := if_neg h

theorem idK_site {s : Fin 2 → JSite} (h : s 0 ≠ s 1) (α : Fin 2 → LieIdx N) : idK (fun r => (s r, α r)) = 0 :=
  idK_ne fun e => h (Prod.mk.inj e).1

open Classical in
theorem idK_col {s : Fin 2 → JSite} (h : s 0 = s 1) (α : Fin 2 → LieIdx N) :
    idK (fun r => (s r, α r)) = if α 0 = α 1 then 1 else 0 := by
  by_cases e : α 0 = α 1
  · rw [if_pos e]; exact idK_eq (Prod.ext h e)
  · rw [if_neg e]; exact idK_ne fun q => e (Prod.mk.inj q).2

theorem vok_idK (hb : 0 < b) (X : Lie N) : VOk X (jointSiteSites b) fun _ : Unit => idK where
  cv _ u s α := by
    classical
    have hF := sok_jointSite hb
    by_cases h : s 0 = s 1
    · have h' : (fun r => (jointSiteSites b).shift u (s r)) 0 = (fun r => (jointSiteSites b).shift u (s r)) 1 :=
        congrArg ((jointSiteSites b).shift u) h
      rw [idK_col h', sum_fin2]
      have e := congrFun (congrFun (eM_transpose_mul X u ((jointSiteSites b).pos (s 0))) (α 0)) (α 1)
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      rw [← e]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · refine Eq.trans ?_ (congrArg (_ * ·) ((idK_col h ![a, a]).trans (if_pos rfl)).symm)
        rw [mul_one, Fin.prod_univ_two, ← h]
        rfl
      · intro c _ hc
        exact (congrArg (_ * ·) ((idK_col h ![a, c]).trans (if_neg fun q => hc q.symm))).trans (mul_zero _)
      · exact fun q => absurd (Finset.mem_univ _) q
    · have h' : (fun r => (jointSiteSites b).shift u (s r)) 0 ≠ (fun r => (jointSiteSites b).shift u (s r)) 1 := fun q => h (by
        have := congrArg ((jointSiteSites b).shift (-u)) q
        rwa [hF.neg, hF.neg] at this)
      rw [idK_site h']
      exact (Finset.sum_eq_zero fun β _ => by rw [idK_site h, mul_zero]).symm
  rot _ x s α := by
    classical
    by_cases h : s 0 = s 1
    · rw [idK_col h, sum_fin2]
      have e : (Ex X x).transpose * Ex X x = 1 := by
        rw [YMFlow.Lib.SUChart.Ex_transpose, ← YMFlow.Lib.SUChart.Ex_add, neg_add_cancel, YMFlow.Lib.SUChart.Ex_zero]
      have e := congrFun (congrFun e (α 0)) (α 1)
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      have e2 : (if α 0 = α 1 then (1 : T3) else 0) = (if α 0 = α 1 then (1 : ℝ) else 0) • (1 : T3) := by split_ifs <;> simp
      rw [e2, ← e, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · refine Eq.trans (congrArg ((∏ r, Ex X x (![a, a] r) (α r)) • ·) ((idK_col h ![a, a]).trans (if_pos rfl))) ?_
        rw [Fin.prod_univ_two]
        rfl
      · intro c _ hc
        exact (congrArg (_ • ·) ((idK_col h ![a, c]).trans (if_neg fun q => hc q.symm))).trans (smul_zero _)
      · exact fun q => absurd (Finset.mem_univ _) q
    · rw [idK_site h]
      exact Finset.sum_eq_zero fun β _ => by rw [idK_site h, smul_zero]
  dec := by
    refine ⟨1, one_pos, fun r₀ s₀ => ⟨1, fun _ s α hs r => ?_⟩⟩
    rw [one_mul]
    by_cases h : s 0 = s 1
    · have e : s r = s₀ := by
        rw [← hs]
        fin_cases r <;> fin_cases r₀ <;> first | rfl | exact h | exact h.symm
      rw [e, sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero]
      unfold idK
      split_ifs
      · exact n3_one_T3.le
      · rw [n3_zero]; exact zero_le_one
    · rw [idK_site h, n3_zero]; exact (Real.exp_pos _).le

/-! ## The kernel `𝓘₀` -/

/-- The coarse points among the sites. -/
@[expose] def jcp (b : ℕ) (y : Pt ℤ) : JSite := .inr (coarseZ b y)

theorem jcp_inj (hb : 0 < b) : Function.Injective (jcp b) := Sum.inr_injective.comp (Lib.LatticeSym.coarseZ_inj hb)

theorem one_T3_le : ∀ n : Fin 3, |(1 : T3) n| ≤ 1
  | 0 => by rw [T3.one_apply0, abs_one]
  | 1 => by rw [T3.one_apply1, abs_zero]; exact zero_le_one
  | 2 => by rw [T3.one_apply2, abs_zero]; exact zero_le_one

section Izero

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

open Classical in
/-- The frame of `𝓘₀`. -/
@[expose] def i0F (b : ℕ) (_ : ℝ) (x y : Pt ℤ) : LieEnd N := if cellBaseZ b x = coarseZ b y then 1 else 0

theorem izero_eq : IzeroKer K X = TKer.ofFrame X (finePtSites K.b) ptSites (i0F K.b) := by
  funext n x y α β
  show (if cellBaseZ K.b x = coarseZ K.b y then _ else _) = taylorCoeff n fun t => (Upsilon X t ((finePtSites K.b).pos x) (ptR y) * i0F K.b t x y : LieEnd N) α β
  unfold i0F
  by_cases h : cellBaseZ K.b x = coarseZ K.b y
  · simp only [if_pos h, mul_one]
  · simp only [if_neg h, mul_zero]
    exact (YMFlow.Lib.Taylor.taylorCoeff_zero_fun n).symm

theorem smM_i0F (b : ℕ) (x y : Pt ℤ) : YMFlow.Lib.Taylor.SmM fun t => i0F (N := N) b t x y := fun _ _ => contDiff_const

theorem comm_i0F (b : ℕ) (t : ℝ) (x y : Pt ℤ) : Commute (i0F b t x y) (adMat X) := by
  unfold i0F
  split_ifs
  · exact Commute.one_left _
  · exact Commute.zero_left _

theorem i0_dist (hb : 0 < b) {x y : Pt ℤ} (h : cellBaseZ b x = coarseZ b y) : enorm4 ((finePtSites b).pos x - ptR y) ≤ 2 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  refine (YMFlow.Lib.Misc.enorm4_le_of zero_le_one fun i => ?_).trans (by norm_num)
  have h1 : (b : ℤ) * (x i / b) = b * y i := congrFun h i
  have h2 := Int.emod_add_mul_ediv (x i) b
  have h3 : ((x i : ℤ) : ℝ) = ((x i % b : ℤ) : ℝ) + b * y i := by rw [h1] at h2; exact_mod_cast h2.symm
  have h4 : (0 : ℝ) ≤ ((x i % b : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg _ hb'.ne'
  have h5 : ((x i % b : ℤ) : ℝ) ≤ b := by exact_mod_cast (Int.emod_lt_of_pos (x i) hb').le
  show |(b : ℝ)⁻¹ * (x i : ℝ) - (y i : ℝ)| ≤ 1
  rw [h3, mul_add, inv_mul_cancel_left₀ hbR.ne', add_sub_cancel_right, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hbR, mul_one]
  exact h5

/-- `𝓘₀` as a vertex with two slots. -/
@[expose] def i0K : (Fin 2 → JSlot N) → T3 := kSlots Sum.inr (jcp K.b) (tl (IzeroKer K X).lab)

theorem vok_i0K : VOk X (jointSiteSites K.b) fun _ : Unit => i0K K X := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hbR : (K.b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  refine vok_kernel (F := fun _ : Unit => IzeroKer K X) (dS := finePtSites K.b) (dS' := ptSites) (sok_jointSite hb) Sum.inr_injective (jcp_inj hb)
    (fun _ => rfl) (fun y => ?_) (fun _ _ => rfl) (fun u y => ?_) (fun _ => ?_) (fun _ => ?_) ?_
  · exact pos_coarse hb y
  · refine congrArg Sum.inr (funext fun i => ?_)
    show (K.b : ℤ) * y i + (K.b : ℤ) * u i = (K.b : ℤ) * (y i + u i)
    ring
  · rw [izero_eq]
    refine YMFlow.Lib.Torus.commMagnetic_ofFrame (sok_finePts hb).pos YMFlow.Lib.Torus.shiftPos_pt (smM_i0F K.b) (comm_i0F X K.b) fun t u x y => ?_
    unfold i0F
    have e : (cellBaseZ K.b ((finePtSites K.b).shift u x) = coarseZ K.b (ptSites.shift u y)) ↔ (cellBaseZ K.b x = coarseZ K.b y) := by
      have hb' : (K.b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
      have e1 : cellBaseZ K.b ((finePtSites K.b).shift u x) = cellBaseZ K.b x + coarseZ K.b u := funext fun i => by
        show (K.b : ℤ) * ((x i + K.b * u i) / K.b) = K.b * (x i / K.b) + K.b * u i
        rw [Int.add_mul_ediv_left _ _ hb', mul_add]
      have e2 : coarseZ K.b (ptSites.shift u y) = coarseZ K.b y + coarseZ K.b u := funext fun i => mul_add _ _ _
      rw [e1, e2, add_left_inj]
    simp only [e]
  · rw [izero_eq]
    exact YMFlow.Lib.Torus.commColourX_ofFrame _ _ (smM_i0F K.b) (comm_i0F X K.b)
  · refine ⟨Real.exp 2, 1, one_pos, fun _ n x y α β => ?_⟩
    rw [izero_eq]
    have h1 := congrFun (congrFun (YMFlow.Lib.Taylor.tcM_frame_ofFrame X (finePtSites K.b) ptSites (i0F K.b) x y (smM_i0F K.b x y) n) α) β
    refine (congrArg abs h1).le.trans ?_
    show |taylorCoeff n fun t => i0F K.b t x y α β| ≤ _
    unfold i0F
    by_cases h : cellBaseZ K.b x = coarseZ K.b y
    · simp only [if_pos h]
      have h2 := i0_dist hb h
      have h3 : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(1 * enorm4 ((finePtSites K.b).pos x - ptSites.pos y))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : enorm4 ((finePtSites K.b).pos x - ptSites.pos y) ≤ 2 := h2
        linarith
      refine le_trans ?_ h3
      rw [← tT_apply, tT_const]
      show |((1 : LieEnd N) α β • (1 : T3)) n| ≤ 1
      rw [Matrix.one_apply]
      split_ifs
      · rw [one_smul]
        exact one_T3_le n
      · simp
    · simp only [if_neg h]
      refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      exact (congrArg abs (YMFlow.Lib.Taylor.taylorCoeff_zero_fun n)).trans abs_zero

end Izero

end YMFlow.M3.Proofs.Compare
