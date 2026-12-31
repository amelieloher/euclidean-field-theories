module

public import YMFlow.M3.Proofs.Graphs.NPi
public import YMFlow.M3.Proofs.Graphs.Transp
public import YMFlow.M3.Proofs.Graphs.RotB

/-!
# x.graphs, stage 6m: the inverse in the tree gauge at `Ũ^{(t)}`

The recursion `treeInvCoef` of `𝒢^𝒯` in powers of `t` is solved by the inverse `mGT` of the fine lattice in the rotated coordinates
(`tree_T`): the second derivative at `Ũ^{(t)}` is the rotated one (`hess_T`), the rotations are the identity at `t = 0` and preserve
the links of the tree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ}

theorem tsum_free {b : ℕ} {f : FLab N → ℝ} (h : ∀ l, inTree b l.1 → f l = 0) : ∑' p : FreeLinkZ b N, f p.1 = ∑' l, f l :=
  tsum_subtype_eq_of_support_subset (s := {l : FLab N | ¬ inTree b l.1}) fun l hl q => hl (h l q)

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

theorem sub_mn {A B : WTy} (f g : A ⟶ B) (a : A.ι) (b : B.ι) (n : Fin 3) : (f - g).m a b n = f.m a b n - g.m a b n := by rw [sub_m]; rfl

theorem tsum_scal {Y : Type} {f : Y → ℝ} (h : Sm fun y => f y • (1 : T3)) : ∑' y, f y • (1 : T3) = (∑' y, f y) • (1 : T3) :=
  T3.ext fun n => by
    rw [T3.tsum_apply h.summable, T3.smul_apply, ← tsum_mul_right]
    rfl

/-- The rotation of the links. -/
def mR : Fw N ⟶ Fw N := mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X

theorem mR_l : tr' (mR K X) ≫ mR K X = 𝟙 _ := mRt_l _ _ _
theorem mR_r : mR K X ≫ tr' (mR K X) = 𝟙 _ := mRt_r _ _ _

/-- A matrix in the rotated coordinates. -/
theorem rot_m (A : Fw N ⟶ Fw N) (i j : FLab N) : (tr' (mR K X) ≫ A ≫ mR K X).m i j =
    ∑ β, ∑ γ, Rt K.b X i.1 β i.2 * Rt K.b X j.1 γ j.2 * A.m (i.1, β) (j.1, γ) := by
  refine (tr_mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X (A ≫ mR K X) j i).trans (Finset.sum_congr rfl fun β _ => ?_)
  refine (congrArg _ (comp_mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X A (i.1, β) j)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem mf_mR : mf N K.b ≫ mR K X = mR K X ≫ mf N K.b := hom_ext (funext fun i => funext fun j => by
  rw [mf, pr_comp, comp_pr]
  have h : (mR K X).m i j ≠ 0 → i.1 = j.1 := fun h => by
    by_contra q
    exact h (Um_off id (fun e : Link ℤ => qE X (cLk K.b e)) i j q)
  by_cases e : i.1 = j.1
  · rw [e]
  · have : (mR K X).m i j = 0 := by_contra fun q => e (h q)
    rw [this, ite_self, ite_self])

/-- The second derivative at `Ũ^{(t)}`. -/
def mH : Fw N ⟶ Fw N := tr' (mR K X) ≫ mK K W0 X ≫ mR K X

theorem hess_T (H : HaarChart N) (p p' : FreeLinkZ K.b N) (n : Fin 3) : (mH K W0 X).m p.1 p'.1 n = hessCoefT K W0 X n p p' := by
  have h1 := tr_phi K W0 W0 W0 H X (tgo N K.b) (gk fun _ _ _ => 0) 2 ![p.1, p'.1]
  have h2 : aV K W0 W0 W0 H X (tgo N K.b) (gk fun _ _ _ => 0) .phi 2 ![p.1, p'.1] n = hessCoefT K W0 X n p p' := by
    refine congrArg (taylorCoeff (n : ℕ)) (funext fun t => ?_)
    unfold vertexAt critHessZ
    rw [dif_neg two_ne_zero]
    show dirDeriv _ 0 _ _ = dirDeriv _ 0 _ _
    congr 1
    · funext r; fin_cases r <;> rfl
    · funext r; fin_cases r <;> rfl
  rw [← h2, h1, sum_two]
  refine congrArg (fun a : T3 => a n) ((rot_m K X _ p.1 p'.1).trans (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_))
  rw [Fin.prod_univ_two]
  refine congrArg₂ _ rfl ?_
  show T3.mk (finePhiVert K W0 X _) = T3.mk (finePhiVert K W0 X _)
  refine congrArg _ (congrArg _ (funext fun r => ?_))
  fin_cases r <;> rfl

/-! ## Order zero -/

theorem Rt_zero (e : Link ℤ) (β α : LieIdx N) : Rt K.b X e β α 0 = if β = α then 1 else 0 := by
  show taylorCoeff 0 _ = _
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  unfold RM
  rw [mul_zero, YMFlow.Lib.SUChart.Ex_zero, Matrix.one_apply]

theorem rot_zero (A : Fw N ⟶ Fw N) (i j : FLab N) : (tr' (mR K X) ≫ A ≫ mR K X).m i j 0 = A.m i j 0 := by
  rw [rot_m, fsum_apply]
  refine (Finset.sum_eq_single i.2 (fun β _ h => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
  · rw [fsum_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [T3.mul_apply0, T3.mul_apply0, Rt_zero, if_neg h, zero_mul, zero_mul]
  · rw [fsum_apply]
    refine (Finset.sum_eq_single j.2 (fun γ _ h => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
    · rw [T3.mul_apply0, T3.mul_apply0, Rt_zero, Rt_zero, if_neg h, mul_zero, zero_mul]
    · rw [T3.mul_apply0, T3.mul_apply0, Rt_zero, Rt_zero, if_pos rfl, if_pos rfl, one_mul, one_mul]

/-! ## The recursion -/

variable {K W0 X} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- The second derivative on the free links. -/
def mHf (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : Fw N ⟶ Fw N := mf N K.b ≫ mH K W0 X ≫ mf N K.b

theorem mHf_m (i j : FLab N) : (mHf K W0 X).m i j = if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then (mH K W0 X).m i j else 0 := by
  unfold mHf mf
  rw [pr_comp, comp_pr]
  by_cases h1 : inTree K.b i.1
  · rw [if_neg (not_not.2 h1), if_neg fun q => q.1 h1]
  · by_cases h2 : inTree K.b j.1
    · rw [if_pos h1, if_neg (not_not.2 h2), if_neg fun q => q.2 h2]
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]

/-- Its value at `t = 0`. -/
def mH0 (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : Fw N ⟶ Fw N :=
  ⟨fun i j => (mKf K W0 X).m i j 0 • (1 : T3), by
    have h1 : ExD pF pF (mf N K.b).m := exd_one pF (pr_le _ _)
    have h2 : ExD pF pF (mKf K W0 X).m := exd_cF h1 (exd_cF (exd_mK K W0 X) h1)
    exact (h2.of_le fun i j => by rw [n3_scal]; exact abs_le_n3 _ 0).ll⟩

/-- The candidate. -/
def mT (h : IsTreeInv0 K W0 X G0) : Fw N ⟶ Fw N := tr' (mR K X) ≫ mGT h ≫ mR K X

theorem mf_tr : mf N K.b ≫ tr' (mR K X) = tr' (mR K X) ≫ mf N K.b := by
  have h := congrArg tr' (mf_mR K X)
  rw [tr'_comp, tr'_comp, mf, tr'_pr] at h
  exact h.symm

theorem mf_GT (h : IsTreeInv0 K W0 X G0) : mf N K.b ≫ mGT h = mGT h := rinv_left (mf_G0 h)

theorem mf_T (h : IsTreeInv0 K W0 X G0) : mf N K.b ≫ mT h = mT h := by
  unfold mT; rw [asc2 (mf_tr (K := K) (X := X)), Category.assoc, asc2 (mf_GT h)]

theorem K_GT (h : IsTreeInv0 K W0 X G0) : mf N K.b ≫ mK K W0 X ≫ mGT h = mf N K.b := by
  have h1 := congrArg tr' (gT_both h).2
  rw [tr'_comp, tr'_comp, (gT_both h).1, mK_sym, mf, tr'_pr, Category.assoc] at h1
  exact h1

/-- The candidate is the inverse. -/
theorem Hf_T (h : IsTreeInv0 K W0 X G0) : mHf K W0 X ≫ mT h = mf N K.b := by
  unfold mHf
  rw [Category.assoc, Category.assoc, mf_T]
  unfold mH mT
  simp only [Category.assoc]
  rw [asc2 (mR_r K X), Category.id_comp, asc2 (mf_tr (K := K) (X := X)), Category.assoc, ← Category.assoc (mf N K.b), ← Category.assoc (mf N K.b ≫ _),
    Category.assoc (mf N K.b), K_GT, mf_mR, asc2 (mR_l K X), Category.id_comp]

theorem G0_mf (h : IsTreeInv0 K W0 X G0) : mG0 h ≫ mf N K.b = mG0 h := hom_ext (funext fun i => funext fun j => by
  rw [mf, comp_pr]
  by_cases q : inTree K.b j.1
  · rw [if_neg (not_not.2 q)]
    show (0 : T3) = eG0 G0 i j • (1 : T3)
    rw [eG0, dif_neg fun q' => q'.2 q, zero_smul]
  · rw [if_pos q])

theorem H0_G0 (h : IsTreeInv0 K W0 X G0) : mH0 K W0 X ≫ mG0 h = mf N K.b := hom_ext (funext fun i => funext fun l => by
  have e0 : (mH0 K W0 X ≫ mG0 h).m i l = ∑' j : FLab N, ((mKf K W0 X).m i j 0 • (1 : T3)) * (eG0 G0 j l • (1 : T3)) := rfl
  have e1 : (fun j : FLab N => ((mKf K W0 X).m i j 0 • (1 : T3)) * (eG0 G0 j l • (1 : T3))) =
      fun j => ((if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then eK K W0 X i j 0 else 0) * eG0 G0 j l) • (1 : T3) := funext fun j => by
    rw [one_smul_mul, mKf_m]
    split_ifs <;> rfl
  have e2 : Sm fun j : FLab N => ((mKf K W0 X).m i j 0 • (1 : T3)) * (eG0 G0 j l • (1 : T3)) := sm_ll (mH0 K W0 X) (mG0 h) i l
  rw [e1] at e2
  rw [e0, e1, tsum_scal e2, hess_inv h, mf, pr_m]
  by_cases q : i = l ∧ ¬ inTree K.b i.1
  · exact ((congrArg (· • (1 : T3)) (if_pos q)).trans (one_smul _ _)).trans (if_pos q).symm
  · exact ((congrArg (· • (1 : T3)) (if_neg q)).trans (zero_smul _ _)).trans (if_neg q).symm)

theorem H0_sym : tr' (mH0 K W0 X) = mH0 K W0 X := hom_ext (funext fun i => funext fun j => by
  show (mKf K W0 X).m j i 0 • (1 : T3) = (mKf K W0 X).m i j 0 • (1 : T3)
  have h1 : tr' (mKf K W0 X) = mKf K W0 X := by
    unfold mKf; rw [tr'_comp, tr'_comp, mK_sym, mf, tr'_pr, Category.assoc]
  have h2 : (mKf K W0 X).m j i = (mKf K W0 X).m i j := congrFun (congrFun (congrArg LMat.m h1) i) j
  rw [h2])

theorem G0_H0 (h : IsTreeInv0 K W0 X G0) : mG0 h ≫ mH0 K W0 X = mf N K.b := by
  have h1 := congrArg tr' (H0_G0 h)
  have h2 := congrArg tr' (mf_G0 h)
  have h3 : tr' (mf N K.b) = mf N K.b := tr'_pr _ _
  rw [tr'_comp, H0_sym, h3] at h1
  rw [tr'_comp, h3] at h2
  have h4 : tr' (mG0 h) = mG0 h := by
    rw [← h2, ← H0_G0 h, asc2 h1, mf_G0 h]
  rw [h4] at h1
  exact h1

/-- The part of the second derivative of positive order in `t`. -/
def mHp (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) : Fw N ⟶ Fw N := mHf K W0 X - mH0 K W0 X

theorem T_rec (h : IsTreeInv0 K W0 X G0) : mT h = mG0 h - mG0 h ≫ mHp K W0 X ≫ mT h := by
  unfold mHp
  rw [Preadditive.sub_comp, Hf_T, Preadditive.comp_sub, G0_mf, asc2 (G0_H0 h), mf_T, sub_sub_cancel]

theorem mHp_0 (i j : FLab N) : (mHp K W0 X).m i j 0 = 0 := by
  unfold mHp
  rw [sub_mn, mHf_m, sub_eq_zero]
  have e : (mH0 K W0 X).m i j 0 = (mKf K W0 X).m i j 0 := by
    show ((mKf K W0 X).m i j 0 • (1 : T3)) 0 = _
    rw [T3.smul_apply, T3.one_apply0, mul_one]
  rw [e, mKf_m]
  split_ifs
  · exact rot_zero K X _ i j
  · rfl

theorem mHp_n (n : Fin 3) (hn : (1 : T3) n = 0) (i j : FLab N) : (mHp K W0 X).m i j n = (mHf K W0 X).m i j n := by
  unfold mHp
  rw [sub_mn]
  have e : (mH0 K W0 X).m i j n = 0 := by
    show ((mKf K W0 X).m i j 0 • (1 : T3)) n = _
    rw [T3.smul_apply, hn, mul_zero]
  rw [e, sub_zero]

/-! ## Coefficients of products -/

theorem sm_co {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) (a : A.ι) (c : C.ι) (n k : Fin 3) : Summable fun r => f.m a r n * g.m r c k :=
  (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => by
    rw [abs_mul]; exact mul_le_mul (abs_le_n3 _ n) (abs_le_n3 _ k) (abs_nonneg _) (n3_nonneg _)) (nn_ll f g a c)).of_abs

theorem comp_m1 {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) (a : A.ι) (c : C.ι) : (f ≫ g).m a c 1 =
    ∑' r, f.m a r 0 * g.m r c 1 + ∑' r, f.m a r 1 * g.m r c 0 := by
  rw [← (sm_co f g a c 0 1).tsum_add (sm_co f g a c 1 0)]
  exact T3.tsum_apply (sm_ll f g a c).summable 1

theorem comp_m2 {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) (a : A.ι) (c : C.ι) : (f ≫ g).m a c 2 =
    ∑' r, f.m a r 0 * g.m r c 2 + ∑' r, f.m a r 1 * g.m r c 1 + ∑' r, f.m a r 2 * g.m r c 0 := by
  rw [← (sm_co f g a c 0 2).tsum_add (sm_co f g a c 1 1), ← ((sm_co f g a c 0 2).add (sm_co f g a c 1 1)).tsum_add (sm_co f g a c 2 0)]
  exact T3.tsum_apply (sm_ll f g a c).summable 2

theorem G0_comp (h : IsTreeInv0 K W0 X G0) {A : WTy} (g : Fw N ⟶ A) (i : FLab N) (a : A.ι) (n : Fin 3) :
    (mG0 h ≫ g).m i a n = ∑' l : FLab N, eG0 G0 i l * g.m l a n := by
  refine (T3.tsum_apply (sm_ll (mG0 h) g i a).summable n).trans (tsum_congr fun l => ?_)
  show ((eG0 G0 i l • (1 : T3)) * g.m l a) n = _
  rw [smul_one_mul_T3, T3.smul_apply]

/-! ## The solution of the recursion -/

theorem T_free (h : IsTreeInv0 K W0 X G0) {i j : FLab N} (q : ¬ (¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1)) : (mT h).m i j = 0 := by
  by_cases h1 : inTree K.b i.1
  · rw [← mf_T h, mf, pr_comp, if_neg (not_not.2 h1)]
  · have h2 : inTree K.b j.1 := not_not.1 fun z => q ⟨h1, z⟩
    have h3 : mT h ≫ mf N K.b = mT h := by
      have h4 : mGT h ≫ mf N K.b = mGT h := by
        have := congrArg tr' (mf_GT h)
        rw [tr'_comp, (gT_both h).1, mf, tr'_pr] at this
        exact this
      unfold mT
      rw [Category.assoc, Category.assoc, ← mf_mR, asc2 h4]
    rw [← h3, mf, comp_pr, if_neg (not_not.2 h2)]

theorem hf_hess (H : HaarChart N) (p p' : FreeLinkZ K.b N) (n : Fin 3) (hn : (1 : T3) n = 0) :
    (mHp K W0 X).m p.1 p'.1 n = hessCoefT K W0 X n p p' := by
  rw [mHp_n n hn, mHf_m, if_pos ⟨p.2, p'.2⟩, hess_T K W0 X H]

theorem Hp_tree {l p : FLab N} (hp : inTree K.b p.1) : (mHp K W0 X).m l p = 0 := T3.ext3 (mHp_0 l p)
  (by rw [mHp_n 1 rfl, mHf_m, if_neg fun q => q.2 hp]) (by rw [mHp_n 2 rfl, mHf_m, if_neg fun q => q.2 hp])

/-- A sum of the recursion over the free links. -/
theorem sum_hess (H : HaarChart N) (h : IsTreeInv0 K W0 X G0) (p p'' : FreeLinkZ K.b N) (n k : Fin 3) (hn : (1 : T3) n = 0)
    {τ : FreeLinkZ K.b N → ℝ} (hτ : ∀ q, τ q = (mT h).m q.1 p''.1 k) :
    ∑' q : FreeLinkZ K.b N, hessCoefT K W0 X n p q * τ q = ∑' l : FLab N, (mHp K W0 X).m p.1 l n * (mT h).m l p''.1 k := by
  rw [← tsum_free (b := K.b) (f := fun l : FLab N => (mHp K W0 X).m p.1 l n * (mT h).m l p''.1 k)
    fun l hl => by rw [Hp_tree hl, T3.zero_apply, zero_mul]]
  exact tsum_congr fun q => by rw [hf_hess H p q n hn, hτ]

theorem eG0_pp (p q : FreeLinkZ K.b N) : eG0 G0 p.1 q.1 = G0 p q := by rw [eG0, dif_pos ⟨p.2, q.2⟩]

theorem sum_G0 (p p'' : FreeLinkZ K.b N) {f : FLab N → ℝ} {τ : FreeLinkZ K.b N → ℝ} (h : ∀ q : FreeLinkZ K.b N, τ q = f q.1) :
    ∑' q : FreeLinkZ K.b N, G0 p q * τ q = ∑' l : FLab N, eG0 G0 p.1 l * f l := by
  have _ := p''
  rw [← tsum_free (b := K.b) (f := fun l : FLab N => eG0 G0 p.1 l * f l) fun l hl => by rw [eG0, dif_neg fun q => q.2 hl, zero_mul]]
  exact tsum_congr fun q => by rw [eG0_pp, h]

theorem mG0_n (h : IsTreeInv0 K W0 X G0) (i j : FLab N) (n : Fin 3) : (mG0 h).m i j n = eG0 G0 i j * (1 : T3) n := rfl

theorem T_0 (h : IsTreeInv0 K W0 X G0) (p p'' : FreeLinkZ K.b N) : treeInvCoef K W0 X G0 0 p p'' = (mT h).m p.1 p''.1 0 := by
  rw [T_rec h, sub_mn, G0_comp, mG0_n, T3.one_apply0, mul_one, eG0_pp, treeInvCoef]
  refine Eq.symm ((congrArg _ ((tsum_congr fun l => ?_).trans tsum_zero)).trans (sub_zero _))
  rw [comp_m0, (tsum_congr fun q => by rw [mHp_0, zero_mul]).trans tsum_zero, mul_zero]

theorem T_1 (H : HaarChart N) (h : IsTreeInv0 K W0 X G0) (p p'' : FreeLinkZ K.b N) :
    treeInvCoef K W0 X G0 1 p p'' = (mT h).m p.1 p''.1 1 := by
  rw [T_rec h, sub_mn, G0_comp, mG0_n, T3.one_apply1, mul_zero, zero_sub, treeInvCoef]
  refine congrArg _ (sum_G0 p p'' fun q => ?_)
  rw [comp_m1, (tsum_congr fun q => by rw [mHp_0, zero_mul]).trans tsum_zero, Fin.sum_univ_one]
  refine Eq.trans ?_ (zero_add _).symm
  exact sum_hess H h q p'' 1 0 rfl fun q => T_0 h q p''

theorem T_2 (H : HaarChart N) (h : IsTreeInv0 K W0 X G0) (p p'' : FreeLinkZ K.b N) :
    treeInvCoef K W0 X G0 2 p p'' = (mT h).m p.1 p''.1 2 := by
  rw [T_rec h, sub_mn, G0_comp, mG0_n, T3.one_apply2, mul_zero, zero_sub, treeInvCoef]
  refine congrArg _ (sum_G0 p p'' fun q => ?_)
  rw [comp_m2, (tsum_congr fun q => by rw [mHp_0, zero_mul]).trans tsum_zero, zero_add, Fin.sum_univ_two]
  exact congrArg₂ _ (sum_hess H h q p'' 1 1 rfl fun q => T_1 H h q p'') (sum_hess H h q p'' 2 0 rfl fun q => T_0 h q p'')

/-- **The solution of the recursion of `𝒢^𝒯`.** -/
theorem tree_T (H : HaarChart N) (h : IsTreeInv0 K W0 X G0) (i j : FLab N) : T3.mk (fun n => treeInvExt K W0 X G0 n i j) = (mT h).m i j := by
  by_cases q : ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1
  · refine T3.ext3 ?_ ?_ ?_
    · exact (dif_pos q).trans (T_0 h ⟨i, q.1⟩ ⟨j, q.2⟩)
    · exact (dif_pos q).trans (T_1 H h ⟨i, q.1⟩ ⟨j, q.2⟩)
    · exact (dif_pos q).trans (T_2 H h ⟨i, q.1⟩ ⟨j, q.2⟩)
  · rw [T_free h q]
    exact T3.ext fun n => dif_neg q

end YMFlow.M3.Proofs.Graphs
