module

public import YMFlow.Lib.Ward.RJ1
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Ward.RL1
public import YMFlow.M3.Proofs.Graphs.PairD
public import YMFlow.Lib.Graphs.RAA4
public import YMFlow.Lib.Resolvent.RX2

/-!
# x.graphs, stage 4h: the pair exists and is unique

From `𝒦𝒟 = 0` (the hypothesis `hKD`): the kernels `gO`, `nO` of `𝒢 = ΠG_𝒯Π` and `𝒩 = (𝒟*𝒟)⁻¹𝒟*` are a pair of (e.graphs)
(`pair_exists`), and every pair is this one (`pair_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ}

/-! ## Kernels and matrices -/

/-- The kernel of a matrix. -/
def tk {S S' : Type} (A : S × LieIdx N → S' × LieIdx N → T3) : TKer N S S' := fun n s s' α β => A (s, α) (s', β) n

theorem zero_lab {S S' : Type} : tl (0 : TKer N S S').lab = fun _ _ => 0 := rfl

/-! ## The pair -/

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}
  {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} [Nontrivial (CV N)]

variable (K X) in
/-- `Π = 1 - 𝒟(𝒟*𝒟)⁻¹𝒟*`. -/
def mP : Fw N ⟶ Fw N := 𝟙 (Fw N) - mD K.b X ≫ mS (YMFlow.Lib.Misc.K_b_pos K) X ≫ tr' (mD K.b X)

variable (K X) in
/-- The matrix of `𝒩`. -/
def mN : Gw N ⟶ Fw N := mS (YMFlow.Lib.Misc.K_b_pos K) X ≫ tr' (mD K.b X)

/-- The matrix of `𝒢`. -/
def mG (h : IsTreeInv0 K W0 X G0) : Fw N ⟶ Fw N := mP K X ≫ mGT h ≫ mP K X

variable (K X) in
theorem lap : LapInv (mD K.b X) (mJ N K.b) (mS (YMFlow.Lib.Misc.K_b_pos K) X) := lapInv_D _ X

theorem mG_sym (h : IsTreeInv0 K W0 X G0) : tr' (mG h) = mG h := by
  have hP : tr' (mP K X) = mP K X := LapInv.proj_sym (lap K X)
  unfold mG
  rw [tr'_comp, tr'_comp, hP, (gT_both h).1, Category.assoc]

theorem D_mG (h : IsTreeInv0 K W0 X G0) : tr' (mD K.b X) ≫ mG h = 0 := by
  have hP : tr' (mD K.b X) ≫ mP K X = 0 := LapInv.D_proj (lap K X)
  unfold mG
  rw [← Category.assoc, hP, Limits.zero_comp]

theorem mG_K (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) :
    mG h ≫ mK K W0 X + mD K.b X ≫ mN K X = 𝟙 (Fw N) :=
  orth_pair (lap K X) (mK_sym K W0 X) hKD (tree_D (YMFlow.Lib.Misc.K_b_pos K) X) (gT_both h).2

theorem J_mN : mJ N K.b ≫ mN K X = mN K X := by unfold mN; rw [← Category.assoc, LapInv.JS (lap K X)]

theorem N_D : mN K X ≫ mD K.b X = mJ N K.b := LapInv.ND (lap K X)

/-- The products of two local matrices converge absolutely. -/
theorem nn_ll {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) (p : A.ι) (q : C.ι) : Summable fun r => n3 (f.m p r) * n3 (g.m r q) :=
  nn_ll_gg A.h B.h C.h f.ll (g.ll.gg B.h C.h) p q

/-- **The pair exists.** -/
theorem pair_exists (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) :
    IsGraphsPair K W0 X (tk (mG h).m) (tk (mN K X).m) := by
  have n1 : NN (tk (mG h).m) (fineKker K W0 X) := nn_ll (mG h) (mK K W0 X)
  have n2 : NN (fineD K.b X) (tk (mN K X).m) := nn_ll (mD K.b X) (mN K X)
  have n3' : NN (tk (mN K X).m) (fineD K.b X) := nn_ll (mN K X) (mD K.b X)
  have n4 : NN (fineD K.b X).adj (tk (mG h).m) := nn_ll (tr' (mD K.b X)) (mG h)
  refine ⟨fun n e e' => ?_, poly_of_gg ((mG h).ll.gg (Fw N).h (Fw N).h), poly_of_gg ((mN K X).ll.gg (Gw N).h (Fw N).h),
    fun n x e hx => ?_, n1.mulSummable, n2.mulSummable, n3'.mulSummable, n4.mulSummable, Lib.Resolvent.ext_lab ?_, Lib.Resolvent.ext_lab ?_, Lib.Resolvent.ext_lab ?_⟩
  · funext α β
    exact congrArg (fun f : Fw N ⟶ Fw N => f.m (e', α) (e, β) n) (mG_sym h).symm
  · funext α β
    have e1 := congrArg (fun f : Gw N ⟶ Fw N => f.m (x, α) (e, β)) (J_mN (K := K) (X := X))
    have e2 : (mJ N K.b ≫ mN K X).m (x, α) (e, β) = 0 := by rw [mJ, pr_comp]; exact if_neg (not_not.2 hx)
    exact congrArg (fun a : T3 => a n) (e1.symm.trans e2)
  · rw [Lib.Resolvent.tl_add, n1.mul_lab, n2.mul_lab, one_lab]
    exact congrArg LMat.m (mG_K h hKD)
  · rw [n3'.mul_lab, ← mJ_lab]
    exact congrArg LMat.m (N_D (K := K) (X := X))
  · rw [n4.mul_lab]
    exact congrArg LMat.m (D_mG h)

/-- **The pair is unique.** -/
theorem pair_eq (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) {G : TKer N (Link ℤ) (Link ℤ)}
    {Nk : TKer N (Pt ℤ) (Link ℤ)} (hp : IsGraphsPair K W0 X G Nk) : G = tk (mG h).m ∧ Nk = tk (mN K X).m := by
  obtain ⟨sG, pG, pN, zN, -, -, -, -, i1, -, i3⟩ := hp
  have gG : GG (Fw N).w (Fw N).w (tl G.lab) := gg_of_poly pG
  have gN : GG (Gw N).w (Fw N).w (tl Nk.lab) := gg_of_poly pN
  have n1 : NN G (fineKker K W0 X) := nn_gg_ll (Fw N).h (Fw N).h (Fw N).h gG (mK K W0 X).ll
  have n2 : NN (fineD K.b X) Nk := nn_ll_gg (Fw N).h (Gw N).h (Fw N).h (mD K.b X).ll gN
  have n4 : NN (fineD K.b X).adj G := nn_ll_gg (Gw N).h (Fw N).h (Fw N).h (tr' (mD K.b X)).ll gG
  have hJ : mm (mJ N K.b).m (tl Nk.lab) = tl Nk.lab := by
    funext φ i
    refine (tsum_eq_single φ fun ψ hψ => ?_).trans ?_
    · rw [mJ, pr_m, if_neg fun q => hψ q.1.symm, zero_mul]
    · rw [mJ, pr_m]
      by_cases hx : InCoarseZ K.b φ.1
      · rw [if_neg fun q => q.2 hx, zero_mul]
        refine T3.ext fun n => ?_
        exact (congrFun (congrFun (zN n φ.1 i.1 hx) φ.2) i.2).symm
      · rw [if_pos ⟨rfl, hx⟩, one_mul]; rfl
  have a1 := congrArg (fun F : TKer N (Link ℤ) (Link ℤ) => tl F.lab) i1
  have a3 := congrArg (fun F : TKer N (Pt ℤ) (Link ℤ) => tl F.lab) i3
  simp only [Lib.Resolvent.tl_add, n1.mul_lab, n2.mul_lab] at a1
  simp only [n4.mul_lab, zero_lab] at a3
  obtain ⟨r1, r2⟩ := pair_unique (lap K X) (mK_sym K W0 X) (mG_sym h) (D_mG h) (mG_K h hKD) gG gN
    (funext fun i => funext fun j => T3.ext fun n => congrFun (congrFun (sG n i.1 j.1) j.2) i.2) hJ a3 (a1.trans one_lab)
  exact ⟨Lib.Resolvent.ext_lab r1, Lib.Resolvent.ext_lab r2⟩

end YMFlow.M3.Proofs.Graphs
