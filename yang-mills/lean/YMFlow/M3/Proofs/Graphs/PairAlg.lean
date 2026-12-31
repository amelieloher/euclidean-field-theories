module

public import YMFlow.M3.Proofs.Graphs.LCat
public import YMFlow.Lib.Graphs.RAA1

/-!
# x.graphs, stage 4b: the pair in the orthogonal gauge, abstractly

`K` the second derivative, `D` the gauge derivative on the internal functions, `J` the identity on them, `S` the inverse
of `D*D`, `L` the inverse of `D` on the tree and `GT` the inverse of `K` on the free links. Then `Π = 1 - DSD*`,
`𝒢 = Π GT Π` and `𝒩 = SD*` satisfy `𝒢K + D𝒩 = 1`, `𝒩D = J`, `D*𝒢 = 0` (`orth_pair`), and every pair of polynomial growth with
these identities is this one (`pair_unique`). `neumann`: the inverse of a matrix which is invertible at `t = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {F P : WTy}

namespace LapInv

variable {D : F ⟶ P} {J S : P ⟶ P} (h : LapInv D J S)
include h

theorem inv' : tr' D ≫ D ≫ S = J := by
  have := congrArg tr' h.inv
  rwa [tr'_comp, tr'_comp, tr'_tr', h.sym, h.Jsym, Category.assoc] at this

theorem JS : J ≫ S = S := by
  have := congrArg tr' h.SJ
  rwa [tr'_comp, h.Jsym, h.sym] at this

/-- `𝒩 = SD*`. -/
theorem ND : (S ≫ tr' D) ≫ D = J := by rw [Category.assoc, h.inv]

/-- `Π = 1 - D𝒩`. -/
theorem proj_D : (𝟙 F - D ≫ S ≫ tr' D) ≫ D = 0 := by
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, h.inv, h.DJ, sub_self]

theorem proj_sym : tr' (𝟙 F - D ≫ S ≫ tr' D) = 𝟙 F - D ≫ S ≫ tr' D := by
  rw [tr'_sub, tr'_id, tr'_comp, tr'_comp, tr'_tr', h.sym, Category.assoc]

theorem D_proj : tr' D ≫ (𝟙 F - D ≫ S ≫ tr' D) = 0 := by
  have := congrArg tr' (LapInv.proj_D h)
  rwa [tr'_comp, LapInv.proj_sym h, tr'_zero] at this

end LapInv

/-- **The pair in the orthogonal gauge.** -/
theorem orth_pair {K pf GT : F ⟶ F} {D : F ⟶ P} {J S : P ⟶ P} {L : P ⟶ F} (h : LapInv D J S) (hK : tr' K = K) (hKD : K ≫ D = 0)
    (hLD : (𝟙 F - pf) ≫ D ≫ L = 𝟙 F - pf) (hi : GT ≫ K ≫ pf = pf) :
    ((𝟙 F - D ≫ S ≫ tr' D) ≫ GT ≫ (𝟙 F - D ≫ S ≫ tr' D)) ≫ K + D ≫ S ≫ tr' D = 𝟙 F := by
  have hDK : tr' D ≫ K = 0 := by have := congrArg tr' hKD; rwa [tr'_comp, hK, tr'_zero] at this
  have h1 : (𝟙 F - D ≫ S ≫ tr' D) ≫ K = K := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, hDK, Limits.comp_zero, Limits.comp_zero, sub_zero]
  have h2 : (𝟙 F - D ≫ S ≫ tr' D) ≫ (𝟙 F - D ≫ L) = 𝟙 F - D ≫ S ≫ tr' D := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc (𝟙 F - D ≫ S ≫ tr' D) D, LapInv.proj_D h, Limits.zero_comp, sub_zero]
  rw [Category.assoc, Category.assoc, h1, tree_pair hKD hLD hi, h2, sub_add_cancel]

/-- **Uniqueness among the kernels of polynomial growth.** -/
theorem pair_unique {K G : F ⟶ F} {D : F ⟶ P} {J S : P ⟶ P} (h : LapInv D J S) (hK : tr' K = K)
    (hG : tr' G = G) (hDG : tr' D ≫ G = 0) (h1 : G ≫ K + D ≫ S ≫ tr' D = 𝟙 F)
    {G' : F.ι → F.ι → T3} {N' : P.ι → F.ι → T3} (gG : GG F.w F.w G') (gN : GG P.w F.w N') (sG : tp G' = G')
    (hJ : mm J.m N' = N') (hDG' : mm (tr' D).m G' = fun _ _ => 0)
    (h1' : (fun i j => mm G' K.m i j + mm D.m N' i j) = I3) :
    G' = G.m ∧ N' = (S ≫ tr' D).m := by
  have hF := F.h
  have hP := P.h
  have h2 : K ≫ G + D ≫ S ≫ tr' D = 𝟙 F := by
    have := congrArg tr' h1
    rwa [tr'_add, tr'_comp, tr'_comp, tr'_comp, tr'_tr', hK, hG, h.sym, tr'_id, Category.assoc] at this
  have z1 : ∀ {A : WTy} (f : A ⟶ F), mm (f ≫ D).m (mm (tr' D).m G') = fun _ _ => 0 := fun f => by
    rw [hDG']; funext a b; simp [mm]
  -- `G'D = 0`
  have hG'D : mm G' D.m = fun _ _ => 0 := by
    have := congrArg tp hDG'
    rw [tp_mm, sG] at this
    exact this
  -- `G' = G'KG`
  have e1 : mm G' (K ≫ G).m = G' := by
    have e : (K ≫ G).m = fun i j => I3 i j - (D ≫ S ≫ tr' D).m i j := by
      rw [← id_m, ← sub_m, ← h2, add_sub_cancel_right]
    have e0 : mm G' (D ≫ S ≫ tr' D).m = fun _ _ => 0 := by
      rw [comp_m, ← assoc_gld hF hF hP hF gG D.ll (S ≫ tr' D).ll, hG'D]
      funext a b; simp [mm]
    have s1 : ∀ a c, Sm fun b => G' a b * (I3 b c : T3) := fun a c =>
      sm_vg_vd hF (gG.row hF a) ((𝟙 F : F ⟶ F).ll.col hF c)
    have s2 : ∀ a c, Sm fun b => G' a b * (D ≫ S ≫ tr' D).m b c := fun a c =>
      sm_vg_vd hF (gG.row hF a) ((D ≫ S ≫ tr' D).ll.col hF c)
    rw [e]
    simp only [sub_eq_add_neg]
    rw [mm_add_right s1 fun a c => by simpa only [mul_neg] using (s2 a c).neg, mm_one_right, mm_neg_right, e0]
    funext a b; simp
  -- `𝒩G' = 0`
  have hNG : mm (S ≫ tr' D).m G' = fun _ _ => 0 := by
    rw [comp_m, assoc_dlg hP hP hF hF S.ll (tr' D).ll gG, hDG']
    funext a b; simp [mm]
  have gDN : GG F.w F.w (mm D.m N') := D.ll.mm_gg hF hP hF gN
  have hG'K : mm G' K.m = fun i j => I3 i j - mm D.m N' i j := by
    funext i j; have := congrFun (congrFun h1' i) j; exact eq_sub_of_add_eq this
  -- `G' = G - D(N'G)`
  have e2 : G' = fun i j => G.m i j - mm D.m (mm N' G.m) i j := by
    have s1 : ∀ a c, Sm fun b => (I3 a b : T3) * G.m b c := fun a c => sm_ll (𝟙 F) G a c
    have s2 : ∀ a c, Sm fun b => mm D.m N' a b * G.m b c := fun a c => sm_vg_vd hF (gDN.row hF a) (G.ll.col hF c)
    calc G' = mm (mm G' K.m) G.m := by rw [assoc_gld hF hF hF hF gG K.ll G.ll, ← comp_m, e1]
      _ = fun i j => mm I3 G.m i j - mm (mm D.m N') G.m i j := by rw [hG'K, mm_sub_left s1 s2]
      _ = _ := by rw [mm_one_left, assoc_dgd hF hP hF hF D.ll gN G.ll]
  have gNG : GG P.w F.w (mm N' G.m) := gN.mm_ll hP hF hF G.ll
  have e3 : mm N' G.m = fun _ _ => 0 := by
    have a1 : mm (S ≫ tr' D).m (mm D.m (mm N' G.m)) = mm N' G.m := by
      rw [← assoc_dlg hP hF hP hF (S ≫ tr' D).ll D.ll gNG, ← comp_m, LapInv.ND h,
        ← assoc_dgd hP hP hF hF J.ll gN G.ll, hJ]
    have a2 : mm (S ≫ tr' D).m G.m = fun _ _ => 0 := by
      rw [← comp_m, Category.assoc, hDG, Limits.comp_zero]; rfl
    have s1 : ∀ a c, Sm fun b => (S ≫ tr' D).m a b * G.m b c := fun a c => sm_ll _ G a c
    have s2 : ∀ a c, Sm fun b => (S ≫ tr' D).m a b * mm D.m (mm N' G.m) b c := fun a c =>
      sm_vd_vg hF ((S ≫ tr' D).ll.row hP a) ((D.ll.mm_gg hF hP hF gNG).col hF c)
    have a3 := hNG
    rw [e2] at a3
    simp only [sub_eq_add_neg] at a3
    rw [mm_add_right s1 fun a c => by simpa only [mul_neg] using (s2 a c).neg, mm_neg_right, a1, a2] at a3
    funext a b
    have := congrFun (congrFun a3 a) b
    simpa using this
  have hGG : G' = G.m := by
    rw [e2, e3]; funext a b; simp [mm]
  refine ⟨hGG, ?_⟩
  have e4 : mm D.m N' = mm D.m (S ≫ tr' D).m := by
    have q := hG'K
    rw [hGG, ← comp_m] at q
    have q2 : (G ≫ K).m = fun i j => I3 i j - (D ≫ S ≫ tr' D).m i j := by
      rw [← id_m, ← sub_m, ← h1, add_sub_cancel_right]
    rw [q2] at q
    funext i j
    have := congrFun (congrFun q i) j
    exact (sub_right_injective this).symm
  have e5 := congrArg (mm (S ≫ tr' D).m) e4
  rw [← assoc_dlg hP hF hP hF (S ≫ tr' D).ll D.ll gN, ← comp_m, LapInv.ND h, hJ, ← comp_m, ← comp_m, ← Category.assoc, LapInv.ND h,
    ← Category.assoc, LapInv.JS h] at e5
  exact e5

end YMFlow.M3.Proofs.Graphs
