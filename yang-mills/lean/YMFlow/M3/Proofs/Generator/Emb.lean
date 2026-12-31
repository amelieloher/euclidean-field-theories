module

public import YMFlow.M3.Proofs.Generator.Rng
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.generator, helper: the identities, the blocks of the joint links and the internal functions; `𝒦𝒟 = 0`, `𝒦* = 𝒦`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N b : ℕ}

section Ids

variable [hb : Fact (1 ≤ b)] {κ κ' κ'' : JSpace}

theorem one_mul_gt {_ : DecidableEq κ.Ty} {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) :
    (TKer.one : TKer N κ.Ty κ.Ty).mul F = F := by
  classical
  exact YMFlow.Lib.Resolvent.ext_lab (by rw [(nn_lg LT.one h).mul_lab, one_lab, mm_one_left])

theorem mul_one_gt {_ : DecidableEq κ'.Ty} {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) :
    F.mul (TKer.one : TKer N κ'.Ty κ'.Ty) = F := by
  classical
  exact YMFlow.Lib.Resolvent.ext_lab (by rw [(nn_gl h LT.one).mul_lab, one_lab, mm_one_right])

theorem oL_one_l {_ : DecidableEq κ.Ty} {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) :
    oL b κ κ TKer.one * oL b κ κ' F = oL b κ κ' F := by rw [oL_mul LT.one h, one_mul_gt h.gt]

theorem oL_one_r {_ : DecidableEq κ'.Ty} {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) :
    oL b κ κ' F * oL b κ' κ' TKer.one = oL b κ κ' F := by rw [oL_mul h LT.one, mul_one_gt h.gt]

theorem oG_one_l {_ : DecidableEq κ.Ty} {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) :
    oL b κ κ TKer.one * oG b κ κ' F = oG b κ κ' F := by rw [oLG_mul LT.one h, one_mul_gt h]

theorem oG_one_r {_ : DecidableEq κ'.Ty} {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) :
    oG b κ κ' F * oL b κ' κ' TKer.one = oG b κ κ' F := by rw [oGL_mul h LT.one, mul_one_gt h]

theorem oGu_l {_ : DecidableEq κ.Ty} {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) :
    oG b κ κ TKer.one * oL b κ κ' F = oG b κ κ' F := by rw [oGL_mul LT.one.gt h, one_mul_gt h.gt]

theorem oGu_r {_ : DecidableEq κ'.Ty} {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) :
    oL b κ κ' F * oG b κ' κ' TKer.one = oG b κ κ' F := by rw [oLG_mul h LT.one.gt, mul_one_gt h.gt]

theorem oG_zero : oG b κ κ' (0 : TKer N κ.Ty κ'.Ty) = 0 := by
  have h : GT b κ κ' (0 : TKer N κ.Ty κ'.Ty) := ⟨0, 0, le_rfl, fun p q => by
    rw [show tl (TKer.lab (0 : TKer N κ.Ty κ'.Ty)) p q = 0 from T3.ext fun n => rfl, n3_zero]; simp⟩
  have := oG_add h h
  rw [add_zero] at this
  exact left_eq_add.1 this

omit hb in
theorem gt_zero : GT b κ κ' (0 : TKer N κ.Ty κ'.Ty) := ⟨0, 0, le_rfl, fun p q => by
  rw [show tl (TKer.lab (0 : TKer N κ.Ty κ'.Ty)) p q = 0 from T3.ext fun n => rfl, n3_zero]; simp⟩

theorem lt_zero : LT b κ κ' (0 : TKer N κ.Ty κ'.Ty) := by
  have h := (DD.zero (w := wS (N := N) (κ.sites b)) (v := wS (N := N) (κ'.sites b))).ll (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _)
  exact h

theorem oL_zero : oL b κ κ' (0 : TKer N κ.Ty κ'.Ty) = 0 := by
  have := oL_add (b := b) (κ := κ) (κ' := κ') (N := N) lt_zero lt_zero
  rw [add_zero] at this
  exact left_eq_add.1 this

end Ids

/-! ## `𝒦𝒟 = 0` and `𝒦* = 𝒦` on one lattice, from a fundamental solution -/

section One

variable {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem fund_KD (h : IsFundSol W X G S) : (Kker W X).mul (Dker0 X) = 0 ∧ (Kker W X).adj = Kker W X := by
  haveI : Fact (1 ≤ 1) := ⟨le_rfl⟩
  obtain ⟨g1, -, -, -, g5, g6, -, -, -, -, -, -, -, -, g15, -, -, g18, g19, -⟩ := h.1 2 le_rfl
  have lK : LT 1 .coarseL .coarseL (Kker W X) := YMFlow.Lib.Ward.ll_Kker W X
  have lD : LT 1 .coarseL .coarseP (Dker0 X) := ll_Dker X
  have hG : GT 1 .coarseL .coarseL (G 2) := gg_of_poly g5
  have hS : GT 1 .coarseP .coarseP (S 2) := gg_of_poly g6
  have hGs : (G 2).adj = G 2 := by funext n e e'; exact (g1 n e' e).symm
  have lP := lK.add (lD.mul lD.adj)
  have e1 : oL 1 .coarseL .coarseL (Kker W X + (Dker0 X).mul (Dker0 X).adj) * oG 1 .coarseL .coarseL (G 2) =
      oG 1 .coarseL .coarseL TKer.one := by rw [oLG_mul lP hG]; exact congrArg _ g15
  have e2 : oG 1 .coarseL .coarseL (G 2) * oL 1 .coarseL .coarseL (Kker W X) + oL 1 .coarseL .coarseP (Dker0 X) *
      oG 1 .coarseP .coarseL ((S 2).mul (Dker0 X).adj) = oG 1 .coarseL .coarseL TKer.one := by
    rw [oGL_mul hG lK, oLG_mul lD (hS.mul_lt lD.adj), ← oG_add (hG.mul_lt lK) (lD.mul_gt (hS.mul_lt lD.adj))]
    exact congrArg _ g19
  have e3 : oG 1 .coarseP .coarseL ((S 2).mul (Dker0 X).adj) * oL 1 .coarseL .coarseP (Dker0 X) =
      oG 1 .coarseP .coarseP TKer.one := by rw [oGL_mul (hS.mul_lt lD.adj) lD]; exact congrArg _ g18
  constructor
  · refine oG_inj (b := 1) (κ := .coarseL) (κ' := .coarseP) (lK.mul lD).gt gt_zero ?_
    rw [oG_zero, ← oGu_l (lK.mul lD), ← e1, mul_assoc, ← oL_mul lK lD, ← mul_assoc (oG 1 .coarseL .coarseL (G 2)),
      eq_sub_of_add_eq e2, sub_mul, oGu_l lD, mul_assoc, e3, oGu_r lD, sub_self, mul_zero]
  · have e4 := congrArg Om.st e1
    rw [Om.st_mul, st_oG hG, st_oG LT.one.gt, st_oL lP, hGs, YMFlow.Lib.Resolvent.adj_one] at e4
    have e5 : oG 1 .coarseL .coarseL (Kker W X + (Dker0 X).mul (Dker0 X).adj).adj =
        oG 1 .coarseL .coarseL (Kker W X + (Dker0 X).mul (Dker0 X).adj) := by
      rw [← oGu_l lP.adj, ← e1, mul_assoc, e4, oGu_r lP]
    have e6 := oG_inj lP.adj.gt lP.gt e5
    have e7 : ((Dker0 X).mul (Dker0 X).adj).adj = (Dker0 X).mul (Dker0 X).adj :=
      mul_adj_lg (κ := .coarseL) (κ' := .coarseP) (κ'' := .coarseL) lD lD.adj.gt
    rw [Lib.Resolvent.adj_add', e7] at e6
    exact add_right_cancel e6

end One

/-! ## The blocks -/

open Classical in
theorem em_adj_apply {S S' : Type} (f : S' → S) (n : Fin 3) (r : S') (s : S) :
    (em f : TKer N S S').adj n r s = if n = 0 ∧ s = f r then 1 else 0 := by
  unfold TKer.adj em
  split_ifs
  · exact Matrix.transpose_one
  · exact Matrix.transpose_zero

open Classical in
theorem em_mul_adj {S S' : Type} (f : S' → S) (hf : Function.Injective f) (n : Fin 3) (s s' : S) :
    ((em f : TKer N S S').mul (em f).adj) n s s' = if n = 0 ∧ s = s' ∧ s ∈ Set.range f then 1 else 0 := by
  rw [YMFlow.Lib.Resolvent.mul_zero_right _ _ fun n hn s s' => by rw [em_adj_apply, if_neg fun h => hn h.1]]
  simp only [em_adj_apply, true_and]
  by_cases h : s' ∈ Set.range f
  · obtain ⟨r, rfl⟩ := h
    rw [tsum_eq_single r fun r' hr => by rw [if_neg fun h => hr (hf h).symm, mul_zero], if_pos rfl, mul_one]
    unfold em
    by_cases hs : n = 0 ∧ s = f r
    · rw [if_pos hs, if_pos ⟨hs.1, hs.2, r, hs.2.symm⟩]
    · rw [if_neg hs, if_neg fun h => hs ⟨h.1, h.2.1⟩]
  · rw [if_neg (show ¬(n = 0 ∧ s = s' ∧ s ∈ Set.range f) from fun h' => h (h'.2.1 ▸ h'.2.2))]
    exact (tsum_congr fun r => by rw [if_neg fun h' => h ⟨r, h'.symm⟩, mul_zero]).trans tsum_zero

theorem one_joint : (TKer.one : TKer N JLink JLink) =
    (em Sum.inl : TKer N JLink (Link ℤ)).mul (em Sum.inl).adj + (em Sum.inr : TKer N JLink (Link ℤ)).mul (em Sum.inr).adj := by
  funext n s s'
  show _ = ((em Sum.inl : TKer N JLink (Link ℤ)).mul (em Sum.inl).adj) n s s' +
    ((em Sum.inr : TKer N JLink (Link ℤ)).mul (em Sum.inr).adj) n s s'
  rw [em_mul_adj _ Sum.inl_injective, em_mul_adj _ Sum.inr_injective, TKer.one]
  rcases s with s | s <;> simp

theorem coarse_iff {x : Pt ℤ} : InCoarseZ b x ↔ x ∈ Set.range (coarseZ b) := by
  constructor
  · intro h
    choose y hy using h
    exact ⟨y, funext fun i => (hy i).symm⟩
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩

theorem intOne_eq (hb : 1 ≤ b) : (intOne b : TKer N (Pt ℤ) (Pt ℤ)) =
    TKer.one - (em (coarseZ b) : TKer N (Pt ℤ) (Pt ℤ)).mul (em (coarseZ b)).adj := by
  classical
  funext n x x'
  show _ = TKer.one n x x' - ((em (coarseZ b) : TKer N (Pt ℤ) (Pt ℤ)).mul (em (coarseZ b)).adj) n x x'
  rw [em_mul_adj _ (Lib.Misc.coarseZ_injective_Fluctuation _ hb), TKer.one, intOne]
  simp only [← coarse_iff]
  by_cases h1 : n = 0 <;> by_cases h2 : x = x' <;> by_cases h3 : InCoarseZ b x <;> simp [h1, h2, h3]
  all_goals simp_all

theorem restrZ_eq : (M3.Joint.restrZ b : TKer N (Pt ℤ) (Pt ℤ)) = (em (coarseZ b)).adj := by
  funext n y x
  unfold M3.Joint.restrZ TKer.adj em
  by_cases h : n = 0 ∧ x = coarseZ b y
  · rw [if_pos h, if_pos h, Matrix.transpose_one]
  · rw [if_neg h, if_neg h, Matrix.transpose_zero]

end YMFlow.M3.Proofs.Generator
