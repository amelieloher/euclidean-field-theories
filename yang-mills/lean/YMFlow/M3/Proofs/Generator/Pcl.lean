module

public import YMFlow.M3.Proofs.Generator.Wirk

/-!
# l.generator, helper: the classes of the two pairs

`𝒢₋`, `𝒢₊` are `𝕊G̊_R𝕊*` up to `O₀`, `𝒩₋`, `𝒩₊` are `O₁`; the closure of the classes under `a = 𝒟∘⁺(1,-𝓘)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

/-! ## Affine fields -/

theorem one_maps {S : Type} [DecidableEq S] (f : S → Lie N) : (TKer.one : TKer N S S).MapsAtZero f f := fun s => by
  have h1 : ∀ s', s' ≠ s → matAct ((TKer.one : TKer N S S) 0 s s') (f s') = 0 := fun s' h => by
    rw [TKer.one, if_neg fun h' => h h'.2.symm, ← zero_smul ℝ (1 : LieEnd N), YMFlow.Lib.SUChart.matAct_smul_left, zero_smul]
  have h2 : matAct ((TKer.one : TKer N S S) 0 s s) (f s) = f s := by
    rw [TKer.one, if_pos ⟨rfl, rfl⟩, YMFlow.Lib.SUChart.matAct_one]
  refine ⟨summable_of_ne_finset_zero (s := {s}) fun s' hs => ?_, ?_⟩
  · rw [h1 s' (by simpa using hs), norm_zero]
  · exact (tsum_eq_single s h1).trans h2

theorem maps_jcol {A B : TKer N (Link ℤ) (Link ℤ)} {f : Link ℤ → Lie N} {g : JLink → Lie N}
    (hA : A.MapsAtZero f fun e => g (.inl e)) (hB : B.MapsAtZero f fun e => g (.inr e)) : (TKer.jcol A B).MapsAtZero f g := fun e => by
  rcases e with e | e
  · exact hA e
  · exact hB e

theorem maps_XiF (h : (QprimeKer K X).ReproducesAffine linkSites.pos (fun _ => 1) Prod.snd (fineLinkSites K.b).pos
    (fun _ => (K.b : ℝ)⁻¹) Prod.snd) (c : Option Dir → Lie N) (d : Dir → Option Dir → Lie N) :
    (XiF K X).MapsAtZero (Compositions.jAffine K.b .fineL c d) (Compositions.jAffine K.b .joint c d) :=
  maps_jcol (one_maps _) (h (fun i => c (some i)) fun k i => d k (some i))

theorem maps_Xc (h : (J.Itil K X).ReproducesAffine (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd linkSites.pos
    (fun _ => 1) Prod.snd) (c : Option Dir → Lie N) (d : Dir → Option Dir → Lie N) :
    (XiC (J.Itil K X)).MapsAtZero (Compositions.jAffine K.b .coarseL c d) (Compositions.jAffine K.b .joint c d) :=
  maps_jcol (h (fun i => c (some i)) fun k i => d k (some i)) (one_maps _)

theorem block_one : (TKer.jblock 0 0 0 TKer.one : TKer N JLink JLink) = (iCk N).mul (iCk N).adj := by
  funext n s s'
  rcases s' with e' | e'
  · rw [iCk, mul_em_adj_off _ _ _ fun r => Sum.inl_ne_inr]; rcases s with e | e <;> rfl
  · rw [iCk, mul_em_adj_at _ Sum.inr_injective]
    rcases s with e | e
    · exact (if_neg fun h => Sum.inl_ne_inr h.2).symm
    · show (TKer.one : TKer N (Link ℤ) (Link ℤ)) n e e' = _
      unfold TKer.one em
      simp only [Sum.inr.injEq]

theorem jk_smul {b : ℕ} {κ κ' : JSpace} {F : TKer N κ.Ty κ'.Ty} (r : ℝ) (h : Jk X b κ κ' F) : Jk X b κ κ' (r • F) := by
  obtain ⟨C, c, hc, h1⟩ := h.exp
  obtain ⟨h2, h3⟩ := comm_rsmul r ⟨h.mag, h.col⟩
  refine ⟨⟨|r| * C, c, hc, fun j s s' α β => ?_⟩, h2, h3⟩
  refine (le_of_eq (congrArg abs (congrFun (congrFun (fc_rsmul X _ _ r F j s s') α) β))).trans ?_
  show |r * fc X (κ.sites b) (κ'.sites b) F j s s' α β| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 j s s' α β) (abs_nonneg r)

section Facts

variable (hJo : Joint.Stmt N ε K) (hC : Compositions.Stmt N) (hSl : Slow.Stmt N ε K) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q)
  (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
include hJo hC hSl hS hq hX hV

/-- **The class of `𝒢₋`.** -/
theorem cls_Gm : Rep X K.b .joint .joint 0 fun R => (J.pairMinus K X R).1 - sGsKer K.b X R := by
  have hb : 1 ≤ K.b := (fact_b K).1
  obtain ⟨-, -, -, -, -, -, hA, -⟩ := hSl q hq Fd X hX J hV.2
  have jX := (jk_XiF hJo hq hX hV).1
  have h1 := Ld.mul_r hC hX hb (gd_gG hb) jX (maps_XiF hA) (ld_Gf hS (by omega) hX.le hV hb)
  have h2 := Ld.mul_l hC hX hb (gd_gG hb) jX (maps_XiF hA) h1
  have jC : Jk X K.b .joint .coarseL (iCk N) := jk_iC hb
  have h3 := jC.mul_r hC hX hb (jC.rep hC hX hb 0)
  refine (Rep.add h2 h3).congr fun R _ => ?_
  rw [sGs_eq hb, ← block_one]
  show (XiF K X).mul ((J.Gf K.b (K.b * R)).mul (XiF K X).adj) + TKer.jblock 0 0 0 TKer.one - _ = _
  abel

/-- **The class of `𝒢₊`.** -/
theorem cls_Gp : Rep X K.b .joint .joint 0 fun R => (J.pairPlus K X R).1 - sGsKer K.b X R := by
  have hb : 1 ≤ K.b := (fact_b K).1
  obtain ⟨-, -, -, -, -, -, -, hA, -⟩ := hSl q hq Fd X hX J hV.2
  have jX := (jk_Xc hJo hq hX hV).1
  have h1 := Ld.mul_r hC hX hb (gd_gG hb) jX (maps_Xc hA) (ld_Gc hS (by omega) hX.le hV hb)
  have h2 := Ld.mul_l hC hX hb (gd_gG hb) jX (maps_Xc hA) h1
  have h3 := (jk_Ph hJo hS hq hX hV).1.rep hC hX hb 0
  refine (Rep.add h2 h3).congr fun R _ => ?_
  rw [sGs_eq hb]
  show TKer.jblock J.Go 0 0 0 + (XiC (J.Itil K X)).mul ((J.Gc R).mul (XiC (J.Itil K X)).adj) - _ =
    _ - _ + TKer.jblock J.Go 0 0 0
  abel

omit hC hJo hSl in
theorem cls_Nf : Rep X K.b .fineP .fineL 1 fun R => (J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj :=
  (ld_Nf hS (by omega) hX.le hV (fact_b K).1).rep (fact_b K).1 ((gd_gN (fact_b K).1).smul _)

omit hC hJo hSl in
theorem cls_Nc : Rep X K.b .coarseP .coarseL 1 fun R => (J.Sc R).mul (Dker0 X).adj :=
  (ld_Nc hS (by omega) hX.le hV (fact_b K).1).rep (fact_b K).1 (gd_gN (fact_b K).1)

omit hJo hSl hC hS hq hX hV in
theorem Nm_eq (R : ℝ) : (J.pairMinus K X R).2 = ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).mul (iFk N).adj := by
  show TKer.jrow _ 0 = _
  rw [jrow_eq]
  have : (0 : TKer N (Pt ℤ) (Link ℤ)).mul (iCk N).adj = 0 := by
    funext n s s'
    unfold TKer.mul
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    · exact (tsum_congr fun r => zero_mul _).trans tsum_zero
    · rfl
  rw [this, add_zero]

omit hJo hSl in
/-- **The class of `𝒩₋`.** -/
theorem cls_Nm : Rep X K.b .fineP .joint 1 fun R => (J.pairMinus K X R).2 :=
  ((jk_iF (fact_b K).1).mul_r hC hX (fact_b K).1 (cls_Nf hS hq hX hV)).congr fun R _ => Nm_eq R

end Facts

end YMFlow.M3.Proofs.Generator
