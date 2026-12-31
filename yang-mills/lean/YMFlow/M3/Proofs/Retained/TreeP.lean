module

public import YMFlow.M3.Proofs.Retained.PairL
public import YMFlow.M3.Proofs.Retained.JSys
public import YMFlow.Lib.Graphs.RAA4

/-!
# x.retained, stage L5: the pair of the tree gauge

`lpT`: the inverse `mGT` of the Hessian on the links off the tree and the inverse `mL` of `𝒟` on the tree are a pair `LP` of the joint space.
`gT_l`, `mL_r`: the first vanishes on the tree, the second off it.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward YMFlow.Lib.Graphs CategoryTheory
open scoped Classical

/-- Comparable weights have the same local kernels. -/
theorem ll_wt {α β : Type} {w w' : α → ℝ} {v v' : β → ℝ} (hw : IsWt w) (hw' : IsWt w') (hv : IsWt v) (hv' : IsWt v') {c : ℝ} (hc : 1 ≤ c)
    (h1 : ∀ a, w' a ≤ w a) (h2 : ∀ a, w a ≤ c * w' a) (h3 : ∀ b, v' b ≤ v b) (h4 : ∀ b, v b ≤ c * v' b) {A : α → β → T3} (h : LL w v A) :
    LL w' v' A := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨m, C, hC, h⟩ := h.1 k
    refine ⟨m, C * c ^ m, by positivity, fun a b => ?_⟩
    calc _ ≤ n3 (A a b) * v b ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv'.pos b).le (h3 b) k) (n3_nonneg _)
      _ ≤ C * w a ^ m := h a b
      _ ≤ C * (c * w' a) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw.pos a).le (h2 a) m) hC
      _ = _ := by rw [mul_pow]; ring
  · obtain ⟨m, C, hC, h⟩ := h.2 k
    refine ⟨m, C * c ^ m, by positivity, fun b a => ?_⟩
    calc _ ≤ n3 (A a b) * w a ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw'.pos a).le (h1 a) k) (n3_nonneg _)
      _ ≤ C * v b ^ m := h b a
      _ ≤ C * (c * v' b) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv.pos b).le (h4 b) m) hC
      _ = _ := by rw [mul_pow]; ring

/-- Weights at scaled positions. -/
theorem wt_scale {b : ℕ} (hb : 0 < b) (x : Dir → ℝ) : 1 + enorm4 ((b : ℝ)⁻¹ • x) ≤ 1 + enorm4 x ∧ 1 + enorm4 x ≤ b * (1 + enorm4 ((b : ℝ)⁻¹ • x)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  rw [YMFlow.Lib.Misc.enorm4_smul (by positivity)]
  refine ⟨?_, ?_⟩
  · have := mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hb1); linarith
  · rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity)]; linarith

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem eK_lab (a b : FLab N) : eK K W0 X a b = rF fl (vJS K W0 W1 H X).K a b := by
  unfold eK
  rw [fine_joint]
  show _ = T3.mk (jointPhiVert K W0 X ![fl a, fl b])
  congr 2; funext r; fin_cases r <;> rfl

theorem kd_cat (j : JB K W0 W1 H X) : mK K W0 X ≫ mD K.b X = 0 := hom_ext (funext fun a => funext fun φ => by
  show ∑' k, eK K W0 X a k * tl (fineD K.b X).lab k φ = 0
  by_cases q : inn K.b φ
  · have e := congrFun (congrFun (j.loc.rF_rH (vJS K W0 W1 H X).K j.loc.ok.D_supp) a) ⟨φ, q⟩
    refine Eq.trans (tsum_congr fun k => ?_) (e.trans (j.kd (fl a) φ))
    rw [eK_lab (W1 := W1) (H := H), fineD_in (W0 := W0) (W1 := W1) (H := H) k q]; rfl
  · exact (tsum_congr fun k => by rw [fineD_out k q, mul_zero]).trans tsum_zero)

theorem gT_sym (h : IsTreeInv0 K W0 X G0) (a b : FLab N) : (mGT h).m a b = (mGT h).m b a :=
  (congrFun (congrFun (congrArg LMat.m (gT_both h).1) a) b).symm

/-- The inverse vanishes on the tree. -/
theorem gT_l (h : IsTreeInv0 K W0 X G0) {a : FLab N} (ha : inTree K.b a.1) (b : FLab N) : (mGT h).m a b = 0 := by
  have e : mf N K.b ≫ mGT h = mGT h := rinv_left (mf_G0 h)
  rw [← congrFun (congrFun (congrArg LMat.m e) a) b, mf, pr_comp, if_neg (not_not.2 ha)]

section
variable [Nontrivial (CV N)]

/-- The inverse of `𝒟` on the tree vanishes off the tree. -/
theorem mL_r (φ : GLab N) {a : FLab N} (ha : ¬ inTree K.b a.1) : (mL (N := N) (Lib.Misc.K_b_pos K) X).m φ a = 0 := by
  have e0 : mL0 (N := N) (Lib.Misc.K_b_pos K) ≫ mq N K.b = mL0 (Lib.Misc.K_b_pos K) := hom_ext (funext fun φ => funext fun a => by
    rw [mq, comp_pr]
    by_cases q : inTree K.b a.1
    · rw [if_pos q]
    · rw [if_neg q]; exact (if_pos (Or.inr q)).symm)
  have q2 : mq N K.b ≫ mq N K.b = mq N K.b := pr_pr _ _
  have e1 : ∀ {E : Fw N ⟶ Fw N}, E ≫ mq N K.b = E → mL0 (N := N) (Lib.Misc.K_b_pos K) ≫ (𝟙 (Fw N) + E + E ≫ E) ≫ mq N K.b =
      mL0 (N := N) (Lib.Misc.K_b_pos K) ≫ (𝟙 (Fw N) + E + E ≫ E) := fun {E} h => by
    rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, h, Category.id_comp, Preadditive.comp_add, Preadditive.comp_add, e0,
      Preadditive.comp_add, Preadditive.comp_add, Category.comp_id]
  have e2 : defE (mq N K.b ≫ mD K.b X) (mL0 (N := N) (Lib.Misc.K_b_pos K)) (mq N K.b) ≫ mq N K.b =
      defE (mq N K.b ≫ mD K.b X) (mL0 (N := N) (Lib.Misc.K_b_pos K)) (mq N K.b) := by
    unfold defE
    rw [Preadditive.sub_comp, q2, Category.assoc, e0]
  have e3 : mL (N := N) (Lib.Misc.K_b_pos K) X ≫ mq N K.b = mL (Lib.Misc.K_b_pos K) X := by
    unfold mL rinv
    rw [Category.assoc]
    exact e1 e2
  rw [← congrFun (congrFun (congrArg LMat.m e3) φ) a, mq, comp_pr, if_neg ha]

/-- `L𝒟 = 1` on the internal functions. -/
theorem L_D (j : JB K W0 W1 H X) (h : IsTreeInv0 K W0 X G0) : mJ N K.b ≫ mL (N := N) (Lib.Misc.K_b_pos K) X ≫ mD K.b X = mJ N K.b := by
  have hKD := kd_cat j
  have p := tree_pair hKD (tree_D (Lib.Misc.K_b_pos K) X) (gT_both h).2
  have e1 : mD K.b X ≫ mL (N := N) (Lib.Misc.K_b_pos K) X ≫ mD K.b X = mD K.b X := by
    have q := congrArg (· ≫ mD K.b X) p
    simp only [Category.assoc, hKD, Limits.comp_zero, Preadditive.sub_comp, Category.id_comp] at q
    exact (sub_eq_zero.1 q.symm).symm
  have l := lapInv_D (N := N) (Lib.Misc.K_b_pos K) X
  rw [← l.inv]
  simp only [Category.assoc, e1]

/-- **The pair of the tree gauge.** -/
theorem lpT (j : JB K W0 W1 H X) (h : IsTreeInv0 K W0 X G0) :
    LP (vJS K W0 W1 H X) fl (inn K.b) (mGT h).m fun ψ a => (mL (N := N) (Lib.Misc.K_b_pos K) X).m ψ.1 a := by
  have hb := Lib.Misc.K_b_pos K
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast hb
  have hw : IsWt (wS (N := N) (fineLinkSites K.b)) := wF_wt j
  have hz : IsWt (wS (N := N) (finePtSites K.b)) := j.loc.ok.hG
  have p := tree_pair (kd_cat j) (tree_D hb X) (gT_both h).2
  have lG : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (mGT h).m :=
    ll_wt (Fw N).h hw (Fw N).h hw hb1 (fun a => (wt_scale hb _).1) (fun a => (wt_scale hb _).2) (fun a => (wt_scale hb _).1)
      (fun a => (wt_scale hb _).2) (mGT h).ll
  have lM : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (mL (N := N) hb X).m :=
    ll_wt (Gw N).h hz (Fw N).h hw hb1 (fun a => (wt_scale hb _).1) (fun a => (wt_scale hb _).2) (fun a => (wt_scale hb _).1)
      (fun a => (wt_scale hb _).2) (mL hb X).ll
  refine ⟨lG, LL.res lM Subtype.val id, gT_sym h, fun a b => ?_, ?_⟩
  · have e := congrFun (congrFun (congrArg LMat.m p) a) b
    rw [comp_m, sub_m, comp_m] at e
    have e1 : mm (mGT h).m (rF fl (vJS K W0 W1 H X).K) a b = mm (mGT h).m (mK K W0 X).m a b :=
      tsum_congr fun k => congrArg (_ * ·) (eK_lab k b).symm
    have e2 : mm (rH fl (inn K.b) (vJS K W0 W1 H X).D) (fun ψ a => (mL (N := N) hb X).m ψ.1 a) a b = mm (mD K.b X).m (mL (N := N) hb X).m a b := by
      refine Eq.trans (tsum_congr fun ψ => ?_) (res_sum Subtype.val_injective (u := fun φ => (mD K.b X).m a φ * (mL (N := N) hb X).m φ b) fun φ hφ => ?_)
      · exact congrArg (· * _) (fineD_in a ψ.2).symm
      · show tl (fineD K.b X).lab a φ * _ = 0
        rw [fineD_out a fun q => hφ ⟨φ, q⟩ rfl, zero_mul]
    refine (congrArg₂ (· + ·) (e1.trans e) e2).trans ?_
    have e3 : (𝟙 (Fw N) : Fw N ⟶ Fw N).m a b = J1 a b := by
      let J : LMat (Fw N) (Fw N) := ⟨J1, J1_ll (Fw N).h⟩
      have e4 : (𝟙 (Fw N) : Fw N ⟶ Fw N) ≫ J = J := Category.id_comp (X := Fw N) (Y := Fw N) J
      have e5 : mm (𝟙 (Fw N) : Fw N ⟶ Fw N).m J.m = J.m := congrArg LMat.m e4
      exact congrFun (congrFun ((mm_J1 (𝟙 (Fw N) : Fw N ⟶ Fw N).m).symm.trans e5) a) b
    exact (sub_add_cancel _ _).trans e3
  · funext φ ψ
    have e := congrFun (congrFun (congrArg LMat.m (L_D j h)) φ.1) ψ.1
    have hi : ¬ InCoarseZ K.b φ.1.1 := fun q => φ.2 ((coP_iff _ _).2 q)
    rw [mJ, pr_comp, if_pos hi, pr_m, comp_m] at e
    refine Eq.trans (tsum_congr fun k => ?_) (e.trans ?_)
    · exact congrArg (_ * ·) (fineD_in k ψ.2).symm
    · rw [J1_eq]; unfold I3
      by_cases q : φ = ψ
      · rw [if_pos q, if_pos ⟨congrArg Subtype.val q, hi⟩]
      · rw [if_neg q, if_neg fun r => q (Subtype.ext r.1)]

end

end YMFlow.M3.Proofs.Retained
