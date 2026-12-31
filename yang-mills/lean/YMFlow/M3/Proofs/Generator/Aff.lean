module

public import YMFlow.M3.Proofs.Generator.KExp
public import YMFlow.M3.Proofs.Generator.Mn
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK4
public import YMFlow.Lib.Resolvent.PK5
public import YMFlow.Lib.Ward.RJ1
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.generator, helper: `𝒦` annihilates the affine fields, `𝒟` the constants; `𝒟` in transport frames
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.SUChart

variable {N b : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **`𝒦` annihilates the affine fields at `t = 0`.** -/
theorem K_aff (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (b : ℕ) (c : Option Dir → Lie N)
    (d : Dir → Option Dir → Lie N) : (Kker (Fd.Winf 0).toLocalTerms X).MapsAtZero (Compositions.jAffine b .coarseL c d) 0 := by
  set W := (Fd.Winf 0).toLocalTerms
  set A := affineField (fun e : Link ℤ => (1 : ℝ) • midpt e) (fun _ => 1) Prod.snd (fun i => c (some i)) fun k i => d k (some i)
  have e1 : (Compositions.jAffine b .coarseL c d : Link ℤ → Lie N) = A := by
    funext e
    show (1 : ℝ) • (c (some e.2) + ∑ k, midpt e k • d k (some e.2)) = (1 : ℝ) • (c (some e.2) + ∑ k, ((1 : ℝ) • midpt e) k • d k (some e.2))
    simp only [one_smul]
  rw [e1]
  intro e
  have s1 : Summable fun e' => matAct (YMFlow.Lib.Resolvent.Cf W X e e') (A e') :=
    YMFlow.Lib.Resolvent.app_summable (YMFlow.Lib.Resolvent.RB_scale (YMFlow.Lib.Resolvent.Cf_RB W hX) (by rw [abs_one]))
      (YMFlow.Lib.Resolvent.lin_affineField _ 1 Prod.snd _ _) e
  have s2 : Summable fun e' => matAct (YMFlow.Lib.Resolvent.DD (N := N) e e') (A e') :=
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL e.tgt ∪ YMFlow.Lib.Misc.sL e.1) fun e' he => by
      rw [Finset.mem_union, not_or] at he
      rw [YMFlow.Lib.Resolvent.DD, DDs_sg, sg_eq_zero he.1, sg_eq_zero he.2, sub_zero, matAct_smul_left, zero_smul]
  have h1 := congrFun (YMFlow.Lib.Resolvent.app_Cf_affine Fd hX (σ := 1) (by rw [abs_one]) 1 (fun i => c (some i)) fun k i => d k (some i)) e
  have h2 := congrFun (YMFlow.Lib.Resolvent.app_DD_affine (N := N) 1 1 (fun i => c (some i)) fun k i => d k (some i)) e
  have e2 : ∀ e', matAct (Kker W X 0 e e') (A e') =
      matAct (YMFlow.Lib.Resolvent.Cf W X e e') (A e') - matAct (YMFlow.Lib.Resolvent.DD (N := N) e e') (A e') := fun e' => by
    rw [YMFlow.Lib.Resolvent.Kker_zero_eq W hX]
    unfold matAct
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    exact congrArg (· • _) (Finset.sum_congr rfl fun β _ => sub_mul _ _ _)
  refine ⟨(summable_norm_iff.2 (s1.sub s2)).congr fun e' => by rw [e2], ?_⟩
  show ∑' e', matAct (Kker W X 0 e e') (A e') = 0
  rw [tsum_congr e2, s1.tsum_sub s2]
  exact (congrArg₂ (· - ·) h1 h2).trans (sub_zero _)

/-- **`𝒟` annihilates the constants at `t = 0`.** -/
theorem D_const (X : Lie N) (b : ℕ) (c : Option Dir → Lie N) :
    (Dker0 X).MapsAtZero (Compositions.jAffine b .coarseP c 0) 0 := by
  have e1 : (Compositions.jAffine b .coarseP c 0 : Pt ℤ → Lie N) = fun _ => c none := by
    funext x
    show (1 : ℝ) • (c none + ∑ k, _ • (0 : Lie N)) = c none
    simp
  rw [e1]
  intro e
  have h1 : ∀ x, matAct (Dker0 X 0 e x) (c none) = YMFlow.Lib.Taylor.sg e x • c none := fun x => by
    rw [Dker0_zero, DD0_sg, matAct_smul_left, matAct_one]
  have h0 : ∀ x ∉ ({e.1, e.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg e x • c none = 0 := fun x hx => by
    by_contra h
    rcases YMFlow.Lib.Resolvent.sg_ne (left_ne_zero_of_smul h) with rfl | rfl <;> simp at hx
  refine ⟨summable_of_ne_finset_zero (s := {e.1, e.tgt}) fun x hx => by rw [h1, h0 x hx, norm_zero], ?_⟩
  show ∑' x, matAct (Dker0 X 0 e x) (c none) = 0
  rw [tsum_congr h1, tsum_eq_sum h0, Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e).symm, YMFlow.Lib.Laplace.sg_fst,
    YMFlow.Lib.Laplace.sg_tgt, neg_smul, neg_add_cancel]

/-- A kernel of finite range with bounded entries in transport frames decays exponentially. -/
theorem exp_range {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (B r : ℝ)
    (h0 : ∀ (j : Fin 3) s s' α β, |fc X dS dS' F j s s' α β| ≤ B)
    (hr : ∀ (j : Fin 3) s s', fc X dS dS' F j s s' ≠ 0 → enorm4 (dS.pos s - dS'.pos s') ≤ r) : F.ExpDecay X dS dS' := by
  refine ⟨|B| * Real.exp r, 1, one_pos, fun j s s' α β => ?_⟩
  by_cases h : fc X dS dS' F j s s' = 0
  · have h1 : taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) = 0 := congrFun (congrFun h α) β
    rw [h1, abs_zero]; positivity
  · refine ((h0 j s s' α β).trans (le_abs_self B)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by linarith [hr j s s' h]))

theorem D_ofFrame (X : Lie N) : Dker0 X = TKer.ofFrame X linkSites ptSites fun t e x => (FrD t x e).transpose := by
  have h := congrArg TKer.adj (adj_Dker0 X)
  rw [YMFlow.Lib.Resolvent.ofFrame_adj _ _ _ _ (commute_FrD X)] at h
  exact h

theorem fc_D (X : Lie N) (j : Fin 3) (e : Link ℤ) (x : Pt ℤ) :
    fc X linkSites ptSites (Dker0 X) j e x = if (j : ℕ) = 0 then (FrD 0 x e).transpose else 0 := by
  have h1 : ∀ t, (FrD (N := N) t x e).transpose = (FrD 0 x e).transpose := fun t => rfl
  have h2 : SmM fun t => (FrD (N := N) t x e).transpose := by simp only [h1]; exact SmM.const _
  rw [D_ofFrame]
  refine (tcM_frame_ofFrame X linkSites ptSites _ e x h2 j).trans ?_
  simp only [h1]
  split_ifs with hj
  · rw [hj]; exact tcM_zero_const _
  · funext α β
    simp only [tcM_Scaling, taylorCoeff]
    rw [iteratedDeriv_const, if_neg hj, zero_div]; rfl

/-- **`𝒟` decays exponentially in transport frames.** -/
theorem D_exp (X : Lie N) : (Dker0 X).ExpDecay X linkSites ptSites := by
  refine exp_range 2 2 (fun j e x α β => ?_) fun j e x h => ?_
  · rw [fc_D]
    unfold FrD
    split_ifs <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  · rw [fc_D] at h
    have h1 : e.1 = x ∨ e.tgt = x := by
      by_contra h2
      rw [not_or] at h2
      refine h ?_
      unfold FrD
      simp [h2.1, h2.2]
    refine (YMFlow.Lib.Poly.enorm4_le _).trans ?_
    have h3 : ‖midpt e - ptR x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rcases h1 with rfl | rfl
      · simp only [midpt, ptR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Real.norm_eq_abs]
        split_ifs <;> norm_num
      · simp only [midpt, ptR, Link.tgt, unit, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          Real.norm_eq_abs, Int.cast_add]
        split_ifs <;> norm_num
    show 2 * ‖midpt e - ptR x‖ ≤ 2
    linarith

end YMFlow.M3.Proofs.Generator
