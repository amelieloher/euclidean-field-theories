module

public import YMFlow.M3.Proofs.Ends.EndM
public import YMFlow.M3.Proofs.Ends.RetW

/-!
# l.ends, helper: the gapped graphs at `ϑ = 0`

The gapped line at `ϑ = 0` is the identity on the coarse labels. There the vertices do not depend on `t`, the cubic vertex and the tadpole vanish, and
`𝒩° = 0`: the gapped graphs have no coefficient of `t²` (`gap_minus`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- A sum of terms without a coefficient of `t²` has none, convergent or not. -/
theorem tsum_two {A : Type} {f : A → T3} (h : ∀ a, f a 2 = 0) : (∑' a, f a) 2 = 0 := by
  by_cases hs : Summable f
  · rw [T3.tsum_apply hs 2, tsum_congr h, tsum_zero]
  · rw [tsum_eq_zero_of_not_summable hs]; rfl

theorem cs_two {S I : Type} {cp : S → Pt ℤ} {k : I} {D : (I → S × LieIdx N) → T3} (h : ∀ g, D g 2 = 0) : cs cp k D 2 = 0 := by
  unfold cs
  refine tsum_two fun g => ?_
  split_ifs
  · exact h g
  · rfl

/-! ## The identity on the coarse labels -/

theorem gO_cl (q q' : FLab N) : kf (gO N) ![cl q, cl q'] = if q = q' then 1 else 0 := by
  obtain ⟨e, α⟩ := q
  obtain ⟨e', β⟩ := q'
  refine T3.ext fun n => ?_
  show (TKer.one : TKer N (Link ℤ) (Link ℤ)) n e e' α β = _
  unfold TKer.one
  by_cases h : e = e'
  · subst h
    by_cases h' : α = β
    · subst h'
      rw [if_pos rfl]
      have z : ∀ n : Fin 3, n ≠ 0 → (if n = 0 ∧ e = e then (1 : LieEnd N) else 0) α α = 0 := fun n hn => by rw [if_neg fun q => hn q.1]; rfl
      fin_cases n
      · exact (congrFun (congrFun (if_pos ⟨rfl, rfl⟩) α) α).trans (Matrix.one_apply_eq α)
      · exact z 1 (by decide)
      · exact z 2 (by decide)
    · have : ((e, α) : FLab N) ≠ (e, β) := fun q => h' (Prod.ext_iff.1 q).2
      rw [if_neg this]
      fin_cases n <;> simp [h']
  · have : ((e, α) : FLab N) ≠ (e', β) := fun q => h (Prod.ext_iff.1 q).1
    rw [if_neg this, if_neg fun q => h q.2]
    rfl

theorem gO_ne {x : Fin 2 → JLab N} (h : kf (gO N) x ≠ 0) : ∃ q : FLab N, ![cl q, cl q] = x := by
  obtain ⟨z, rfl⟩ := GP_supp TKer.one x h
  have e : (lz Sum.inr z : Fin 2 → JLab N) = ![cl (z 0), cl (z 1)] := by funext r; fin_cases r <;> rfl
  rw [e, gO_cl] at h
  rw [e]
  by_cases q : z 0 = z 1
  · exact ⟨z 0, by rw [← q]⟩
  · exact absurd (if_neg q) h

/-- A sum against the gapped line runs over the coarse labels. -/
theorem gO_sum (f : (Fin 2 → JLab N) → T3) : ∑' y, f y * kf (gO N) y = ∑' q : FLab N, f ![cl q, cl q] := by
  have hi : Function.Injective fun q : FLab N => (![cl q, cl q] : Fin 2 → JLab N) := fun _ _ h => cl_inj (congrFun h 0)
  refine (hi.tsum_eq fun y hy => gO_ne (right_ne_zero_of_mul hy)).symm.trans (tsum_congr fun q => ?_)
  show f ![cl q, cl q] * kf (gO N) ![cl q, cl q] = _
  rw [gO_cl, if_pos rfl, mul_one]

theorem gO_sm {f : (Fin 2 → JLab N) → T3} (h : Sm fun y => f y * kf (gO N) y) : Sm fun q : FLab N => f ![cl q, cl q] := by
  have hi : Function.Injective fun q : FLab N => (![cl q, cl q] : Fin 2 → JLab N) := fun _ _ h => cl_inj (congrFun h 0)
  refine (h.comp_inj hi).congr fun q => congrArg n3 ?_
  show f ![cl q, cl q] * kf (gO N) ![cl q, cl q] = _
  rw [gO_cl, if_pos rfl, mul_one]

/-! ## The vertices at coarse labels -/

section Vert

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {τ : ℝ} (hτ : CpTau K X τ)

include hτ in
theorem phV_c4 (p : Fin 4 → FLab N) : phV K X W0 (fun r => cl (p r)) 2 = 0 := by
  rw [phV_split W0 hτ, extS_cl (phF K X W0) (a := fun r => cl (p r)) (r := 0) (p := p 0) rfl, zero_add]
  refine tsum_two fun f => ?_
  by_cases h : ∀ r, (p r).1 = f
  · obtain ⟨a, ha⟩ := cp_gggg hτ f fun r => (p r).2
    have e : (fun r => cl (p r) : Fin 4 → JLab N) = fun r => cl (f, (p r).2) := funext fun r => congrArg cl (Prod.ext (h r) rfl)
    rw [e, ha, T3.smul_apply, T3.one_apply2, mul_zero]
  · obtain ⟨r, hr⟩ := not_forall.1 h
    rw [jT_off (trm_cp hτ f) _ (r := r) fun q => hr (inr_cpK q)]
    rfl

theorem wV_c2 (q : FLab N) : wV K X W1 H ![cl q, cl q] 2 = 0 := by
  rw [wV_split W1 H, extS_cl (wF K X W1 H) (a := ![cl q, cl q]) (r := 0) (p := q) rfl, zero_add]
  refine tsum_two fun f => ?_
  by_cases h : q.1 = f
  · subst h
    obtain ⟨a, ha⟩ := haar_gg (X := X) q.1 K H q.2 q.2
    have e : (![cl q, cl q] : Fin 2 → JLab N) = ![cl (q.1, q.2), cl (q.1, q.2)] := rfl
    rw [e, ha, T3.smul_apply, T3.one_apply2, mul_zero]
  · rw [jT_off (trm_haar (K := K) f H) _ (r := 0) fun k => h (inr_cpK k)]
    rfl

theorem wV_c1 (q : FLab N) : wV K X W1 H ![cl q] = 0 := by
  rw [wV_split W1 H, extS_cl (wF K X W1 H) (a := ![cl q]) (r := 0) (p := q) rfl, zero_add]
  refine (tsum_congr fun f => ?_).trans tsum_zero
  by_cases h : q.1 = f
  · subst h
    have e : (![cl q] : Fin 1 → JLab N) = fun r => inK K (![cG1 K q.1 q.2] r) := by funext r; fin_cases r; rfl
    rw [e, jT_on (trm_haar (K := K) q.1 H)]
    exact (tT_congr (Filter.Eventually.of_forall fun t => haar_one H q.1 t _)).trans ((tT_const 0).trans (zero_smul _ _))
  · exact jT_off (trm_haar (K := K) f H) _ (r := 0) fun k => h (inr_cpK k)

theorem gg2_zero (x : Fin 2 → JLab N) : gg2 (jD2 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab) x = 0 :=
  (tsum_congr fun _ => zero_mul _).trans tsum_zero

theorem gg1_zero (x : Fin 2 → JLab N) : gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab) x = 0 :=
  (tsum_congr fun _ => mul_eq_zero_of_left (zero_mul _) _).trans tsum_zero

theorem gt_zero (i : JLab N) : gt (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab) i = 0 :=
  (tsum_congr fun _ => zero_mul _).trans tsum_zero

include hτ in
/-- **The gapped tadpole at `ϑ = 0` vanishes at the coarse labels.** -/
theorem pG_cl (hg : GKer K.b X (gO N) 0) (q : FLab N) : pG W0 W1 H K X (gO N) 0 (cl q) = 0 := by
  have e : tad (phV K X W0) (kf (gO N)) (cl q) = 0 := by
    unfold tad
    rw [gO_sum fun y => phV K X W0 ![cl q, y 0, y 1]]
    exact (tsum_congr fun q' => phV_cc W0 hτ _ q' q').trans tsum_zero
  rw [pG_eq hg, gt_zero, e, wV_c1 W1 H, smul_zero, smul_zero, add_zero, add_zero]

/-- A factor of the gapped line. -/
private theorem one (f : T3) (x : Fin 2 → JLab N) (h : kf (gO N) x ≠ 0 → f 2 = 0) : (f * kf (gO N) x) 2 = 0 := by
  by_cases q : kf (gO N) x = 0
  · rw [q, mul_zero]; rfl
  · obtain ⟨p, rfl⟩ := gO_ne q
    rw [gO_cl, if_pos rfl, mul_one]
    exact h q

private theorem g1 : (qd (jCellPt K.b) (wG W1 H K X 0) (kf (gO N))) 2 = 0 := cs_two fun x => one _ x fun q => by
  obtain ⟨p, rfl⟩ := gO_ne q
  unfold wG
  rw [gg2_zero, smul_zero, add_zero]
  exact wV_c2 W1 H p

private theorem g2 : (qd (jCellPt K.b) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab)) (kf (gO N))) 2 = 0 := cs_two fun x => by
  rw [gg1_zero, zero_mul]; rfl

include hτ in
private theorem g3 : (qua (jCellPt K.b) (phQ K X W0) (kf (gO N)) (kf (gO N))) 2 = 0 := cs_two fun z => by
  rw [← mul_assoc]
  refine one _ _ fun q => one _ _ fun q' => ?_
  obtain ⟨p, hp⟩ := gO_ne q
  obtain ⟨p', hp'⟩ := gO_ne q'
  have e : phQ K X W0 z = phV K X W0 fun r => cl ((![p', p', p, p] : Fin 4 → FLab N) r) := congrArg (phV K X W0) (funext fun r => by
    fin_cases r
    exacts [(congrFun hp' 0).symm, (congrFun hp' 1).symm, (congrFun hp 0).symm, (congrFun hp 1).symm])
  rw [e]
  exact phV_c4 W0 hτ _

include hτ in
private theorem g4 : (cub (jCellPt K.b) (phV K X W0) (fun _ => 1) ![kf (gO N), kf (gO N), kf (gO N)]) 2 = 0 := cs_two fun z => by
  rw [L3_eq, cons3_0, cons3_1, cons3_2]
  by_cases q1 : kf (gO N) ![z (.inl 1), z (.inr 1)] = 0
  · rw [q1, mul_zero, zero_mul, mul_zero, smul_zero]; rfl
  by_cases q2 : kf (gO N) ![z (.inl 2), z (.inr 2)] = 0
  · rw [q2, mul_zero, mul_zero, smul_zero]; rfl
  obtain ⟨p, hp⟩ := gO_ne q1
  obtain ⟨p', hp'⟩ := gO_ne q2
  have e : (fun r => z (.inl r)) = ![z (.inl 0), cl p, cl p'] := funext fun r => by
    fin_cases r
    exacts [rfl, (congrFun hp 0).symm, (congrFun hp' 0).symm]
  have e0 : VV (phV K X W0) z = 0 := by
    unfold VV
    rw [e, phV_cc W0 hτ, zero_mul]
  rw [e0, zero_mul, smul_zero]; rfl

include hτ in
private theorem g5 (hg : GKer K.b X (gO N) 0) :
    (pai (jCellPt K.b) (kf (gO N)) (pG W0 W1 H K X (gO N) 0) (pG W0 W1 H K X (gO N) 0)) 2 = 0 := cs_two fun x => by
  by_cases q : kf (gO N) x = 0
  · rw [q, mul_zero, zero_mul]; rfl
  · obtain ⟨p, rfl⟩ := gO_ne q
    have : pG W0 W1 H K X (gO N) 0 ((![cl p, cl p] : Fin 2 → JLab N) 0) = 0 := pG_cl W0 W1 H hτ hg p
    rw [this, zero_mul, zero_mul]; rfl

private theorem five {a b c d e : T3} (h1 : a 2 = 0) (h2 : b 2 = 0) (h3 : c 2 = 0) (h4 : d 2 = 0) (h5 : e 2 = 0) :
    ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (1 / 8 : ℝ) • c + (-(1 / 12) : ℝ) • d + (-(1 / 2) : ℝ) • e) 2 = 0 := by
  simp only [T3.add_apply, T3.smul_apply, h1, h2, h3, h4, h5, mul_zero, add_zero]

include hτ in
/-- **The gapped graphs at `ϑ = 0` have no coefficient of `t²`.** -/
theorem gap_minus (hg : GKer K.b X (gO N) 0) :
    (gap (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X 0) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab))
      (pG W0 W1 H K X (gO N) 0) (kf (gO N))) 2 = 0 :=
  five (g1 W1 H) g2 (g3 W0 hτ) (g4 W0 hτ) (g5 W0 W1 H hτ hg)

end Vert

end YMFlow.M3.Proofs.Ends
