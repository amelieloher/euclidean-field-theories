module

public import YMFlow.Lib.Graphs.RAA3

/-!
# YMFlow.Lib.Graphs.RAA4

Library subject `Graphs`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Graphs.PairS`
- `YMFlow.M3.Proofs.Graphs.PairK`
- `YMFlow.M3.Proofs.Graphs.PairG`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Graphs.PairS`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {b : ℕ} (hb : 0 < b) [Nontrivial (CV N)]

theorem cabs_one_int : CoordAbs.cabs (1 : ℤ) ≤ 1 := le_rfl

omit [Nontrivial (CV N)] in
theorem dirDeriv_fin0 {R : Type} [CommRing R] [DecidableEq R] (F : Field R (Lie N) → ℝ) (es : Fin 0 → Link R)
    (v : Fin 0 → Lie N) : dirDeriv F 0 es v = F 0 := by
  unfold dirDeriv
  rw [iteratedFDeriv_zero_apply]
  simp

omit [Nontrivial (CV N)] in
theorem expMul_zero_one : expMul (0 : Field ℤ (Lie N)) (1 : Field ℤ (SU N)) = 1 := by
  funext e
  show expSU 0 * 1 = 1
  rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]

/-- The decay of the inverse of the orthogonal gauge at the flat field. -/
theorem invO_decay : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ φ τ : GLab N,
    |(celZ hb).invO (1 : Field ℤ (SU N)) φ τ| ≤ C * Real.exp (-(c * (pdist φ.1 τ.1 : ℝ))) := by
  have hq := rateO_pos (4 * b)
  have hq1 := rateO_lt (4 * b)
  refine ⟨oM N (4 * b) 0 * absC (rateO (4 * b)) 0, ratC (rateO (4 * b)), mul_nonneg (oM_nonneg _ _ _) (absC_nonneg _ _),
    ratC_pos hq hq1, fun φ τ => ?_⟩
  have h := Loc.decay (F := fun A => (celZ hb).invO (expMul A 1) φ τ) hq hq1 (oM_nonneg N (4 * b))
    (loc_invO (celZ hb) cabs_one_int 1 φ τ) (Fin.elim0 : Fin 0 → Link ℤ) Fin.elim0
    (![(φ.1, 0), (τ.1, 0)] : Fin 2 → Link ℤ) fun s => by
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rw [dirDeriv_fin0] at h
  rw [expMul_zero_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_
    (ratC_pos hq hq1).le))) (mul_nonneg (oM_nonneg _ _ _) (absC_nonneg _ _)))
  have : pdist φ.1 τ.1 ≤ tupleDiam (![(φ.1, 0), (τ.1, 0)] : Fin 2 → Link ℤ) :=
    Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist ((![(φ.1, 0), (τ.1, 0)] : Fin 2 → Link ℤ) st.1)
      ((![(φ.1, 0), (τ.1, 0)] : Fin 2 → Link ℤ) st.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  exact_mod_cast this

/-- The decay of the inverse of the tree gauge at the flat field. -/
theorem invT_decay : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (φ : GLab N) (τ : FLab N),
    |(celZ hb).invT (1 : Field ℤ (SU N)) φ τ| ≤ C * Real.exp (-(c * (pdist φ.1 τ.1.1 : ℝ))) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨tM N (4 * b) 0 * absC (1 / 2) 0, ratC (1 / 2), mul_nonneg (tM_nonneg _ _ _) (absC_nonneg _ _),
    ratC_pos hq hq1, fun φ τ => ?_⟩
  have h := Loc.decay (F := fun A => (celZ hb).invT (expMul A 1) φ τ) hq hq1 (tM_nonneg N (4 * b))
    (loc_invT (celZ hb) cabs_one_int 1 φ τ) (Fin.elim0 : Fin 0 → Link ℤ) Fin.elim0
    (![(φ.1, 0), τ.1] : Fin 2 → Link ℤ) fun s => by
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rw [dirDeriv_fin0] at h
  rw [expMul_zero_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_
    (ratC_pos hq hq1).le))) (mul_nonneg (tM_nonneg _ _ _) (absC_nonneg _ _)))
  have : pdist φ.1 τ.1.1 ≤ tupleDiam (![(φ.1, 0), τ.1] : Fin 2 → Link ℤ) :=
    Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist ((![(φ.1, 0), τ.1] : Fin 2 → Link ℤ) st.1)
      ((![(φ.1, 0), τ.1] : Fin 2 → Link ℤ) st.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  exact_mod_cast this

/-- A number as an element of `T3` under a condition. -/
theorem n3_ite_le {p : Prop} {_ : Decidable p} {r B : ℝ} (hB : 0 ≤ B) (h : |r| ≤ B) :
    n3 (if p then 0 else r • (1 : T3)) ≤ 3 * B := by
  split_ifs
  · rw [n3_zero]; positivity
  · exact (n3_smul_one r).trans (by linarith)

/-- The inverse of `𝒟*𝒟` at `t = 0`. -/
def mS0 : Gw N ⟶ Gw N := ⟨fun φ τ => if InCoarseZ b φ.1 ∨ InCoarseZ b τ.1 then 0 else
    (celZ hb).invO (1 : Field ℤ (SU N)) φ τ • (1 : T3), by
  obtain ⟨C, c, hC, hc, h⟩ := invO_decay (N := N) hb
  exact ll_of_pd (dS := ptSites) (dS' := ptSites) (fun x => x) (fun x => x) pt_near pt_near (C := 3 * C) (by positivity) hc
    fun p q => (n3_ite_le (mul_nonneg hC (Real.exp_nonneg _)) (h p q)).trans (mul_assoc _ _ _).ge⟩

/-- The inverse of `𝒟` on the tree at `t = 0`. -/
def mL0 : Gw N ⟶ Fw N := ⟨fun φ τ => if InCoarseZ b φ.1 ∨ ¬ inTree b τ.1 then 0 else
    (celZ hb).invT (1 : Field ℤ (SU N)) φ τ • (1 : T3), by
  obtain ⟨C, c, hC, hc, h⟩ := invT_decay (N := N) hb
  exact ll_of_pd (dS := ptSites) (dS' := linkSites) (fun x => x) (fun e => e.1) pt_near link_near (C := 3 * C) (by positivity) hc
    fun p q => (n3_ite_le (mul_nonneg hC (Real.exp_nonneg _)) (h p q)).trans (mul_assoc _ _ _).ge⟩

theorem ite_smul_one_zero {p : Prop} {_ : Decidable p} (r : ℝ) : (if p then (0 : T3) else r • (1 : T3)) 0 = if p then 0 else r := by
  split_ifs
  · rfl
  · rw [T3.smul_apply, T3.one_apply0, mul_one]

theorem mS0_zero (φ τ : GLab N) : (mS0 hb).m φ τ 0 =
    if InCoarseZ b φ.1 ∨ InCoarseZ b τ.1 then 0 else (celZ hb).invO (1 : Field ℤ (SU N)) φ τ :=
  ite_smul_one_zero ((celZ hb).invO (1 : Field ℤ (SU N)) φ τ)

theorem mL0_zero (φ : GLab N) (τ : FLab N) : (mL0 hb).m φ τ 0 =
    if InCoarseZ b φ.1 ∨ ¬ inTree b τ.1 then 0 else (celZ hb).invT (1 : Field ℤ (SU N)) φ τ :=
  ite_smul_one_zero ((celZ hb).invT (1 : Field ℤ (SU N)) φ τ)

theorem mJ_S0 : mJ N b ≫ mS0 hb = mS0 hb := hom_ext (funext fun φ => funext fun τ => by
  rw [mJ, pr_comp]
  by_cases h : InCoarseZ b φ.1
  · rw [if_neg (not_not.2 h)]; exact (if_pos (Or.inl h)).symm
  · rw [if_pos h])

variable (b) in
theorem pr_m0 (A : WTy) (p : A.ι → Prop) (a c : A.ι) : (pr A p).m a c 0 = if a = c ∧ p a then 1 else 0 := by
  rw [pr_m]; split_ifs <;> rfl

theorem ord1_S (X : Lie N) : Ord1 (defE (tr' (mD b X) ≫ mD b X) (mS0 hb) (mJ N b)) := ord1_defE fun φ τ => by
  have hDD : ∀ ψ : GLab N, (tr' (mD b X) ≫ mD b X).m φ ψ 0 =
      if InCoarseZ b φ.1 ∨ InCoarseZ b ψ.1 then 0 else DDk (1 : Field ℤ (SU N)) φ ψ := fun ψ => by
    rw [comp_m0]
    have e : ∀ i : FLab N, (tr' (mD b X)).m φ i 0 * (mD b X).m i ψ 0 =
        if InCoarseZ b φ.1 ∨ InCoarseZ b ψ.1 then 0 else
          gaugeDKer (1 : Field ℤ (SU N)) 0 i φ * gaugeDKer (1 : Field ℤ (SU N)) 0 i ψ := fun i => by
      rw [show (tr' (mD b X)).m φ i 0 = (mD b X).m i φ 0 from rfl, mD_zero, mD_zero]
      by_cases h1 : InCoarseZ b φ.1 <;> by_cases h2 : InCoarseZ b ψ.1 <;> simp [h1, h2]
    refine (tsum_congr e).trans ?_
    split_ifs
    · exact tsum_zero
    · rfl
  rw [mJ, pr_m0]
  by_cases h1 : InCoarseZ b φ.1
  · rw [if_neg fun h => h.2 h1]
    exact (tsum_congr fun ψ => by rw [hDD, if_pos (Or.inl h1), zero_mul]).trans tsum_zero
  by_cases h2 : InCoarseZ b τ.1
  · rw [if_neg fun h => h1 (by rw [h.1]; exact h2)]
    exact (tsum_congr fun ψ => by rw [mS0_zero, if_pos (Or.inr h2), mul_zero]).trans tsum_zero
  refine ((tsum_congr fun ψ => ?_).trans ((celZ hb).invO_right 1 φ τ h1).tsum_eq).trans (ite_cg ⟨fun h => ⟨h, h1⟩, fun h => h.1⟩ rfl)
  rw [hDD, mS0_zero]
  by_cases h3 : InCoarseZ b ψ.1
  · rw [if_pos (Or.inr h3), if_pos h3, zero_mul]
  · rw [if_neg (by tauto), if_neg (by tauto), if_neg h3]

theorem ord1_L (X : Lie N) : Ord1 (defE (mq N b ≫ mD b X) (mL0 hb) (mq N b)) := ord1_defE fun τ τ' => by
  have hD : ∀ ψ : GLab N, (mq N b ≫ mD b X).m τ ψ 0 =
      if ¬ inTree b τ.1 ∨ InCoarseZ b ψ.1 then 0 else gaugeDKer (1 : Field ℤ (SU N)) 0 τ ψ := fun ψ => by
    rw [mq, pr_comp]
    by_cases h1 : inTree b τ.1
    · rw [if_pos h1, mD_zero]
      exact ite_cg (by tauto) rfl
    · rw [if_neg h1, if_pos (Or.inl h1)]; rfl
  rw [mq, pr_m0]
  by_cases h1 : inTree b τ.1
  swap
  · rw [if_neg fun h => h1 h.2]
    exact (tsum_congr fun ψ => by rw [← mq, hD, if_pos (Or.inl h1), zero_mul]).trans tsum_zero
  by_cases h2 : inTree b τ'.1
  swap
  · rw [if_neg fun h => h2 (by rw [← h.1]; exact h1)]
    exact (tsum_congr fun ψ => by rw [mL0_zero, if_pos (Or.inr h2), mul_zero]).trans tsum_zero
  refine ((tsum_congr fun ψ => ?_).trans ((celZ hb).invT_right 1 τ τ' h1 h2).tsum_eq).trans
    (ite_cg ⟨fun h => ⟨h, h1⟩, fun h => h.1⟩ rfl)
  rw [← mq, hD, mL0_zero]
  by_cases h3 : InCoarseZ b ψ.1
  · rw [if_pos (Or.inr h3), if_pos h3, zero_mul]
  · rw [if_neg (by tauto), if_neg (by tauto), if_neg h3]

/-- The inverse of `𝒟*𝒟` on the internal functions. -/
def mS (X : Lie N) : Gw N ⟶ Gw N := rinv (tr' (mD b X) ≫ mD b X) (mS0 hb) (mJ N b)

/-- The inverse of `𝒟` on the tree. -/
def mL (X : Lie N) : Gw N ⟶ Fw N := rinv (mq N b ≫ mD b X) (mL0 hb) (mq N b)

theorem lapInv_D (X : Lie N) : LapInv (mD b X) (mJ N b) (mS hb X) :=
  lapInv_of (mD_J b X) (pr_pr _ _) (tr'_pr _ _) (mJ_S0 hb) (ord1_S hb X)

theorem tree_D (X : Lie N) : (𝟙 (Fw N) - mf N b) ≫ mD b X ≫ mL hb X = 𝟙 (Fw N) - mf N b := by
  rw [one_sub_mf]
  exact tree_inv (pr_pr _ _) (ord1_L hb X)

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.PairK`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The joint label of a fine label. -/
def jl (i : FLab N) : JLab N := (.inl i.1, i.2)

/-- The joint action at a fixed coarse field. -/
theorem joint_fixed (U₀ U V : Field ℤ (SU N)) : jointPhiDiff K W0 U₀ V U V = PhiDiffZ K W0 V U₀ U := rfl

/-- **The vertices on the fine lattice at the fixed coarse field are those of the joint space at fine labels.** -/
theorem fine_joint {l : ℕ} (is : Fin l → FLab N) :
    finePhiVert K W0 X is = jointPhiVert K W0 X fun r => jl (is r) := by
  funext n
  unfold finePhiVert jointPhiVert
  refine congrArg _ (funext fun t => ?_)
  unfold dirDeriv labDeriv
  refine congrArg (fun F : (Fin l → ℝ) → ℝ => iteratedFDeriv ℝ l F 0 fun r => Pi.single r 1) (funext fun s => ?_)
  have h1 : jFine (∑ r, s r • Pi.single (jl (is r)).1 (lieBasis N (jl (is r)).2)) =
      0 + ∑ i, s i • atLink (is i).1 (lieBasis N (is i).2) := by
    funext e
    simp only [jFine, jl, zero_add, Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, Sum.inl.injEq]
  have h2 : jCoarse (∑ r, s r • Pi.single (jl (is r)).1 (lieBasis N (jl (is r)).2)) = 0 := by
    funext e
    simp only [jCoarse, jl, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq, if_false, smul_zero,
      Finset.sum_const_zero, Pi.zero_apply]
  have h3 : transField X t (jCoarse (∑ r, s r • Pi.single (jl (is r)).1 (lieBasis N (jl (is r)).2))) = magField X t := by
    rw [h2, transField_zero]
  exact (joint_fixed K W0 _ _ _).symm.trans (congrArg₂ (fun A V => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
    (transField (fineX K.b X) t A) V) h1 h3).symm

/-- The second derivatives are symmetric. -/
theorem fine_perm {l : ℕ} (is js : Fin (l + 1) → FLab N) (h : (List.ofFn is).Perm (List.ofFn js)) :
    T3.mk (finePhiVert K W0 X is) = T3.mk (finePhiVert K W0 X js) := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  have hF := frg_cp K X hτ hfl
  have hl : ∀ is : Fin (l + 1) → FLab N, List.ofFn (fun r => jl (is r)) = (List.ofFn is).map jl := fun is => by
    rw [List.map_ofFn]; rfl
  have hp : (List.ofFn fun r => jl (is r)).Perm (List.ofFn fun r => jl (js r)) := by rw [hl, hl]; exact h.map jl
  have hA : ∀ is : Fin (l + 1) → FLab N, AllL (List.ofFn fun r => jl (is r)) := fun is i hi => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hi
    rfl
  rw [fine_joint, fine_joint]
  refine tT_congr (hF.ev_lt.mono fun t ht => ?_)
  refine (phi_joint_fl K X W0 hτ hfl ht _).trans (Eq.trans ?_ (phi_joint_fl K X W0 hτ hfl ht _).symm)
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun p => ?_)
  · rw [emb, emb, if_pos (hA is), if_pos (hA js)]
    exact PhL_perm W0.toLocalTerms (fineX K.b X) (hp.map toF) t
  · exact YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (hF.smL_term p ht _ _)

/-- **The decay of the vertices on the fine lattice**, in fine units. -/
theorem fine_dec (l : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (is : Fin (l + 1) → FLab N) (r₀ r : Fin (l + 1)),
    n3 (T3.mk (finePhiVert K W0 X is)) ≤ C * wS linkSites (is r₀) ^ k *
      Real.exp (-(κ * enorm4 (midpt (is r).1 - midpt (is r₀).1))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hb0 : (0 : ℝ) < K.b := by exact_mod_cast hb
  have hb1 : (K.b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  obtain ⟨κ, hκ, C, hC, k, h⟩ := (vok_jointPhiVert K X W0 l).dec_unif (sok_jointLink hb) (finCell_jointLink hb)
  have hs : ∀ v : Dir → ℝ, enorm4 ((K.b : ℝ)⁻¹ • v) = (K.b : ℝ)⁻¹ * enorm4 v := fun v =>
    YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 hb0).le v
  refine ⟨κ * (K.b : ℝ)⁻¹, by positivity, C, hC, k, fun is r₀ r => ?_⟩
  have h1 := h () (fun r => (jl (is r)).1) (fun r => (is r).2) r₀ r
  have e1 : (T3.mk (finePhiVert K W0 X is)) = T3.mk (jointPhiVert K W0 X fun r => ((jl (is r)).1, (is r).2)) := by
    rw [fine_joint]; rfl
  have p0 : ∀ r, (jointLinkSites K.b).pos (jl (is r)).1 = (K.b : ℝ)⁻¹ • midpt (is r).1 := fun r => rfl
  rw [e1]
  refine h1.trans ?_
  rw [p0, p0, ← smul_sub, hs, hs, ← mul_assoc κ]
  have hn := YMFlow.Lib.Misc.enorm4_nonneg (midpt (is r₀).1)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC) (Real.exp_nonneg _)
  show 1 + (K.b : ℝ)⁻¹ * enorm4 (midpt (is r₀).1) ≤ 1 + enorm4 (midpt (is r₀).1)
  nlinarith

/-- The entries of `𝒦`. -/
def eK (i j : FLab N) : T3 := T3.mk (finePhiVert K W0 X ![i, j])

theorem ll_eK : LL (wS linkSites) (wS linkSites) (eK K W0 X) := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := fine_dec K W0 X 1
  refine ll_of_dist (m := k) fun k' => ?_
  obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hκ k'
  refine ⟨C * B, by positivity, fun p q => ?_⟩
  have h2 := h ![p, q] 0 1
  change n3 (eK K W0 X p q) ≤ C * wS linkSites p ^ k * Real.exp (-(κ * enorm4 (midpt q.1 - midpt p.1))) at h2
  have e1 : enorm4 (midpt q.1 - midpt p.1) = enorm4 (midpt p.1 - midpt q.1) := by
    rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
  rw [e1] at h2
  set r := enorm4 (midpt p.1 - midpt q.1) with hr
  have hr0 : 0 ≤ r := YMFlow.Lib.Misc.enorm4_nonneg _
  have hp := wS_one_le linkSites p
  have hq := wS_one_le linkSites q
  have hd : dd (linkSites.pos p.1) (linkSites.pos q.1) = 1 + r := rfl
  rw [hd]
  calc n3 (eK K W0 X p q) * (1 + r) ^ k' ≤ (C * wS linkSites p ^ k * Real.exp (-(κ * r))) * (B * Real.exp (κ * r)) :=
        mul_le_mul h2 (h1 r hr0) (by positivity) (by positivity)
    _ = C * B * wS linkSites p ^ k * (Real.exp (-(κ * r)) * Real.exp (κ * r)) := by ring
    _ = C * B * wS linkSites p ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ C * B * (wS linkSites p * wS linkSites q) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ k) (by positivity)
        exact le_mul_of_one_le_right (by linarith) hq

/-- The matrix of `𝒦`. -/
def mK : Fw N ⟶ Fw N := ⟨eK K W0 X, ll_eK K W0 X⟩

theorem mK_sym : tr' (mK K W0 X) = mK K W0 X := hom_ext (funext fun i => funext fun j => by
  show T3.mk (finePhiVert K W0 X ![j, i]) = T3.mk (finePhiVert K W0 X ![i, j])
  refine fine_perm K W0 X _ _ ?_
  simp only [List.ofFn_succ, List.ofFn_zero]
  exact List.Perm.swap _ _ _)

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.PairG`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The second derivatives at `t = 0`. -/
theorem hess_zero (p p' : FreeLinkZ K.b N) : eK K W0 X p.1 p'.1 0 = hessCoefT K W0 X 0 p p' := by
  show taylorCoeff 0 _ = taylorCoeff 0 _
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  unfold critHessZ
  rw [YMFlow.Lib.Taylor.magTilde_zero]
  refine (congrArg₂ (fun es Ys => dirDeriv (fun A => PhiDiffZ K W0 (magField X 0) (magField (fineX K.b X) 0)
    (transField (fineX K.b X) 0 A)) 0 es Ys) ?_ ?_).trans
      (congrArg (fun F : Field ℤ (Lie N) → ℝ => dirDeriv F 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2])
        (funext fun A => ?_))
  · funext r; fin_cases r <;> rfl
  · funext r; fin_cases r <;> rfl
  · have h : transField (fineX K.b X) 0 A = expMul A 1 := (transField_at_zero _ A).trans (funext fun e => (mul_one (expSU (A e))).symm)
    rw [h, YMFlow.Lib.Laplace.magField_zero (fineX K.b X)]

variable {K W0 X} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- The inverse at `t = 0` extended by zero. -/
def eG0 (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (i j : FLab N) : ℝ :=
  if h : ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then G0 ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem eG0_decay (h : IsTreeInv0 K W0 X G0) : ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ i j : FLab N,
    |eG0 G0 i j| ≤ C * Real.exp (-(κ * (pdist i.1.1 j.1.1 : ℝ))) := by
  obtain ⟨⟨κ, C, hκ, hd⟩, -⟩ := h
  refine ⟨max C 0, κ, le_max_right _ _, hκ, fun i j => ?_⟩
  unfold eG0
  split_ifs with q
  · have := hd ⟨i, q.1⟩ ⟨j, q.2⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · rw [abs_zero]; positivity

/-- The matrix of the inverse at `t = 0`. -/
def mG0 (h : IsTreeInv0 K W0 X G0) : Fw N ⟶ Fw N := ⟨fun i j => eG0 G0 i j • (1 : T3), by
  obtain ⟨C, κ, hC, hκ, hd⟩ := eG0_decay h
  exact ll_of_pd (dS := linkSites) (dS' := linkSites) (fun e => e.1) (fun e => e.1) link_near link_near (C := 3 * C)
    (by positivity) hκ fun p q => (n3_smul_one _).trans (by have := hd p q; linarith)⟩

theorem mG0_zero (h : IsTreeInv0 K W0 X G0) (i j : FLab N) : (mG0 h).m i j 0 = eG0 G0 i j := by
  show (eG0 G0 i j • (1 : T3)) 0 = _
  rw [T3.smul_apply, T3.one_apply0, mul_one]

theorem mf_G0 (h : IsTreeInv0 K W0 X G0) : mf N K.b ≫ mG0 h = mG0 h := hom_ext (funext fun i => funext fun j => by
  rw [mf, pr_comp]
  by_cases q : inTree K.b i.1
  · rw [if_neg (not_not.2 q)]
    show (0 : T3) = eG0 G0 i j • (1 : T3)
    rw [eG0, dif_neg fun q' => q'.1 q, zero_smul]
  · rw [if_pos q])

variable (K W0 X) in
/-- The second derivative on the free links. -/
def mKf : Fw N ⟶ Fw N := mf N K.b ≫ mK K W0 X ≫ mf N K.b

theorem mKf_m (i j : FLab N) : (mKf K W0 X).m i j = if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then eK K W0 X i j else 0 := by
  unfold mKf mf
  rw [pr_comp, comp_pr]
  by_cases h1 : inTree K.b i.1
  · rw [if_neg (not_not.2 h1), if_neg fun q => q.1 h1]
  · by_cases h2 : inTree K.b j.1
    · rw [if_pos h1, if_neg (not_not.2 h2), if_neg fun q => q.2 h2]
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; rfl

/-- The inverse at `t = 0` on all field labels. -/
theorem hess_inv (h : IsTreeInv0 K W0 X G0) (i l : FLab N) :
    ∑' j : FLab N, (if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then eK K W0 X i j 0 else 0) * eG0 G0 j l =
      if i = l ∧ ¬ inTree K.b i.1 then 1 else 0 := by
  by_cases h1 : inTree K.b i.1
  · rw [if_neg fun q => q.2 h1]
    exact (tsum_congr fun j => by rw [if_neg fun q => q.1 h1, zero_mul]).trans tsum_zero
  by_cases h3 : inTree K.b l.1
  · rw [if_neg fun q => q.2 (by rw [q.1]; exact h3)]
    exact (tsum_congr fun j => by rw [eG0, dif_neg fun q => q.2 h3, mul_zero]).trans tsum_zero
  have e1 := h.2.2.2.1 ⟨i, h1⟩ ⟨l, h3⟩
  have e2 : ∑' p' : FreeLinkZ K.b N, hessCoefT K W0 X 0 ⟨i, h1⟩ p' * G0 p' ⟨l, h3⟩ =
      if (⟨i, h1⟩ : FreeLinkZ K.b N) = ⟨l, h3⟩ then 1 else 0 := by
    have : ((∑' p' : FreeLinkZ K.b N, hessCoefT K W0 X 0 ⟨i, h1⟩ p' * G0 p' ⟨l, h3⟩ : ℝ) : ℂ) =
        ((if (⟨i, h1⟩ : FreeLinkZ K.b N) = ⟨l, h3⟩ then 1 else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      simp only [Complex.ofReal_mul]
      refine e1.trans ?_
      split_ifs <;> simp
    exact_mod_cast this
  have e3 : ∀ j : FLab N, (if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then eK K W0 X i j 0 else 0) * eG0 G0 j l =
      Function.extend Subtype.val (fun p' : FreeLinkZ K.b N => hessCoefT K W0 X 0 ⟨i, h1⟩ p' * G0 p' ⟨l, h3⟩) 0 j := fun j => by
    by_cases h2 : inTree K.b j.1
    · rw [if_neg fun q => q.2 h2, zero_mul, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => p.2 (by rw [hp]; exact h2)]
      rfl
    · have e4 := Subtype.val_injective.extend_apply
        (fun p' : FreeLinkZ K.b N => hessCoefT K W0 X 0 ⟨i, h1⟩ p' * G0 p' ⟨l, h3⟩) 0 (⟨j, h2⟩ : FreeLinkZ K.b N)
      rw [if_pos ⟨h1, h2⟩, eG0, dif_pos ⟨h2, h3⟩]
      refine Eq.trans ?_ e4.symm
      rw [← hess_zero]
  rw [tsum_congr e3, tsum_extend_zero Subtype.val_injective, e2]
  exact ite_cg ⟨fun q => ⟨congrArg Subtype.val q, h1⟩, fun q => Subtype.ext q.1⟩ rfl

theorem ord1_G (h : IsTreeInv0 K W0 X G0) : Ord1 (defE (mKf K W0 X) (mG0 h) (mf N K.b)) := ord1_defE fun i l => by
  rw [mf, pr_m0]
  refine ((tsum_congr fun j => ?_).trans (hess_inv h i l)).trans (ite_cg Iff.rfl rfl)
  refine congrArg₂ (· * ·) ?_ (mG0_zero h j l)
  rw [mKf_m]
  split_ifs <;> rfl

/-- **The inverse of `𝒦` on the free links** at all orders. -/
def mGT (h : IsTreeInv0 K W0 X G0) : Fw N ⟶ Fw N := rinv (mKf K W0 X) (mG0 h) (mf N K.b)

theorem gT_both (h : IsTreeInv0 K W0 X G0) : tr' (mGT h) = mGT h ∧ mGT h ≫ mK K W0 X ≫ mf N K.b = mf N K.b :=
  free_inv (mK_sym K W0 X) (tr'_pr _ _) (pr_pr _ _) (mf_G0 h) (ord1_G h)

end YMFlow.Lib.Graphs

end
