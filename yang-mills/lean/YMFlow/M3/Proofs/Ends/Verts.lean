module

public import YMFlow.M3.Proofs.Ends.CoupT

/-!
# l.ends, helper: the vertices of the joint space against the columns of `Ξ_f` (B:586-605, `ϑ = 0`)

The vertices of `Φ` and of `𝒲` on the joint space are those of the fine lattice plus the sum over the coarse links of the derivatives of the
coupling and of the Haar density of the coarse field (`phV_split`, `wV_split`). Summed against the columns of `Ξ_f` in every slot, they give
the vertices of the fine lattice: the cubic one exactly (`ret_three`), the quartic one up to the pairings of the cubic ones over the coarse labels
(`ret_four`), and `𝒲''` together with half the quartic one over the coarse labels (`ret_two`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD atI extK)

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- The vertices of `Φ` on the joint space. -/
@[expose] def phV {m : ℕ} [NeZero m] (cfg : Fin m → JLab N) : T3 := T3.mk (jointPhiVert K W0 X cfg)

/-- The vertices of `𝒲` on the joint space. -/
@[expose] def wV {m : ℕ} [NeZero m] (cfg : Fin m → JLab N) : T3 := T3.mk (jointWVert K W1 H X cfg)

/-- The vertices of `Φ` on the fine lattice. -/
@[expose] def phF {m : ℕ} [NeZero m] (cfg : Fin m → FLab N) : T3 := T3.mk (phiVert W0.toLocalTerms (fineX K.b X) cfg)

/-- The vertices of `𝒲` on the fine lattice. -/
@[expose] def wF {m : ℕ} [NeZero m] (cfg : Fin m → FLab N) : T3 := T3.mk (calWVert W1.toLocalTerms H (fineX K.b X) cfg)

variable {K X}

theorem extS_fl {m : ℕ} (V : (Fin m → FLab N) → T3) (a : Fin m → FLab N) : extS (T := JLink) Sum.inl V (fun r => Lib.Graphs.jl (a r)) = V a :=
  extS_apply Sum.inl_injective V (fun r => (a r).1) fun r => (a r).2

theorem extS_cl {m : ℕ} (V : (Fin m → FLab N) → T3) {a : Fin m → JLab N} {r : Fin m} {p : FLab N} (h : a r = cl p) :
    extS (T := JLink) Sum.inl V a = 0 :=
  extS_off _ fun ⟨s, hs⟩ => by
    have := hs r
    rw [h] at this
    simp [cl] at this

/-- The sum over the coarse links of the derivatives of terms, modulo `t³`. -/
theorem tT_PhG {τ : ℝ} {T : Link ℤ → ℝ → (JLink → Lie N) → ℝ} (hT : ∀ f, Trm (K := K) f τ (T f)) (m : ℕ) (cfg : Fin (m + 1) → JLab N) :
    tT (PhG T (List.ofFn cfg)) = ∑' f, jT (T f) cfg := by
  classical
  set Fs := (cpK_fin K (cfg 0).1).toFinset with hFs
  have hoff : ∀ f ∉ Fs, (cfg 0).1 ∉ cpK K f := fun f hf q => hf ((cpK_fin K (cfg 0).1).mem_toFinset.2 q)
  have hs : ∀ f, ContDiffAt ℝ 2 (fun t => dD (T f t) 0 ((List.ofFn cfg).map dL)) 0 := fun f => by
    refine ((hT f).iter_smooth fun r => rsK (cpK K f) (atI (cfg r).1 (lieBasis N (cfg r).2))).congr_of_eventuallyEq
      ((hT f).ev.mono fun t ht => ?_)
    have e := map_dL_ofFn (N := N) (fun r => (cfg r).1) fun r => (cfg r).2
    exact (congrArg (dD (T f t) 0) e).trans (loc_dD ((hT f).dep t) ((hT f).loc ht) _ _)
  rw [tsum_eq_sum fun f hf => jT_off (hT f) cfg (hoff f hf)]
  unfold jT
  rw [← tT_sum _ _ hs]
  refine tT_congr ?_
  filter_upwards [(hT ((0 : Pt ℤ), (0 : Dir))).ev] with t ht
  unfold PhG
  refine tsum_eq_sum fun f hf => ?_
  have e := map_dL_ofFn (N := N) (fun r => (cfg r).1) fun r => (cfg r).2
  exact (congrArg (dD (T f t) 0) e).trans (loc_off ((hT f).dep t) ((hT f).loc ht) _ _ (hoff f hf))

variable {τ : ℝ} (hτ : CpTau K X τ)
include hτ

/-- **The vertices of `Φ` on the joint space**: the fine lattice and the coupling. -/
theorem phV_split {m : ℕ} (cfg : Fin (m + 1) → JLab N) :
    phV K X W0 cfg = extS Sum.inl (phF K X W0) cfg + ∑' f, jT (cpT0 K X f) cfg := by
  have hF := frg_cp K X hτ.pos hτ.fl
  have c2 : ContDiffAt ℝ 2 (PhG (cpT0 K X) (List.ofFn cfg)) 0 := by rw [List.ofFn_succ]; exact hF.cd _ _
  rw [← tT_PhG (trm_cp hτ) m cfg]
  have e : extS (T := JLink) Sum.inl (phF K X W0) cfg = tT (emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn cfg)) := by
    rw [tT_emb]
    refine congrArg (fun V => extS (T := JLink) Sum.inl V cfg) (funext fun c => ?_)
    exact congrArg tT (funext fun t => (PhL_ofFn W0.toLocalTerms (fineX K.b X) c t).symm)
  rw [e, ← tT_add (emb_cd _ _ cfg) c2]
  exact tT_congr (hF.ev_lt.mono fun t ht => phi_joint_fl K X W0 hτ.pos hτ.fl ht cfg)

omit hτ in
/-- **The vertices of `𝒲` on the joint space**: the fine lattice and the Haar density of the coarse field. -/
theorem wV_split {m : ℕ} (cfg : Fin (m + 1) → JLab N) :
    wV K X W1 H cfg = extS Sum.inl (wF K X W1 H) cfg + ∑' f, jT (hC X H f) cfg := by
  classical
  rw [← tT_PhG (K := K) (fun f => trm_haar f H) m cfg]
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hF := frg_haar_fine H X hb
  have hC' := frg_haar_coarse H X hb
  have hs := jointWVert_split (H := H) (X := X) K W1 cfg
  refine hs.trans (congrArg₂ (· + ·) ?_ rfl)
  by_cases q : ∃ s : Fin (m + 1) → Link ℤ, ∀ r, Sum.inl (s r) = (cfg r).1
  · obtain ⟨a, rfl⟩ : ∃ a : Fin (m + 1) → FLab N, cfg = fun r => Lib.Graphs.jl (a r) := by
      obtain ⟨s, hs'⟩ := q
      exact ⟨fun r => (s r, (cfg r).2), funext fun r => Prod.ext (hs' r).symm rfl⟩
    show tT _ + tT _ = extS Sum.inl (wF K X W1 H) fun r => Lib.Graphs.jl (a r)
    rw [extS_fl]
    have h2 := jointWVert_split (H := H) (X := X) K W1 fun r => Lib.Graphs.jl (a r)
    rw [jointWVert_inl K X W1 H a] at h2
    have h3 : tT (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn fun r => Lib.Graphs.jl (a r))) = 0 := by
      refine (tT_congr (hC'.ev_lt.mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _))
      unfold PhG
      refine (tsum_congr fun p => hC'.dD_off_term p ht _ (List.mem_ofFn.2 ⟨0, rfl⟩) ?_).trans tsum_zero
      simp [Lib.Graphs.jl]
    rw [h3, add_zero] at h2
    exact h2.symm
  · rw [extS_off _ q, tT_emb, extS_off _ q, zero_add]
    refine (tT_congr (hF.ev_lt.mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _))
    push Not at q
    have hr : ∃ r, ∀ e : Link ℤ, (Sum.inl e : JLink) ≠ (cfg r).1 := by
      by_contra q'
      push Not at q'
      choose s hs using q'
      obtain ⟨r, hr⟩ := q s
      exact hr (hs r)
    obtain ⟨r, hr⟩ := hr
    unfold PhG
    exact (tsum_congr fun p => hF.dD_off_term p ht _ (List.mem_ofFn.2 ⟨r, rfl⟩) fun h =>
      hr p (Finset.mem_singleton.1 h).symm).trans tsum_zero

/-! ## The sums against the columns -/

omit hτ in
/-- The entries of `Ξ_f` between fine labels. -/
theorem XF_fine (p q : FLab N) : XF K X ![Lib.Graphs.jl p, Lib.Graphs.jl q] = if p = q then 1 else 0 := by
  unfold XF
  rw [kSlots_mk Function.injective_id Sum.inl_injective (tl (XiF K X).lab) (s := (.inl p.1 : JLink)) (s' := q.1) rfl rfl]
  refine T3.ext fun n => ?_
  show (TKer.one n p.1 q.1) p.2 q.2 = _
  unfold TKer.one
  by_cases h : p = q
  · subst h
    rw [if_pos rfl]
    by_cases hn : n = 0
    · subst hn; rw [if_pos ⟨rfl, rfl⟩]; exact Matrix.one_apply_eq _
    · rw [if_neg fun q => hn q.1]
      fin_cases n
      · exact absurd rfl hn
      · rfl
      · rfl
  · rw [if_neg h]
    show _ = (0 : ℝ)
    by_cases hn : n = 0 ∧ p.1 = q.1
    · rw [if_pos hn]; exact Matrix.one_apply_ne fun q' => h (Prod.ext hn.2 q')
    · rw [if_neg hn]; rfl

omit hτ in
/-- A nonzero entry of `Ξ_f`. -/
theorem XF_ne {i : JLab N} {a : FLab N} (h : XF K X ![i, Lib.Graphs.jl a] ≠ 0) : i = Lib.Graphs.jl a ∨ ∃ f : Link ℤ, i.1 = .inr f ∧ a.1 ∈ ballF K f := by
  obtain ⟨i, α⟩ := i
  cases i with
  | inl e =>
    have := XF_fine (K := K) (X := X) (e, α) a
    by_cases q : (e, α) = a
    · left; rw [← q]; rfl
    · rw [if_neg q] at this; exact absurd this h
  | inr f =>
    refine .inr ⟨f, rfl, ?_⟩
    by_contra q
    refine h ?_
    unfold XF
    rw [kSlots_mk Function.injective_id Sum.inl_injective (tl (XiF K X).lab) (s := (.inr f : JLink)) (s' := a.1) rfl rfl]
    refine T3.ext fun n => ?_
    show QprimeKer K X n f a.1 α a.2 = 0
    rw [Qprime_off f q]; rfl

omit hτ in
/-- The sum of the fine part. -/
theorem sum_ext {m : ℕ} (V : (Fin m → FLab N) → T3) (a : Fin m → FLab N) :
    (Sm fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * extS Sum.inl V i) ∧
      ∑' i : Fin m → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * extS Sum.inl V i = V a := by
  classical
  have h0 : ∀ i : Fin m → JLab N, i ≠ (fun r => Lib.Graphs.jl (a r)) → (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * extS Sum.inl V i = 0 := fun i hi => by
    by_cases q : ∃ s : Fin m → Link ℤ, ∀ r, Sum.inl (s r) = (i r).1
    · obtain ⟨s, hs⟩ := q
      obtain ⟨r, hr⟩ := Function.ne_iff.1 hi
      have e : i r = Lib.Graphs.jl (s r, (i r).2) := Prod.ext (hs r).symm rfl
      rw [Finset.prod_eq_zero (Finset.mem_univ r), zero_mul]
      rw [e, XF_fine, if_neg fun q => hr (by rw [e, q])]
    · rw [extS_off _ q, mul_zero]
  refine ⟨summable_of_hasFiniteSupport ((Set.finite_singleton fun r => Lib.Graphs.jl (a r)).subset fun i hi => ?_), ?_⟩
  · by_contra q
    exact hi ((congrArg n3 (h0 i q)).trans n3_zero)
  · rw [tsum_eq_single _ h0, extS_fl, Finset.prod_eq_one fun r _ => by rw [XF_fine, if_pos rfl], one_mul]

omit hτ in
/-- **The sum over the coarse links may be taken outside.** -/
theorem sum_links {m : ℕ} {D : Link ℤ → (Fin (m + 1) → JLab N) → T3} (hoff : ∀ f i r, (i r).1 ∉ cpK K f → D f i = 0)
    (a : Fin (m + 1) → FLab N) (hs : ∀ f, Sm fun i : Fin (m + 1) → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i) :
    (Sm fun i : Fin (m + 1) → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑' f, D f i) ∧
      (Set.Finite {f | ∑' i : Fin (m + 1) → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i ≠ 0}) ∧
      ∑' i : Fin (m + 1) → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑' f, D f i =
        ∑' f, ∑' i : Fin (m + 1) → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i := by
  classical
  set Fs := (cpK_fin K (.inl (a 0).1 : JLink)).toFinset with hFs
  have h0 : ∀ i, ∀ f ∉ Fs, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i = 0 := fun i f hf => by
    by_contra q
    have h1 : XF K X ![i 0, Lib.Graphs.jl (a 0)] ≠ 0 := fun h => q (by rw [Finset.prod_eq_zero (Finset.mem_univ 0) h, zero_mul])
    have h2 : (i 0).1 ∈ cpK K f := by by_contra h; exact q (by rw [hoff f i 0 h, mul_zero])
    refine hf ((cpK_fin K _).mem_toFinset.2 ?_)
    rcases XF_ne h1 with h | ⟨g, h, hg⟩
    · rw [h] at h2; exact h2
    · rw [h] at h2
      obtain rfl := Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 h2)
      exact Finset.inl_mem_disjSum.2 hg
  have e1 : ∀ i : Fin (m + 1) → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑' f, D f i =
      ∑ f ∈ Fs, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i := fun i => by
    have hfin : Summable fun f => D f i := summable_of_hasFiniteSupport ((cpK_fin K (i 0).1).subset fun f hf => by
      by_contra q; exact hf (hoff f i 0 q))
    rw [← hfin.tsum_mul_left]
    exact tsum_eq_sum fun f hf => h0 i f hf
  have e2 : ∀ f ∉ Fs, ∑' i : Fin (m + 1) → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D f i = 0 := fun f hf =>
    (tsum_congr fun i => h0 i f hf).trans tsum_zero
  simp only [e1]
  refine ⟨Sm.finset_sum _ fun f _ => hs f, Fs.finite_toSet.subset fun f hf => ?_, ?_⟩
  · by_contra q; exact hf (e2 f q)
  · rw [Summable.tsum_finsetSum fun f _ => (hs f).summable]
    exact (tsum_eq_sum e2).symm

/-- **The cubic vertex against three columns of `Ξ_f`.** -/
theorem ret_three (a : Fin 3 → FLab N) : (Sm fun i : Fin 3 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 i) ∧
    ∑' i : Fin 3 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 i = phF K X W0 a := by
  have h1 := sum_ext (K := K) (X := X) (phF K X W0) a
  have h2 := sum_links (K := K) (X := X) (m := 2) (D := fun f => jT (cpT0 K X f)) (fun f i r hr => jT_off (trm_cp hτ f) i hr) a
    fun f => (cp_three hτ f a).1
  simp only [phV_split W0 hτ, mul_add]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.1.summable.tsum_add h2.1.summable, h1.2, h2.2.2, tsum_congr fun f => (cp_three hτ f a).2, tsum_zero, add_zero]

/-- **The quartic vertex against four columns of `Ξ_f`.** -/
theorem ret_four (a : Fin 4 → FLab N) : (Sm fun i : Fin 4 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 i) ∧
    (Set.Finite {f | ∑ γ, (BT K X f γ (a 1) (a 2) * BT K X f γ (a 0) (a 3) + BT K X f γ (a 0) (a 2) * BT K X f γ (a 1) (a 3) +
        BT K X f γ (a 0) (a 1) * BT K X f γ (a 2) (a 3)) ≠ 0}) ∧
    ∑' i : Fin 4 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 i = phF K X W0 a +
      ∑' f, ∑ γ, (BT K X f γ (a 1) (a 2) * BT K X f γ (a 0) (a 3) + BT K X f γ (a 0) (a 2) * BT K X f γ (a 1) (a 3) +
        BT K X f γ (a 0) (a 1) * BT K X f γ (a 2) (a 3)) := by
  have h1 := sum_ext (K := K) (X := X) (phF K X W0) a
  have h2 := sum_links (K := K) (X := X) (m := 3) (D := fun f => jT (cpT0 K X f)) (fun f i r hr => jT_off (trm_cp hτ f) i hr) a
    fun f => (cp_four hτ f a).1
  simp only [phV_split W0 hτ, mul_add]
  refine ⟨h1.1.add h2.1, ?_, ?_⟩
  · refine h2.2.1.subset fun f hf => ?_
    show ∑' i, _ ≠ 0
    rw [(cp_four hτ f a).2]; exact hf
  · rw [h1.1.summable.tsum_add h2.1.summable, h1.2, h2.2.2, tsum_congr fun f => (cp_four hτ f a).2]

/-- The cubic vertex at a coarse label and two columns of `Ξ_f`. -/
theorem ret_BT (f : Link ℤ) (γ : LieIdx N) (a : Fin 2 → FLab N) :
    (Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N)) ∧
    ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * phV K X W0 (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) =
      BT K X f γ (a 0) (a 1) := by
  have e (i : Fin 2 → JLab N) : phV K X W0 (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) =
      jT (cpT0 K X f) (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) := by
    have l : (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (Fin.last 2) = cl (f, γ) := Fin.snoc_last _ _
    rw [phV_split W0 hτ, extS_cl _ l, zero_add, tsum_eq_single f fun g hg => ?_]
    refine jT_off (trm_cp hτ g) _ (r := Fin.last 2) ?_
    rw [l]
    exact fun q => hg (Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 q)).symm
  simp only [e]
  exact cp_BT hτ f γ a

/-- **`𝒲''` against two columns of `Ξ_f`, with half the quartic vertex over the coarse labels.** -/
theorem ret_two (a : Fin 2 → FLab N) :
    (Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * wV K X W1 H i) ∧
    (Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑' f, ∑ γ,
      phV K X W0 (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N)) ∧
    (2 : ℝ) • ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * wV K X W1 H i +
      ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑' f, ∑ γ,
        phV K X W0 (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) = (2 : ℝ) • wF K X W1 H a := by
  classical
  have e (f : Link ℤ) (γ : LieIdx N) (i : Fin 2 → JLab N) : phV K X W0 (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) :
      Fin 4 → JLab N) = jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) := by
    have l : (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) (Fin.last 3) = cl (f, γ) := Fin.snoc_last _ _
    rw [phV_split W0 hτ, extS_cl _ l, zero_add, tsum_eq_single f fun g hg => ?_]
    refine jT_off (trm_cp hτ g) _ (r := Fin.last 3) ?_
    rw [l]
    exact fun q => hg (Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 q)).symm
  simp only [e]
  have h1 := sum_ext (K := K) (X := X) (wF K X W1 H) a
  have h2 := sum_links (K := K) (X := X) (m := 1) (D := fun f => jT (hC X H f)) (fun f i r hr => jT_off (trm_haar f H) i hr) a
    fun f => (cp_two hτ f H a).2.1
  have s3 (f : Link ℤ) : Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑ γ,
      jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) := by
    simp only [Finset.mul_sum]
    exact Sm.finset_sum _ fun γ _ => (cp_two hτ f H a).1 γ
  have h3 := sum_links (K := K) (X := X) (m := 1) (D := fun f i => ∑ γ, jT (cpT0 K X f)
    (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N)) (fun f i r hr => Finset.sum_eq_zero fun γ _ =>
      jT_off (trm_cp hτ f) _ (r := r.castSucc.castSucc) (by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hr)) a s3
  have s1 : Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * wV K X W1 H i := by
    simp only [wV_split W1 H, mul_add]; exact h1.1.add h2.1
  refine ⟨s1, h3.1, ?_⟩
  simp only [wV_split W1 H, mul_add]
  rw [h1.1.summable.tsum_add h2.1.summable, h1.2, h2.2.2, h3.2.2, smul_add, add_assoc,
    ← (summable_of_hasFiniteSupport h2.2.1).tsum_const_smul (2 : ℝ),
    ← ((summable_of_hasFiniteSupport h2.2.1).const_smul (2 : ℝ)).tsum_add (summable_of_hasFiniteSupport h3.2.1)]
  refine (congrArg _ ((tsum_congr fun f => ?_).trans tsum_zero)).trans (add_zero _)
  have e4 : ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * ∑ γ,
      jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) = ∑ γ, ∑' i : Fin 2 → JLab N,
        (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
          jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) := by
    simp only [Finset.mul_sum]
    exact Summable.tsum_finsetSum fun γ _ => ((cp_two hτ f H a).1 γ).summable
  rw [e4, add_comm]
  exact (cp_two hτ f H a).2.2

end YMFlow.M3.Proofs.Ends
