module

public import YMFlow.M3.Proofs.Ends.Contr
public import YMFlow.M3.Proofs.Ends.FineVert

/-!
# l.ends, helper: a term of the action of the joint space against the columns of `Ξ_f`, modulo `t³` (B:576-600)

`jT T cfg` are the derivatives at the joint labels `cfg` of a term `T_t` which depends on the fields near the coarse link `f`, as elements of `T3`.
The sum over some of the labels against the kernel `Ξ_f` (`XF`) is the derivative in the directions of the columns of `Ξ_f` (`jT_contr`),
which are retained directions (`ret_colV`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD atI extK)

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The kernel `Ξ_f` as a function of two joint labels, the second one fine. -/
@[expose] def XF : (Fin 2 → JLab N) → T3 := kSlots id Sum.inl (tl (XiF K X).lab)

/-- The column of `Ξ_f` at a fine label, near the coarse link `f`. -/
@[expose] def colV (f : Link ℤ) (a : FLab N) (t : ℝ) : cpK K f → Lie N :=
  open scoped Classical in if h : a.1 ∈ ballF K f then colF K X f t (Pi.single (fLab h) (lieBasis N a.2)) else 0

/-- The derivatives of the term `T_t` at joint labels. -/
@[expose] def jT (T : ℝ → (JLink → Lie N) → ℝ) {m : ℕ} (cfg : Fin m → JLab N) : T3 :=
  tT fun t => dD (T t) 0 ((List.ofFn cfg).map dL)

/-- The joint label of a label near `f`. -/
@[expose] def inK {f : Link ℤ} (k : cpK K f × LieIdx N) : JLab N := (k.1.1, k.2)

/-- A term which depends on the fields near `f`, smooth near `0`. -/
structure Trm (f : Link ℤ) (τ : ℝ) (T : ℝ → (JLink → Lie N) → ℝ) : Prop where
  pos : 0 < τ
  dep : ∀ t A A', (∀ i ∈ cpK K f, A i = A' i) → T t A = T t A'
  sm : ∀ t, |t| < τ → ∀ n : ℕ, ContDiffAt ℝ n (fun q : ℝ × (cpK K f → Lie N) => T q.1 (extK (cpK K f) q.2)) (t, 0)

variable {K X} {f : Link ℤ} {τ : ℝ} {T : ℝ → (JLink → Lie N) → ℝ}

theorem inK_inj : Function.Injective (inK K (N := N) (f := f)) := fun a b h => by
  have := Prod.mk.inj h
  exact Prod.ext (Subtype.ext this.1) this.2

/-! ## The columns -/

theorem ret_colV (a : FLab N) (t : ℝ) : Ret (cL K f) (cB K X f t) (colV K X f a t) := by
  classical
  unfold colV
  split_ifs with h
  · refine ret_col f t (Pi.single_eq_of_ne (M := fun _ => Lie N) ?_ _)
    intro q
    have := congrArg Subtype.val q
    simp [cLab, fLab] at this
  · unfold Ret dd; simp

/-- **The entries of `Ξ_f` are the coordinates of its columns.** -/
theorem XF_eq (hτ : CpTau K X τ) (k : cpK K f × LieIdx N) (a : FLab N) :
    XF K X ![inK K k, Lib.Graphs.jl a] = tT fun t => inner ℝ (lieBasis N k.2) (colV K X f a t k.1) := by
  classical
  have e0 : XF K X ![inK K k, Lib.Graphs.jl a] = tl (XiF K X).lab (inK K k) a := by
    unfold XF
    rw [kSlots_mk Function.injective_id Sum.inl_injective (tl (XiF K X).lab) (s := k.1.1) (s' := a.1) rfl rfl]
    rfl
  rw [e0]
  obtain ⟨⟨k, hk⟩, α⟩ := k
  cases k with
  | inl e =>
    have e1 : ∀ t, inner ℝ (lieBasis N α) (colV K X f a t ⟨.inl e, hk⟩) = if e = a.1 ∧ α = a.2 then 1 else 0 := fun t => by
      unfold colV
      have hc : (⟨.inl e, hk⟩ : cpK K f) ≠ cLab K f := fun q => by simpa [cLab] using congrArg Subtype.val q
      split_ifs with h h' h'
      · obtain ⟨rfl, rfl⟩ := h'
        unfold colF
        rw [Pi.add_apply, Pi.single_eq_of_ne (M := fun _ => Lie N) hc, add_zero]
        show inner ℝ _ ((Pi.single (fLab h) _ : cpK K f → Lie N) (fLab h)) = 1
        rw [Pi.single_eq_same]; simp
      · unfold colF
        rw [Pi.add_apply, Pi.single_eq_of_ne (M := fun _ => Lie N) hc, add_zero]
        by_cases q : e = a.1
        · subst q
          show inner ℝ _ ((Pi.single (fLab h) _ : cpK K f → Lie N) (fLab h)) = 0
          rw [Pi.single_eq_same, (lieBasis N).inner_eq_zero fun q => h' ⟨rfl, q⟩]
        · rw [Pi.single_eq_of_ne (M := fun _ => Lie N) fun q' => q (by simpa [fLab] using congrArg Subtype.val q')]
          exact inner_zero_right _
      · exact absurd (Finset.inl_mem_disjSum.1 hk) (h'.1 ▸ h)
      · exact inner_zero_right _
    simp only [e1]
    rw [tT_const]
    refine T3.ext fun n => ?_
    show (TKer.one n e a.1) α a.2 = _
    unfold TKer.one
    by_cases hn : n = 0
    · subst hn
      by_cases q : e = a.1
      · by_cases q' : α = a.2
        · rw [if_pos ⟨rfl, q⟩, if_pos ⟨q, q'⟩, q', one_smul]; exact Matrix.one_apply_eq _
        · rw [if_pos ⟨rfl, q⟩, if_neg fun h => q' h.2, zero_smul]; exact Matrix.one_apply_ne q'
      · simp [q]
    · have h1 : (1 : T3) n = 0 := by
        fin_cases n
        · exact absurd rfl hn
        · rfl
        · rfl
      simp [hn, h1]
  | inr g =>
    have hg : g = f := Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 hk)
    subst hg
    have hc : (⟨.inr g, hk⟩ : cpK K g) = cLab K g := rfl
    refine T3.ext fun n => ?_
    show QprimeKer K X n g a.1 α a.2 = taylorCoeff n _
    by_cases h : a.1 ∈ ballF K g
    · rw [Qprime_eq hτ g h]
      refine congrArg _ (funext fun t => ?_)
      unfold colV
      rw [dif_pos h, hc]
      unfold colF
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ => Lie N), zero_add]
      intro q
      have := congrArg Subtype.val q
      simp [cLab, fLab] at this
    · rw [Qprime_off g h]
      have e1 : (fun t => inner ℝ (lieBasis N α) (colV K X g a t ⟨.inr g, hk⟩)) = fun _ => 0 := funext fun t => by
        unfold colV; rw [dif_neg h]; exact inner_zero_right _
      rw [e1]
      exact (congrArg (fun q : T3 => q n) (tT_const 0)).trans (by simp) |>.symm

/-- The coordinates of the columns are smooth in `t`. -/
theorem colV_smooth (hτ : CpTau K X τ) (k : cpK K f × LieIdx N) (a : FLab N) :
    ContDiffAt ℝ 2 (fun t => inner ℝ (lieBasis N k.2) (colV K X f a t k.1)) 0 := by
  classical
  unfold colV
  split_ifs with h
  · unfold colF
    simp only [Pi.add_apply, inner_add_right]
    refine contDiffAt_const.add ?_
    by_cases q : k.1 = cLab K f
    · simp only [q, Pi.single_eq_same]
      exact cB_entry_smooth hτ f h k.2 _
    · simp only [Pi.single_eq_of_ne (M := fun _ => Lie N) q]
      exact contDiffAt_const
  · exact contDiffAt_const

/-- The entries of `Ξ_f` at a coarse second label vanish. -/
theorem XF_coarse (i : JLab N) (a : FLab N) : XF K X ![i, cl a] = 0 :=
  kSlots_off _ fun h => by
    obtain ⟨-, y, hy⟩ := h
    simp [cl] at hy

/-! ## The contraction -/

theorem Trm.ev (h : Trm (K := K) f τ T) : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ := by
  have := (continuous_abs (G := ℝ)).tendsto 0
  rw [abs_zero] at this
  exact this.eventually (gt_mem_nhds h.pos)

theorem Trm.loc (h : Trm (K := K) f τ T) {t : ℝ} (ht : |t| < τ) (n : ℕ) : ContDiffAt ℝ n (fun a => T t (extK (cpK K f) a)) 0 :=
  ContDiffAt.comp (g := fun q : ℝ × (cpK K f → Lie N) => T q.1 (extK (cpK K f) q.2)) (f := fun a => (t, a)) (0 : cpK K f → Lie N)
    (h.sm t ht n) (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivatives in the coordinate directions are smooth in `t`. -/
theorem Trm.iter_smooth (h : Trm (K := K) f τ T) {m : ℕ} (v : Fin m → cpK K f → Lie N) :
    ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ m (fun a => T t (extK (cpK K f) a)) 0 v) 0 :=
  contDiffAt_iter_partial (G := fun q : ℝ × (cpK K f → Lie N) => T q.1 (extK (cpK K f) q.2))
    (fun n => h.sm 0 (by rw [abs_zero]; exact h.pos) n) m 2 v

theorem jT_on (h : Trm (K := K) f τ T) {m : ℕ} (i : Fin m → cpK K f × LieIdx N) :
    jT T (fun r => inK K (i r)) = tT fun t => iteratedFDeriv ℝ m (fun a => T t (extK (cpK K f) a)) 0 fun r => vb (i r) := by
  refine tT_congr (h.ev.mono fun t ht => ?_)
  have e := map_dL_ofFn (N := N) (fun r => (i r).1.1) fun r => (i r).2
  have e2 := loc_dD (h.dep t) (h.loc ht) (fun r => (i r).1.1) fun r => lieBasis N (i r).2
  refine (congrArg (dD (T t) 0) e).trans (e2.trans ?_)
  refine congrArg _ (funext fun r => funext fun k => ?_)
  unfold rsK atI vb
  by_cases q : k = (i r).1
  · subst q; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne q, Pi.single_eq_of_ne fun q' => q (Subtype.ext q')]

theorem jT_off (h : Trm (K := K) f τ T) {m : ℕ} (i : Fin m → JLab N) {r : Fin m} (hr : (i r).1 ∉ cpK K f) : jT T i = 0 := by
  refine (tT_congr (h.ev.mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _))
  have e := map_dL_ofFn (N := N) (fun r => (i r).1) fun r => (i r).2
  exact (congrArg (dD (T t) 0) e).trans (loc_off (h.dep t) (h.loc ht) _ _ hr)

/-- **The sum of a function of the labels near `f` against the columns of `Ξ_f`.** -/
theorem contrS (hτ : CpTau K X τ) {m : ℕ} {F : ℝ → (cpK K f → Lie N) → ℝ} {D : (Fin m → JLab N) → T3}
    (hoff : ∀ i r, (i r).1 ∉ cpK K f → D i = 0)
    (hon : ∀ i : Fin m → cpK K f × LieIdx N, D (fun r => inK K (i r)) = tT fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r))
    (hs : ∀ i : Fin m → cpK K f × LieIdx N, ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ m (F t) 0 fun r => vb (i r)) 0) (a : Fin m → FLab N) :
    (Sm fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D i) ∧
      ∑' i : Fin m → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D i = tT fun t => iteratedFDeriv ℝ m (F t) 0 fun r => colV K X f (a r) t := by
  classical
  have hj : Function.Injective fun (i : Fin m → cpK K f × LieIdx N) (r : Fin m) => inK K (i r) := fun i i' q =>
    funext fun r => inK_inj (congrFun q r)
  have hsup : (Function.support fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D i) ⊆ Set.range
      fun (i : Fin m → cpK K f × LieIdx N) (r : Fin m) => inK K (i r) := fun i hi => by
    by_contra q
    refine hi ?_
    have : ∃ r, (i r).1 ∉ cpK K f := by
      by_contra q'
      push Not at q'
      exact q ⟨fun r => (⟨(i r).1, q' r⟩, (i r).2), rfl⟩
    obtain ⟨r, hr⟩ := this
    show _ * D i = 0
    rw [hoff i r hr, mul_zero]
  refine ⟨summable_of_hasFiniteSupport ((Set.finite_range _).subset fun i hi => hsup fun q => hi ?_), ?_⟩
  · show n3 _ = 0
    have q' : (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * D i = 0 := q
    exact (congrArg n3 q').trans n3_zero
  · rw [← hj.tsum_eq hsup, tsum_fintype, ← contr hs fun r k => colV_smooth hτ k (a r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hon i]
    exact congrArg (· * _) (Finset.prod_congr rfl fun r _ => XF_eq hτ (i r) (a r))

/-- The contraction of all labels of `jT`. -/
theorem jT_contr {τ' : ℝ} (hτ : CpTau K X τ) (h : Trm (K := K) f τ' T) {m : ℕ} (a : Fin m → FLab N) :
    (Sm fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT T i) ∧
      ∑' i : Fin m → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT T i =
        tT fun t => iteratedFDeriv ℝ m (fun a => T t (extK (cpK K f) a)) 0 fun r => colV K X f (a r) t :=
  contrS hτ (fun i _ hr => jT_off h i hr) (jT_on h) (fun _ => h.iter_smooth _) a

/-- The contraction of all labels of `jT` but the last one. -/
theorem jT_contr1 {τ' : ℝ} (hτ : CpTau K X τ) (h : Trm (K := K) f τ' T) {m : ℕ} (k : cpK K f × LieIdx N) (a : Fin m → FLab N) :
    (Sm fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT T (Fin.snoc i (inK K k) : Fin (m + 1) → JLab N)) ∧
      ∑' i : Fin m → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT T (Fin.snoc i (inK K k) : Fin (m + 1) → JLab N) =
        tT fun t => iteratedFDeriv ℝ m (dd (vb k) fun a => T t (extK (cpK K f) a)) 0 fun r => colV K X f (a r) t := by
  have e (i : Fin m → cpK K f × LieIdx N) : (fun t => iteratedFDeriv ℝ (m + 1) (fun a => T t (extK (cpK K f) a)) 0
      fun r => vb ((Fin.snoc i k : Fin (m + 1) → cpK K f × LieIdx N) r)) =ᶠ[𝓝 0]
        fun t => iteratedFDeriv ℝ m (dd (vb k) fun a => T t (extK (cpK K f) a)) 0 fun r => vb (i r) := h.ev.mono fun t ht => by
    beta_reduce
    rw [← iter_snoc (h.loc ht (m + 1))]
    refine congrArg _ (funext fun r => ?_)
    refine Fin.lastCases ?_ (fun r => ?_) r
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  refine contrS hτ (fun i r hr => jT_off h _ (r := r.castSucc) (by rw [Fin.snoc_castSucc]; exact hr)) (fun i => ?_)
    (fun i => (h.iter_smooth _).congr_of_eventuallyEq (e i).symm) a
  rw [← tT_congr (e i), ← jT_on h]
  refine congrArg _ (funext fun r => ?_)
  refine Fin.lastCases ?_ (fun r => ?_) r
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The contraction of all labels of `jT` but the last two. -/
theorem jT_contr2 {τ' : ℝ} (hτ : CpTau K X τ) (h : Trm (K := K) f τ' T) {m : ℕ} (k k' : cpK K f × LieIdx N) (a : Fin m → FLab N) :
    (Sm fun i : Fin m → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
        jT T (Fin.snoc (Fin.snoc i (inK K k') : Fin (m + 1) → JLab N) (inK K k) : Fin (m + 2) → JLab N)) ∧
      ∑' i : Fin m → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
        jT T (Fin.snoc (Fin.snoc i (inK K k') : Fin (m + 1) → JLab N) (inK K k) : Fin (m + 2) → JLab N) =
        tT fun t => iteratedFDeriv ℝ m (dd (vb k') (dd (vb k) fun a => T t (extK (cpK K f) a))) 0 fun r => colV K X f (a r) t := by
  have e (i : Fin m → cpK K f × LieIdx N) : (fun t => iteratedFDeriv ℝ (m + 2) (fun a => T t (extK (cpK K f) a)) 0
      fun r => vb ((Fin.snoc (Fin.snoc i k' : Fin (m + 1) → cpK K f × LieIdx N) k : Fin (m + 2) → cpK K f × LieIdx N) r)) =ᶠ[𝓝 0]
        fun t => iteratedFDeriv ℝ m (dd (vb k') (dd (vb k) fun a => T t (extK (cpK K f) a))) 0 fun r => vb (i r) := h.ev.mono fun t ht => by
    beta_reduce
    rw [← iter_snoc (contDiffAt_dd (m := m + 1) (n := m + 2) (h.loc ht (m + 2)) (by omega) (vb k)), ← iter_snoc (h.loc ht (m + 2))]
    refine congrArg _ (funext fun r => ?_)
    refine Fin.lastCases ?_ (fun r => ?_) r
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  refine contrS hτ (fun i r hr => jT_off h _ (r := r.castSucc.castSucc) (by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hr)) (fun i => ?_)
    (fun i => (h.iter_smooth _).congr_of_eventuallyEq (e i).symm) a
  rw [← tT_congr (e i), ← jT_on h]
  refine congrArg _ (funext fun r => ?_)
  refine Fin.lastCases ?_ (fun r => ?_) r
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun r => ?_) r
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

end YMFlow.M3.Proofs.Ends
