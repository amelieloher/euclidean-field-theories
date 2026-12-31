module

public import YMFlow.M3.Proofs.Ends.CLink

/-!
# l.ends, helper: the coupling and the Haar density of a coarse link against the columns of `Ξ_f`, modulo `t³` (B:586-600)

For a coarse link `f` and fine labels `a_r`, with `BT f γ a b` the cubic derivative of the coupling at the coarse label `(f,γ)` and two columns of `Ξ_f`:
three columns give zero (`cp_three`), four columns give `Σ_γ Σ_{3 pairings} BT BT` (`cp_four`), two columns and twice the coarse label, summed over
the colour, give `-2` times the second derivative of the Haar density of the coarse link (`cp_two`), and the derivatives with two coarse
labels vanish at the order three (`cp_ggx`). The derivatives at coarse labels only do not depend on `t` (`cp_gggg`, `haar_gg`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD atI extK)

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The coupling of the coarse link `f` as a function of the fields near `f`. -/
@[expose] def gC (f : Link ℤ) (t : ℝ) (a : cpK K f → Lie N) : ℝ := cpT0 K X f t (extK (cpK K f) a)

/-- The coarse label `(f,γ)` among the labels near `f`. -/
@[expose] def cG1 (f : Link ℤ) (γ : LieIdx N) : cpK K f × LieIdx N := (cLab K f, γ)

/-- The cubic derivative of the coupling at `(f,γ)` and two columns of `Ξ_f`. -/
@[expose] def BT (f : Link ℤ) (γ : LieIdx N) (a b : FLab N) : T3 :=
  tT fun t => iteratedFDeriv ℝ 2 (dd (vb (cG1 K f γ)) (gC K X f t)) 0 fun r => colV K X f (![a, b] r) t

/-- The Haar density of the coarse link `f` as a function of the joint field. -/
@[expose] def hC (H : HaarChart N) (f : Link ℤ) (t : ℝ) (A : JLink → Lie N) : ℝ := hL H X f t (A (.inr f))

variable {K X} {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ)

include hτ

theorem trm_cp : Trm (K := K) f τ (cpT0 K X f) where
  pos := hτ.pos
  dep := (frg_cp K X hτ.pos hτ.fl).dep f
  sm := (frg_cp K X hτ.pos hτ.fl).sm f

omit hτ in
theorem trm_haar (H : HaarChart N) : Trm (K := K) f 1 (hC X H f) where
  pos := one_pos
  dep t A A' h := congrArg (hL H X f t) (h _ (Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self f)))
  sm t ht n := by
    have h1 := hL_smooth H X f t n
    have h2 : ContDiffAt ℝ n (fun q : ℝ × (cpK K f → Lie N) => (q.1, cL K f q.2)) (t, 0) :=
      contDiffAt_fst.prodMk ((cL K f).contDiff.contDiffAt.comp (t, (0 : cpK K f → Lie N)) contDiffAt_snd)
    have h1' : ContDiffAt ℝ n (fun q : ℝ × Lie N => hL H X f q.1 q.2) ((fun q : ℝ × (cpK K f → Lie N) => (q.1, cL K f q.2)) (t, 0)) := by
      show ContDiffAt ℝ n _ (t, cL K f 0)
      rw [map_zero]; exact h1
    refine (h1'.comp (t, (0 : cpK K f → Lie N)) h2).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show hL H X f q.1 (extK (cpK K f) q.2 (.inr f)) = hL H X f q.1 (q.2 (cLab K f))
    unfold extK
    rw [dif_pos (show (Sum.inr f : JLink) ∈ cpK K f from (cLab K f).2)]; rfl

omit hτ in
private theorem dd_gC (t : ℝ) (a : cpK K f → Lie N) :
    dd a (gC K X f t) = dd a fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a) := by
  funext p
  unfold dd gC cpT0
  rw [fderiv_sub_const]

private theorem gC_smooth {t : ℝ} (ht : |t| < τ) (n : ℕ) : ContDiffAt ℝ n (gC K X f t) 0 := (trm_cp hτ f).loc ht n

/-- **Three columns of `Ξ_f`.** -/
theorem cp_three (a : Fin 3 → FLab N) : (Sm fun i : Fin 3 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) i) ∧
    ∑' i : Fin 3 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) i = 0 := by
  have h := jT_contr hτ (trm_cp hτ f) a
  refine ⟨h.1, h.2.trans ((tT_congr ((trm_cp hτ f).ev.mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _)))⟩
  have e : (fun r => colV K X f (a r) t) = ![colV K X f (a 0) t, colV K X f (a 1) t, colV K X f (a 2) t] := by
    funext r; fin_cases r <;> rfl
  rw [e]
  refine (iter_three (gC_smooth hτ f ht 3) _ _ _).trans ?_
  rw [dd_gC]
  exact cp_rrr hτ f ht (ret_colV _ t) (ret_colV _ t) (ret_colV _ t)

omit hτ in
/-- The gapped direction may be taken last. -/
private theorem dd_rot {F : (cpK K f → Lie N) → ℝ} (hF : ContDiffAt ℝ (3 : ℕ) F 0) (x y g : cpK K f → Lie N) :
    dd x (dd y (dd g F)) 0 = dd g (dd x (dd y F)) 0 := by
  have e : dd y (dd g F) =ᶠ[𝓝 0] dd g (dd y F) := (ev_smooth (n := 3) hF).mono fun p hp => dd_comm (hp.of_le (by norm_num)) g y
  rw [(dd_congr e x).self_of_nhds]
  exact dd_comm (contDiffAt_dd (m := 2) hF (by norm_num) y) g x

private theorem BT_at {t : ℝ} (ht : |t| < τ) (γ : LieIdx N) (a b : FLab N) :
    iteratedFDeriv ℝ 2 (dd (vb (cG1 K f γ)) (gC K X f t)) 0 (fun r => colV K X f (![a, b] r) t) =
      dd (Pi.single (cLab K f) (lieBasis N γ)) (dd (colV K X f a t) (dd (colV K X f b t)
        fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a))) 0 := by
  have e : (fun r => colV K X f ((![a, b] : Fin 2 → FLab N) r) t) = ![colV K X f a t, colV K X f b t] := by
    funext r; fin_cases r <;> rfl
  rw [e, iter_two (contDiffAt_dd (m := 2) (n := 3) (gC_smooth hτ f ht 3) (by norm_num) _), dd_rot f (gC_smooth hτ f ht 3), dd_gC]
  rfl

private theorem BT_smooth (γ : LieIdx N) (a b : FLab N) :
    ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ 2 (dd (vb (cG1 K f γ)) (gC K X f t)) 0 fun r => colV K X f (![a, b] r) t) 0 := by
  refine contr_smooth (F := fun t => dd (vb (cG1 K f γ)) (gC K X f t)) (fun i => ?_) (v := fun r t => colV K X f (![a, b] r) t)
    fun r k => colV_smooth hτ k _
  refine ((trm_cp hτ f).iter_smooth (m := 3) (Fin.snoc (fun r => vb (i r)) (vb (cG1 K f γ)))).congr_of_eventuallyEq
    ((trm_cp hτ f).ev.mono fun t ht => ?_)
  exact (iter_snoc (m := 2) (gC_smooth hτ f ht 3) _ _).symm

/-- The cubic derivative at `(f,γ)` as a sum over the labels. -/
theorem cp_BT (γ : LieIdx N) (a : Fin 2 → FLab N) :
    (Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N)) ∧
    ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) =
      BT K X f γ (a 0) (a 1) := by
  have h := jT_contr1 hτ (trm_cp hτ f) (cG1 K f γ) a
  refine ⟨h.1, h.2.trans (congrArg tT (funext fun t => congrArg _ (funext fun r => ?_)))⟩
  congr 1; fin_cases r <;> rfl

/-- **Four columns of `Ξ_f`**: the sum over the pairings. -/
theorem cp_four (a : Fin 4 → FLab N) : (Sm fun i : Fin 4 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) i) ∧
    ∑' i : Fin 4 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (cpT0 K X f) i =
      ∑ γ, (BT K X f γ (a 1) (a 2) * BT K X f γ (a 0) (a 3) + BT K X f γ (a 0) (a 2) * BT K X f γ (a 1) (a 3) +
        BT K X f γ (a 0) (a 1) * BT K X f γ (a 2) (a 3)) := by
  have h := jT_contr hτ (trm_cp hτ f) a
  refine ⟨h.1, h.2.trans ?_⟩
  have s := fun γ a b => BT_smooth hτ f γ a b
  unfold BT
  simp only [← tT_mul (s _ _ _) (s _ _ _)]
  simp only [← tT_add ((s _ _ _).mul (s _ _ _)) ((s _ _ _).mul (s _ _ _)),
    ← tT_add (((s _ _ _).mul (s _ _ _)).add ((s _ _ _).mul (s _ _ _))) ((s _ _ _).mul (s _ _ _))]
  rw [← tT_sum _ _ fun γ => (((s _ _ _).mul (s _ _ _)).add ((s _ _ _).mul (s _ _ _))).add ((s _ _ _).mul (s _ _ _))]
  refine tT_congr ((trm_cp hτ f).ev.mono fun t ht => ?_)
  have e : (fun r => colV K X f (a r) t) = ![colV K X f (a 0) t, colV K X f (a 1) t, colV K X f (a 2) t, colV K X f (a 3) t] := by
    funext r; fin_cases r <;> rfl
  beta_reduce
  rw [e]
  refine (iter_four (gC_smooth hτ f ht 4) _ _ _ _).trans ?_
  rw [dd_gC]
  refine (cp_schur hτ f ht (ret_colV _ t) (ret_colV _ t) (ret_colV _ t) (ret_colV _ t)).trans (Finset.sum_congr rfl fun γ _ => ?_)
  rw [BT_at hτ f ht, BT_at hτ f ht, BT_at hτ f ht, BT_at hτ f ht, BT_at hτ f ht, BT_at hτ f ht]

/-! ## The Haar density and the coarse labels -/

omit hτ in
/-- Near `0` the Haar density is the function of the coarse coordinate. -/
theorem hC_ev (H : HaarChart N) (t : ℝ) : ∀ᶠ a in 𝓝 (0 : cpK K f → Lie N), hC X H f t (extK (cpK K f) a) = logUpsilonNeg H (cL K f a) := by
  have h0 : Tendsto (cL K f) (𝓝 0) (𝓝 0) := by
    have := (cL K f).continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 H.r_pos)] with a ha
  have e : extK (cpK K f) a (.inr f) = cL K f a := by
    unfold extK
    rw [dif_pos (show (Sum.inr f : JLink) ∈ cpK K f from (cLab K f).2)]; rfl
  unfold hC hL
  rw [e]
  refine Eq.trans (congrArg _ ?_) (logUps_ad H (expSU (((1 / 2 : ℝ) * (ptR f.1 0 + midpt f 0) * (midpt f 1 - ptR f.1 1) * t) • X)) ha)
  rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.Upsilon_eq_Ex]
  rfl

omit hτ in
/-- The second derivative of a function of one linear coordinate. -/
theorem dd_lin {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : G → ℝ} (L : E →L[ℝ] G)
    (hφ : ContDiffAt ℝ (2 : ℕ) φ 0) (a b : E) : dd b (dd a fun u => φ (L u)) 0 = dd (L b) (dd (L a) φ) 0 := by
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by have := L.continuous.tendsto 0; rwa [map_zero] at this
  have c {φ : G → ℝ} {p : E} (h : DifferentiableAt ℝ φ (L p)) (a : E) : dd a (fun u => φ (L u)) p = dd (L a) φ (L p) := by
    show (fderiv ℝ (φ ∘ L) p) a = _
    rw [(h.hasFDerivAt.comp p L.hasFDerivAt).fderiv]; rfl
  have e : dd a (fun u => φ (L u)) =ᶠ[𝓝 0] fun p => dd (L a) φ (L p) :=
    (hL.eventually (ev_smooth (n := 2) hφ)).mono fun p hp => c (hp.differentiableAt (by norm_num)) a
  rw [(dd_congr e b).self_of_nhds, c (by
    rw [map_zero]; exact (contDiffAt_dd (m := 1) hφ (by norm_num) (L a)).differentiableAt (by norm_num)) b, map_zero]

omit hτ in
private theorem haar_iter (H : HaarChart N) {t : ℝ} (ht : |t| < 1) (a b : cpK K f → Lie N) :
    iteratedFDeriv ℝ 2 (fun u => hC X H f t (extK (cpK K f) u)) 0 ![b, a] = dd (cL K f b) (dd (cL K f a) (logUpsilonNeg H)) 0 := by
  rw [iter_two ((trm_haar (K := K) (X := X) f H).loc ht 2),
    (dd_congr (dd_congr (hC_ev f H t) a) b).self_of_nhds, dd_lin (cL K f) (contDiffAt_logUps H 2)]

private theorem cp4_smooth (γ : LieIdx N) (a : Fin 2 → FLab N) : ContDiffAt ℝ 2 (fun t => iteratedFDeriv ℝ 2
    (dd (vb (cG1 K f γ)) (dd (vb (cG1 K f γ)) (gC K X f t))) 0 fun r => colV K X f (a r) t) 0 := by
  refine contr_smooth (F := fun t => dd (vb (cG1 K f γ)) (dd (vb (cG1 K f γ)) (gC K X f t))) (fun i => ?_)
    (v := fun r t => colV K X f (a r) t) fun r k => colV_smooth hτ k _
  refine ((trm_cp hτ f).iter_smooth (m := 4) (Fin.snoc (Fin.snoc (fun r => vb (i r)) (vb (cG1 K f γ)) : Fin 3 → cpK K f → Lie N)
    (vb (cG1 K f γ)))).congr_of_eventuallyEq ((trm_cp hτ f).ev.mono fun t ht => ?_)
  refine Eq.trans ?_ (iter_snoc (m := 3) (gC_smooth hτ f ht 4) _ _).symm
  exact (iter_snoc (m := 2) (contDiffAt_dd (m := 3) (n := 4) (gC_smooth hτ f ht 4) (by norm_num) _) _ _).symm

/-- **Two columns of `Ξ_f` and twice the coarse label**: the coupling against the Haar density of the coarse link. -/
theorem cp_two (H : HaarChart N) (a : Fin 2 → FLab N) :
    (∀ γ, Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
      jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N)) ∧
    (Sm fun i : Fin 2 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (hC X H f) i) ∧
    ∑ γ, (∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
      jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N)) +
      (2 : ℝ) • ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * jT (hC X H f) i = 0 := by
  have h1 := fun γ => jT_contr2 hτ (trm_cp hτ f) (cG1 K f γ) (cG1 K f γ) a
  have h2 := jT_contr hτ (trm_haar (K := K) (X := X) f H) a
  refine ⟨fun γ => (h1 γ).1, h2.1, ?_⟩
  have e1 : ∀ γ, ∑' i : Fin 2 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) *
      jT (cpT0 K X f) (Fin.snoc (Fin.snoc i (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) = tT fun t => iteratedFDeriv ℝ 2
        (dd (vb (cG1 K f γ)) (dd (vb (cG1 K f γ)) (gC K X f t))) 0 fun r => colV K X f (a r) t := fun γ => (h1 γ).2
  have s2 := contr_smooth (F := fun t a => hC X H f t (extK (cpK K f) a)) (fun i => (trm_haar (K := K) (X := X) f H).iter_smooth _)
    (v := fun r t => colV K X f (a r) t) fun r k => colV_smooth hτ k _
  rw [Finset.sum_congr rfl fun γ _ => e1 γ, h2.2, ← tT_sum _ _ fun γ => cp4_smooth hτ f γ a, ← tT_const_mul,
    ← tT_add (ContDiffAt.sum fun γ _ => cp4_smooth hτ f γ a) (contDiffAt_const.mul s2)]
  have hev := (trm_haar (K := K) (X := X) f H).ev
  refine (tT_congr (((trm_cp hτ f).ev.and hev).mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _))
  have e : (fun r => colV K X f (a r) t) = ![colV K X f (a 0) t, colV K X f (a 1) t] := by funext r; fin_cases r <;> rfl
  rw [e, haar_iter f H ht.2, ← cp_haar hτ f ht.1 H (ret_colV (a 0) t) (ret_colV (a 1) t)]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  refine (iter_two (contDiffAt_dd (m := 2) (contDiffAt_dd (m := 3) (n := 4) (gC_smooth hτ f ht.1 4) (by norm_num) _) (by norm_num) _) _ _).trans ?_
  rw [dd_gC]
  rfl

/-- **The cubic derivatives at two coarse labels vanish.** -/
theorem cp_ggx (i : JLab N) (γ δ : LieIdx N) : jT (cpT0 K X f) ![i, cl (f, γ), cl (f, δ)] = 0 := by
  by_cases hi : i.1 ∈ cpK K f
  · have e : (![i, cl (f, γ), cl (f, δ)] : Fin 3 → JLab N) = fun r => inK K (![((⟨i.1, hi⟩ : cpK K f), i.2), cG1 K f γ, cG1 K f δ] r) := by
      funext r; fin_cases r <;> rfl
    rw [e, jT_on (trm_cp hτ f)]
    refine (tT_congr ((trm_cp hτ f).ev.mono fun t ht => ?_)).trans ((tT_const 0).trans (zero_smul _ _))
    have e' : (fun r => vb ((![((⟨i.1, hi⟩ : cpK K f), i.2), cG1 K f γ, cG1 K f δ] : Fin 3 → cpK K f × LieIdx N) r)) =
        ![vb ((⟨i.1, hi⟩ : cpK K f), i.2), vb (cG1 K f γ), vb (cG1 K f δ)] := by funext r; fin_cases r <;> rfl
    rw [e']
    refine (iter_three (gC_smooth hτ f ht 3) _ _ _).trans ?_
    rw [dd_gC, (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _).self_of_nhds]
    exact cG_ggx (cB_smooth hτ f ht) (cB_zero hτ f ht) _ (gap_coarse f _) (gap_coarse f _)
  · exact jT_off (trm_cp hτ f) _ (r := 0) hi

/-- **The quartic derivatives at coarse labels do not depend on `t`.** -/
theorem cp_gggg (γ : Fin 4 → LieIdx N) : ∃ a : ℝ, jT (cpT0 K X f) (fun r => cl (f, γ r)) = a • (1 : T3) := by
  have z (t : ℝ) (Y Y' : Lie N) : dd (Pi.single (cLab K f) Y) (dd (Pi.single (cLab K f) Y') (cB K X f t)) 0 = 0 := by
    rw [(dd_congr (F' := fun _ => (0 : Lie N)) (gap_coarse f Y') _).self_of_nhds]; simp [dd]
  have z3 (t : ℝ) (Y Y' Y'' : Lie N) : dd (Pi.single (cLab K f) Y) (dd (Pi.single (cLab K f) Y') (dd (Pi.single (cLab K f) Y'')
      (cB K X f t))) 0 = 0 := by
    have k : dd (Pi.single (cLab K f) Y') (dd (Pi.single (cLab K f) Y'') (cB K X f t)) =ᶠ[𝓝 0] fun _ => 0 :=
      (dd_congr (F' := fun _ => (0 : Lie N)) (gap_coarse f Y'') _).trans (Eventually.of_forall fun u => by simp [dd])
    rw [(dd_congr k _).self_of_nhds]; simp [dd]
  refine ⟨_, (jT_on (trm_cp hτ f) fun r => cG1 K f (γ r)).trans ((tT_congr ((trm_cp hτ f).ev.mono fun t ht => ?_)).trans (tT_const
    (dd (lieBasis N (γ 0), (0 : Lie N)) (dd (lieBasis N (γ 1), (0 : Lie N)) (dd (lieBasis N (γ 2), (0 : Lie N))
      (dd (lieBasis N (γ 3), (0 : Lie N)) hq))) 0)))⟩
  have e' : (fun r => vb (cG1 K f (γ r))) = ![vb (cG1 K f (γ 0)), vb (cG1 K f (γ 1)), vb (cG1 K f (γ 2)), vb (cG1 K f (γ 3))] := by
    funext r; fin_cases r <;> rfl
  rw [e']
  refine (iter_four (gC_smooth hτ f ht 4) _ _ _ _).trans ?_
  rw [dd_gC, (dd_congr (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _) _).self_of_nhds]
  refine (cG_four (cB_smooth hτ f ht) (cB_zero hτ f ht) _ _ _ _).trans ?_
  have g0 (δ : LieIdx N) : dd (Pi.single (cLab K f) (lieBasis N δ)) (cB K X f t) 0 = 0 := (gap_coarse f _).self_of_nhds
  simp only [vb, cG1, cL_single, g0, z, z3, inner_zero_left, inner_zero_right, add_zero, sub_zero]

omit hτ in
/-- The second derivatives of the Haar density at coarse labels do not depend on `t`. -/
theorem haar_gg (K : Construction N ε) (H : HaarChart N) (γ δ : LieIdx N) : ∃ a : ℝ, jT (hC X H f) ![cl (f, γ), cl (f, δ)] = a • (1 : T3) := by
  have e : (![cl (f, γ), cl (f, δ)] : Fin 2 → JLab N) = fun r => inK K (![cG1 K f γ, cG1 K f δ] r) := by
    funext r; fin_cases r <;> rfl
  refine ⟨_, (congrArg _ e).trans ((jT_on (trm_haar (K := K) (X := X) f H) ![cG1 K f γ, cG1 K f δ]).trans
    ((tT_congr ((trm_haar (K := K) (X := X) f H).ev.mono fun t ht => ?_)).trans (tT_const
      (dd (lieBasis N γ) (dd (lieBasis N δ) (logUpsilonNeg H)) 0))))⟩
  have e' : (fun r => vb ((![cG1 K f γ, cG1 K f δ] : Fin 2 → cpK K f × LieIdx N) r)) = ![vb (cG1 K f γ), vb (cG1 K f δ)] := by
    funext r; fin_cases r <;> rfl
  rw [e', haar_iter f H ht]
  simp only [vb, cG1, cL_single]

end YMFlow.M3.Proofs.Ends
