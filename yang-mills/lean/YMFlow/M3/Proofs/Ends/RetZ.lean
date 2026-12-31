module

public import YMFlow.M3.Proofs.Ends.GapZ
public import YMFlow.M3.Proofs.Ends.Core
public import YMFlow.M3.Proofs.Ends.OneLat
public import YMFlow.Lib.Ward.RV10

/-!
# l.ends, helper: the retained vertices at `ϑ = 0`

The vertices of the joint space with the gapped line (the identity on the coarse labels) integrated out, against the columns of `Ξ_f`, are the vertices of the
fine lattice (B:605): `retz3`, `retz4`, `retz2`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

theorem app_XF {I : Type} [Fintype I] (V : (I → JLab N) → T3) (a : I → FLab N) :
    app (fun _ => tr (XF K X)) V (lz Sum.inl a) = ∑' i : I → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl (a r)]) * V i := rfl

/-- A product of columns of `Ξ_f` has finite support. -/
theorem col_set {I : Type} [Fintype I] (a : I → FLab N) : {z : I → JLab N | ∏ r, XF K X ![z r, Lib.Graphs.jl (a r)] ≠ 0}.Finite := by
  refine (Set.Finite.pi' fun r => colS_fin (K := K) (X := X) (a r)).subset fun z hz r => ?_
  exact fun q => hz (Finset.prod_eq_zero (Finset.mem_univ r) q)

theorem col_sm {I : Type} [Fintype I] (a : I → FLab N) (V : (I → JLab N) → T3) : Sm fun z : I → JLab N => (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * V z :=
  sm_fin (col_set a) fun _ hz => left_ne_zero_of_mul hz

/-- An inner sum against columns of `Ξ_f` is taken last. -/
theorem col_swap {I Q : Type} [Fintype I] (a : I → FLab N) {h : (I → JLab N) → Q → T3} (hh : ∀ z, Sm (h z)) :
    (Sm fun q => ∑' z : I → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * h z q) ∧
      ∑' z : I → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * ∑' q, h z q = ∑' q, ∑' z : I → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * h z q := by
  classical
  have e : ∀ f : (I → JLab N) → T3, ∑' z : I → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * f z =
      ∑ z ∈ (col_set (K := K) (X := X) a).toFinset, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * f z := fun f => tsum_eq_sum fun z hz => by
    have : ∏ r, XF K X ![z r, Lib.Graphs.jl (a r)] = 0 := by
      by_contra q
      exact hz ((col_set a).mem_toFinset.2 q)
    rw [this, zero_mul]
  simp only [e]
  refine ⟨Sm.finset_sum _ fun z _ => (hh z).mul_left _, ?_⟩
  rw [Summable.tsum_finsetSum fun z _ => ((hh z).mul_left _).summable]
  exact Finset.sum_congr rfl fun z _ => ((hh z).summable.tsum_mul_left _).symm

section Vert

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {τ : ℝ} (hτ : CpTau K X τ)
include hτ

/-- **The cubic vertex.** -/
theorem retz3 (a : Fin 3 → FLab N) : app (fun _ => tr (XF K X)) (phV K X W0) (lz Sum.inl a) = oV W0.toLocalTerms (fineX K.b X) a :=
  (app_XF _ a).trans (ret_three W0 hτ a).2

theorem phV_mid (i : JLab N) (q q' : FLab N) : phV K X W0 ![cl q, i, cl q'] = 0 := by
  have h := phV_perm W0 hτ (m := 2) (Equiv.swap 0 1) ![i, cl q, cl q']
  have e : (fun r => (![i, cl q, cl q'] : Fin 3 → JLab N) (Equiv.swap (0 : Fin 3) 1 r)) = ![cl q, i, cl q'] := by
    funext r; fin_cases r <;> rfl
  rw [e] at h
  exact h.trans (phV_cc W0 hτ i q q')

/-- The cubic vertex at one coarse label. -/
theorem retz_BT (q : FLab N) (a : Fin 2 → FLab N) :
    app (fun _ => tr (XF K X)) (fun x : Fin 2 → JLab N => phV K X W0 ![cl q, x 0, x 1]) (lz Sum.inl a) = BT K X q.1 q.2 (a 0) (a 1) := by
  refine (app_XF _ a).trans (Eq.trans (tsum_congr fun i => congrArg _ ?_) (ret_BT W0 hτ q.1 q.2 a).2)
  have h := phV_perm W0 hτ (m := 2) (Equiv.ofBijective ![2, 0, 1] (by decide)) (Fin.snoc i (cl (q.1, q.2)) : Fin 3 → JLab N)
  refine Eq.trans (congrArg (phV K X W0) ?_) h
  funext r; fin_cases r <;> rfl

omit hτ in
theorem P4_gO (x : Fin 2 ⊕ Fin 2 → JLab N) : P4 (phV K X W0) (kf (gO N)) x =
    ∑' q : FLab N, phV K X W0 ![cl q, x (.inl 0), x (.inl 1)] * phV K X W0 ![cl q, x (.inr 0), x (.inr 1)] :=
  gO_sum fun y => phV K X W0 ![y 0, x (.inl 0), x (.inl 1)] * phV K X W0 ![y 1, x (.inr 0), x (.inr 1)]

/-- A pairing of two cubic vertices. -/
theorem retz_P4 (hg : GKer K.b X (gO N) 0) (a : Fin 2 ⊕ Fin 2 → FLab N) :
    (Sm fun q : FLab N => BT K X q.1 q.2 (a (.inl 0)) (a (.inl 1)) * BT K X q.1 q.2 (a (.inr 0)) (a (.inr 1))) ∧
    app (fun _ => tr (XF K X)) (P4 (phV K X W0) (kf (gO N))) (lz Sum.inl a) =
      ∑' q : FLab N, BT K X q.1 q.2 (a (.inl 0)) (a (.inl 1)) * BT K X q.1 q.2 (a (.inr 0)) (a (.inr 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  obtain ⟨h1, h2⟩ := col_swap (K := K) (X := X) a (h := fun (z : Fin 2 ⊕ Fin 2 → JLab N) (q : FLab N) =>
    phV K X W0 ![cl q, z (.inl 0), z (.inl 1)] * phV K X W0 ![cl q, z (.inr 0), z (.inr 1)]) fun z =>
      gO_sm (f := fun y => phV K X W0 ![y 0, z (.inl 0), z (.inl 1)] * phV K X W0 ![y 1, z (.inr 0), z (.inr 1)]) (P4_sm (stJ K) vV vg z)
  have e : ∀ q : FLab N, ∑' z : Fin 2 ⊕ Fin 2 → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) *
      (phV K X W0 ![cl q, z (.inl 0), z (.inl 1)] * phV K X W0 ![cl q, z (.inr 0), z (.inr 1)]) =
      BT K X q.1 q.2 (a (.inl 0)) (a (.inl 1)) * BT K X q.1 q.2 (a (.inr 0)) (a (.inr 1)) := fun q => by
    have m : (∑' z : Fin 2 ⊕ Fin 2 → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) *
        (phV K X W0 ![cl q, z (.inl 0), z (.inl 1)] * phV K X W0 ![cl q, z (.inr 0), z (.inr 1)])) =
        (∑' u : Fin 2 → JLab N, (∏ r, XF K X ![u r, Lib.Graphs.jl (a (.inl r))]) * phV K X W0 ![cl q, u 0, u 1]) *
          ∑' u : Fin 2 → JLab N, (∏ r, XF K X ![u r, Lib.Graphs.jl (a (.inr r))]) * phV K X W0 ![cl q, u 0, u 1] := by
      rw [← (YMFlow.Lib.Ward.tsum_mul_T3 (col_sm (fun r => a (.inl r)) fun u => phV K X W0 ![cl q, u 0, u 1])
        (col_sm (fun r => a (.inr r)) fun u => phV K X W0 ![cl q, u 0, u 1])).2, ← (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 2) (JLab N)).symm.tsum_eq]
      refine tsum_congr fun p => ?_
      rw [Fintype.prod_sum_type]
      exact mul_mul_mul_comm _ _ _ _
    rw [m]
    exact congrArg₂ (· * ·) (retz_BT W0 hτ q fun r => a (.inl r)) (retz_BT W0 hτ q fun r => a (.inr r))
  simp only [e] at h1 h2
  refine ⟨h1, (app_XF _ a).trans (Eq.trans (tsum_congr fun z => ?_) h2)⟩
  rw [P4_gO]

/-- **The quartic vertex.** -/
theorem retz4 (hg : GKer K.b X (gO N) 0) (a : Fin 2 ⊕ Fin 2 → FLab N) :
    app (fun _ => tr (XF K X)) (F4r (phV K X W0) (phQ K X W0) (kf (gO N))) (lz Sum.inl a) = oQ W0.toLocalTerms (fineX K.b X) a := by
  obtain ⟨s0, e0⟩ := retz_P4 W0 hτ hg a
  obtain ⟨s1, e1⟩ := retz_P4 W0 hτ hg fun r => a (eX r)
  obtain ⟨s2, e2⟩ := retz_P4 W0 hτ hg fun r => a (eY r)
  have m1 := app_equiv (L := tr (XF K X)) eX (P4 (phV K X W0) (kf (gO N))) (lz Sum.inl a)
  have m2 := app_equiv (L := tr (XF K X)) eY (P4 (phV K X W0) (kf (gO N))) (lz Sum.inl a)
  have hQ : app (fun _ => tr (XF K X)) (phQ K X W0) (lz Sum.inl a) =
      app (fun _ => tr (XF K X)) (phV K X W0) (lz Sum.inl fun r : Fin 4 => a ((finSumFinEquiv (m := 2) (n := 2)).symm r)) := by
    have e : phQ K X W0 = fun x : Fin 2 ⊕ Fin 2 → JLab N => phV K X W0 fun r : Fin 4 => x ((finSumFinEquiv (m := 2) (n := 2)).symm r) :=
      funext fun x => phQ_eq W0 x
    rw [e]
    exact app_equiv (L := tr (XF K X)) (finSumFinEquiv (m := 2) (n := 2)).symm (phV K X W0 : (Fin 4 → JLab N) → T3) (lz Sum.inl a)
  have h4 := (ret_four W0 hτ fun r : Fin 4 => a ((finSumFinEquiv (m := 2) (n := 2)).symm r)).2.2
  have hc := ((s2.add s1).add s0).colours
  have hT := (col_sm (K := K) (X := X) a (phQ K X W0)).summable.hasSum.add (((col_sm (K := K) (X := X) a (P4 (phV K X W0) (kf (gO N)))).summable.hasSum.add
    ((col_sm (K := K) (X := X) a fun x => P4 (phV K X W0) (kf (gO N)) fun r => x (eX r)).summable.hasSum.add
      (col_sm (K := K) (X := X) a fun x => P4 (phV K X W0) (kf (gO N)) fun r => x (eY r)).summable.hasSum)).const_smul (-1 : ℝ))
  refine (app_XF _ a).trans (Eq.trans (tsum_congr fun z => ?_) (hT.tsum_eq.trans ?_))
  · unfold F4r
    rw [mul_add, mTs, mul_add, mul_add]
  · have k0 : ∑' z : Fin 2 ⊕ Fin 2 → JLab N, (∏ r, XF K X ![z r, Lib.Graphs.jl (a r)]) * phQ K X W0 z = oQ W0.toLocalTerms (fineX K.b X) a +
        ((∑' q : FLab N, BT K X q.1 q.2 (a (.inl 0)) (a (.inr 1)) * BT K X q.1 q.2 (a (.inl 1)) (a (.inr 0)) +
          ∑' q : FLab N, BT K X q.1 q.2 (a (.inl 0)) (a (.inr 0)) * BT K X q.1 q.2 (a (.inl 1)) (a (.inr 1))) +
          ∑' q : FLab N, BT K X q.1 q.2 (a (.inl 0)) (a (.inl 1)) * BT K X q.1 q.2 (a (.inr 0)) (a (.inr 1))) := by
      refine (hQ.trans h4).trans (congrArg₂ (· + ·) (congrArg (phF K X W0) (funext fun r => by fin_cases r <;> rfl)) ?_)
      refine Eq.trans (tsum_congr fun f => Finset.sum_congr rfl fun γ _ => ?_) (hc.2.trans ?_)
      · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_comm _ _) rfl) rfl
      · exact ((s2.add s1).summable.tsum_add s0.summable).trans (congrArg (· + _) (s2.summable.tsum_add s1.summable))
    have k1 := m1.trans e1
    have k2 := m2.trans e2
    have alg : ∀ o x y z : T3, o + ((x + y) + z) + (-1 : ℝ) • (z + (y + x)) = o := fun o x y z => by module
    refine Eq.trans (congrArg₂ (· + ·) k0 (congrArg ((-1 : ℝ) • ·) (congrArg₂ (· + ·) e0 (congrArg₂ (· + ·) k1 k2)))) ?_
    exact alg _ _ _ _

/-- The retained second derivative, before the columns of `Ξ_f`. -/
theorem W2r_gO (hg : GKer K.b X (gO N) 0) (x : Fin 2 → JLab N) :
    W2r (phV K X W0) (phQ K X W0) (wG W1 H K X 0) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab)) (pG W0 W1 H K X (gO N) 0) (kf (gO N)) x =
      wV K X W1 H x + (1 / 2 : ℝ) • ∑' q : FLab N, phQ K X W0 (Sum.elim x ![cl q, cl q]) := by
  have e1 : wG W1 H K X 0 x = wV K X W1 H x := by
    unfold wG
    rw [gg2_zero, smul_zero, add_zero]
  have e2 : U2 (phQ K X W0) (kf (gO N)) x = ∑' q : FLab N, phQ K X W0 (Sum.elim x ![cl q, cl q]) := gO_sum fun y => phQ K X W0 (Sum.elim x y)
  have e3 : U4 (phV K X W0) (kf (gO N)) x = 0 := by
    refine (gO_sum fun y => P4 (phV K X W0) (kf (gO N)) (Sum.elim ![x 0, y 0] ![x 1, y 1])).trans ((tsum_congr fun q => ?_).trans tsum_zero)
    refine (P4_gO W0 _).trans ((tsum_congr fun q' => ?_).trans tsum_zero)
    exact mul_eq_zero_of_left (phV_mid W0 hτ (x 0) q' q) _
  have e4 : U6 (phV K X W0) (pG W0 W1 H K X (gO N) 0) (kf (gO N)) x = 0 :=
    (gO_sum fun y => pG W0 W1 H K X (gO N) 0 (y 0) * phV K X W0 ![y 1, x 0, x 1]).trans ((tsum_congr fun q =>
      mul_eq_zero_of_left (pG_cl W0 W1 H hτ hg q) _).trans tsum_zero)
  unfold W2r
  rw [e1, e2, e3, e4, gg1_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

/-- **The second derivative.** -/
theorem retz2 (hg : GKer K.b X (gO N) 0) (a : Fin 2 → FLab N) :
    app (fun _ => tr (XF K X)) (W2r (phV K X W0) (phQ K X W0) (wG W1 H K X 0) (gg1 (jD1 K.b X) (tl (0 : TKer N (Pt ℤ) JLink).lab))
      (pG W0 W1 H K X (gO N) 0) (kf (gO N))) (lz Sum.inl a) = oW W1.toLocalTerms H (fineX K.b X) a := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  obtain ⟨h1, h2, h3⟩ := ret_two W0 W1 H hτ a
  have hs : ∀ x : Fin 2 → JLab N, Sm fun q : FLab N => phQ K X W0 (Sum.elim x ![cl q, cl q]) := fun x =>
    gO_sm (f := fun y => phQ K X W0 (Sum.elim x y)) (U2_sm (stJ K) (phQ_vx W0) vg x)
  have e : ∀ x : Fin 2 → JLab N, ∑' f, ∑ γ, phV K X W0 (Fin.snoc (Fin.snoc x (cl (f, γ)) : Fin 3 → JLab N) (cl (f, γ)) : Fin 4 → JLab N) =
      ∑' q : FLab N, phQ K X W0 (Sum.elim x ![cl q, cl q]) := fun x => by
    refine Eq.trans (tsum_congr fun f => Finset.sum_congr rfl fun γ _ => ?_) (hs x).colours.2
    exact congrArg (phV K X W0) (funext fun r => by fin_cases r <;> rfl)
  simp only [e] at h2 h3
  have hT := h1.summable.hasSum.add (h2.summable.hasSum.const_smul (1 / 2 : ℝ))
  refine (app_XF _ a).trans (Eq.trans (tsum_congr fun z => ?_) (hT.tsum_eq.trans ?_))
  · rw [W2r_gO W0 W1 H hτ hg, mul_add, mTs]
  · have k := congrArg ((1 / 2 : ℝ) • ·) h3
    have alg : ∀ x y w : T3, (1 / 2 : ℝ) • ((2 : ℝ) • x + y) = (1 / 2 : ℝ) • ((2 : ℝ) • w) → x + (1 / 2 : ℝ) • y = w := fun x y w h => by
      have e1 : (1 / 2 : ℝ) • ((2 : ℝ) • x + y) = x + (1 / 2 : ℝ) • y := by module
      have e2 : (1 / 2 : ℝ) • ((2 : ℝ) • w) = w := by module
      rwa [e1, e2] at h
    exact alg _ _ _ k

end Vert

end YMFlow.M3.Proofs.Ends
