module

public import YMFlow.M3.Proofs.Ends.RetA
public import YMFlow.M3.Proofs.Ends.OneLat
public import YMFlow.M3.Statements.Joint.Retained

/-!
# l.ends, helper: the retained vertices at `ϑ = 1`

x.retained, read for the effective vertices of the splitting: at the columns of `Ξ_c` the vertices `Φ'''`, `F4r`, `W2r` are those of one lattice
(`ret3`, `ret4`, `ret2`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}
  {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} {J : JointData N}

/-- `Ξ_c(i,e)`. -/
@[expose] def xiT (K : Construction N ε) (X : Lie N) (J : JointData N) (i : JLab N) (e : FLab N) : T3 := T3.mk (Retained.xi K X J i e)

theorem app_xi {I : Type} [Fintype I] (V : (I → JLab N) → T3) (a : I → FLab N) :
    app (fun _ => tr (LP (J.Itil K X))) V (lz Sum.inr a) = ∑' i : I → JLab N, (∏ r, xiT K X J (i r) (a r)) * V i := rfl

/-! ## The cubic vertex -/

theorem ret3 (h : Retained.Cubic K W0 X J) (a : Fin 3 → FLab N) :
    app (fun _ => tr (LP (J.Itil K X))) (phV K X W0) (lz Sum.inr a) = oV W0.toLocalTerms X a := by
  have ht : ∀ (i : Fin 3 → JLab N) n, Retained.cubicTerm K W0 X J a i n = ((∏ r, xiT K X J (i r) (a r)) * phV K X W0 i) n := fun i n => by
    rw [Fin.prod_univ_three]
    exact T3.coefProd_four _ _ _ _ n
  have hs : Sm fun i : Fin 3 → JLab N => (∏ r, xiT K X J (i r) (a r)) * phV K X W0 i := Sm.of_abs fun n => (h a n).1.congr fun i => congrArg abs (ht i n)
  rw [app_xi]
  exact T3.ext fun n => (tsum_of_sm (n := n) hs fun i => ht i n).symm.trans (h a n).2

/-! ## The quartic vertex -/

/-- Four labels as two pairs. -/
@[expose] def s4 {P : Type} (a : Fin 4 → P) : Fin 2 ⊕ Fin 2 → P := Sum.elim ![a 0, a 1] ![a 2, a 3]

theorem s4_bij {P : Type} : Function.Bijective (s4 (P := P)) :=
  ⟨fun a b h => funext fun r => by
    fin_cases r
    exacts [congrFun h (.inl 0), congrFun h (.inl 1), congrFun h (.inr 0), congrFun h (.inr 1)],
  fun z => ⟨![z (.inl 0), z (.inl 1), z (.inr 0), z (.inr 1)], funext fun r => by rcases r with r | r <;> fin_cases r <;> rfl⟩⟩

theorem prod_s4 (f : Fin 2 ⊕ Fin 2 → T3) : ∏ r, f r = f (.inl 0) * f (.inl 1) * (f (.inr 0) * f (.inr 1)) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]

theorem fl_two : Function.Injective fun p : FLab N × FLab N => (![Lib.Graphs.jl p.1, Lib.Graphs.jl p.2] : Fin 2 → JLab N) := fun _ _ h =>
  Prod.ext (fl_inj' (congrFun h 0)) (fl_inj' (congrFun h 1))

/-- The gapped line. -/
abbrev gJ (J : JointData N) : (Fin 2 → JLab N) → T3 := kf (TKer.jblock J.Go 0 0 0)

theorem gJ_ne {y : Fin 2 → JLab N} (h : gJ J y ≠ 0) : ∃ p : FLab N × FLab N, ![Lib.Graphs.jl p.1, Lib.Graphs.jl p.2] = y := by
  obtain ⟨p, q, e⟩ := kf_blk_ne h
  exact ⟨(p, q), e⟩

/-- A pairing of two cubic vertices. -/
theorem ret_pair (vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3)) (vg : Vx X (jointLinkSites K.b) (gJ J)) (a : Fin 4 → FLab N)
    (hs : ∀ n : Fin 3, Summable fun x => |Retained.pairTerm K W0 X J a x n|) :
    ∃ s : T3, HasSum (fun z : Fin 2 ⊕ Fin 2 → JLab N => (∏ r, xiT K X J (z r) (s4 a r)) * P4 (phV K X W0) (gJ J) z) s ∧
      ∀ n : Fin 3, ∑' x, Retained.pairTerm K W0 X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : (Fin 2 ⊕ Fin 2 → JLab N) × (Fin 2 → JLab N) => (∏ r, xiT K X J (q.1 r) (s4 a r)) *
      ((phV K X W0 ![q.2 0, q.1 (.inl 0), q.1 (.inl 1)] * phV K X W0 ![q.2 1, q.1 (.inr 0), q.1 (.inr 1)]) * gJ J q.2))
    (fun x : FLab N × FLab N × (Fin 4 → JLab N) => (s4 x.2.2, ![Lib.Graphs.jl x.1, Lib.Graphs.jl x.2.1])) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 := s4_bij.1 e1
      have e4 := fl_two (a₁ := (x.1, x.2.1)) (a₂ := (y.1, y.2.1)) e2
      exact Prod.ext (Prod.ext_iff.1 e4).1 (Prod.ext (Prod.ext_iff.1 e4).2 e3)) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
      obtain ⟨i, hi⟩ := s4_bij.2 q.1
      exact ⟨(p.1, p.2, i), Prod.ext hi hp⟩) (fun x n => by
      unfold Retained.pairTerm
      rw [T3.coefProd_eq_prod, Fin.prod_univ_seven]
      have k : ∀ A B C D E F G : T3, A * B * C * D * E * F * G = B * C * (F * G) * ((A * E) * D) := fun _ _ _ _ _ _ _ => by ring
      refine congrArg (fun y : T3 => y n) ((k _ _ _ _ _ _ _).trans ?_)
      rw [prod_s4]
      rfl) hs
  exact ⟨_, one_P4 (stJ K) vV vg h1, h2⟩

theorem ret4 (h : Retained.Quartic K W0 X J) (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0))
    (a : Fin 2 ⊕ Fin 2 → FLab N) :
    app (fun _ => tr (LP (J.Itil K X))) (F4r (phV K X W0) (phQ K X W0) (gJ J)) (lz Sum.inr a) = oQ W0.toLocalTerms X a := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  obtain ⟨b, rfl⟩ := s4_bij.2 a
  -- the quartic vertex
  have hq := fun n => h b n
  obtain ⟨q1, q2⟩ := emb_sum (F := fun z : Fin 2 ⊕ Fin 2 → JLab N => (∏ r, xiT K X J (z r) (s4 b r)) * phQ K X W0 z) s4 s4_bij.1 (fun z _ => s4_bij.2 z)
    (t := fun i n => Retained.quarticTerm K W0 X J b i n) (fun i n => by
      unfold Retained.quarticTerm
      rw [T3.coefProd_five, prod_s4]
      have k : ∀ A B C D E : T3, A * B * C * D * E = A * B * (C * D) * E := fun _ _ _ _ _ => by ring
      refine congrArg (fun y : T3 => y n) ((k _ _ _ _ _).trans (congrArg₂ (· * ·) rfl ?_))
      exact congrArg (phV K X W0) (funext fun r => by fin_cases r <;> rfl)) fun n => (hq n).1
  -- the pairings
  obtain ⟨s0, a0, b0⟩ := ret_pair vV vg (b ∘ Retained.groupings 0) fun n => (hq n).2.1 0
  obtain ⟨s1, a1, b1⟩ := ret_pair vV vg (b ∘ Retained.groupings 1) fun n => (hq n).2.1 1
  obtain ⟨s2, a2, b2⟩ := ret_pair vV vg (b ∘ Retained.groupings 2) fun n => (hq n).2.1 2
  have g0 : s4 (b ∘ Retained.groupings 0) = s4 b := funext fun r => by rcases r with r | r <;> fin_cases r <;> rfl
  have g1 : (fun r => s4 b (eX r)) = s4 (b ∘ Retained.groupings 1) := funext fun r => by rcases r with r | r <;> fin_cases r <;> rfl
  have g2 : (fun r => s4 b (eY r)) = s4 (b ∘ Retained.groupings 2) := funext fun r => by rcases r with r | r <;> fin_cases r <;> rfl
  rw [g0] at a0
  have tP := P4_vx (stJ K) vV vg
  have m : ∀ (e : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2) (c : Fin 4 → FLab N) (s : T3), (fun r => s4 b (e r)) = s4 c →
      HasSum (fun z : Fin 2 ⊕ Fin 2 → JLab N => (∏ r, xiT K X J (z r) (s4 c r)) * P4 (phV K X W0) (gJ J) z) s →
      HasSum (fun z : Fin 2 ⊕ Fin 2 → JLab N => (∏ r, xiT K X J (z r) (s4 b r)) * P4 (phV K X W0) (gJ J) fun r => z (e r)) s := fun e c s hc hs => by
    refine ((Equiv.arrowCongr e.symm (Equiv.refl (JLab N))).hasSum_iff.2 hs).congr_fun fun x => ?_
    show _ = (∏ r, xiT K X J (x (e r)) (s4 c r)) * P4 (phV K X W0) (gJ J) fun r => x (e r)
    rw [← hc]
    exact congrArg (· * _) (Equiv.prod_comp e fun r => xiT K X J (x r) (s4 b r)).symm
  have m1 := m eX _ _ g1 a1
  have m2 := m eY _ _ g2 a2
  have hT := q1.summable.hasSum.add ((a0.add (m1.add m2)).const_smul (-1 : ℝ))
  rw [app_xi]
  refine Eq.trans (tsum_congr fun z => ?_) (hT.tsum_eq.trans (T3.ext fun n => ?_))
  · unfold F4r
    rw [mul_add, mTs, mul_add, mul_add]
  · have := (hq n).2.2
    rw [q2 n, Fin.sum_univ_three, b0 n, b1 n, b2 n] at this
    have k : ∀ x y z w : ℝ, x + -1 * (y + (z + w)) = x - (y + z + w) := fun _ _ _ _ => by ring
    simp only [T3.add_apply, T3.smul_apply]
    refine (k _ _ _ _).trans (this.trans ?_)
    exact congrArg (fun c => phiVert W0.toLocalTerms X c n) (funext fun r => by fin_cases r <;> rfl)

end YMFlow.M3.Proofs.Ends
