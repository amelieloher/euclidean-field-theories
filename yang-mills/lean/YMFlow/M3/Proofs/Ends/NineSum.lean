module

public import YMFlow.M3.Proofs.Ends.Nine
public import YMFlow.Lib.Ward.RV4
public import YMFlow.Lib.Graphs.XQ1

/-!
# l.ends, helper: the sum over two nine-slot vertices (B:620-648)

`two_nine`: the sum of `D12` over the slots and the retained labels, with one retained label in the cell, is the sum `twoVertexSum` of l.twovertices
with the vertices `v9`; the weight contains the equality of the colours of the two copies of the slots.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {X : Lie N} {b : ℕ}

/-- The names of the slots: the retained labels, then twice the slots of the vertex. -/
@[expose] def m9 : Fin 9 → Fin 3 ⊕ Fin 3 := ![.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 0, .inl 1, .inl 2]

/-- The nine slots of a vertex with its retained labels. -/
@[expose] def c9 (h : Fin 3 ⊕ Fin 3 → JLab N) (r : Fin 9) : JSlot N := YMFlow.Lib.Graphs.sJ (h (m9 r))

/-- The colours of the two copies agree. -/
@[expose] def dc9 (c : Fin 9 → JSlot N) : ℝ := if (c 6).2 = (c 3).2 ∧ (c 7).2 = (c 4).2 ∧ (c 8).2 = (c 5).2 then 1 else 0

/-- The vertex on the joint sites. -/
@[expose] def w9 (V : (Fin 3 → JLab N) → T3) (L : (Fin 2 → JLab N) → T3) : (Fin 9 → JSlot N) → Fin 3 → ℝ :=
  extS (T := JSite) Sum.inl fun c => fun n => v9 V L c n

variable {V : (Fin 3 → JLab N) → T3} {L G : (Fin 2 → JLab N) → T3}

theorem c9_inj : Function.Injective (c9 (N := N)) := fun h h' e => by
  funext r
  have k : ∀ i : Fin 9, h (m9 i) = h' (m9 i) := fun i => YMFlow.Lib.Graphs.sJ_inj (congrFun e i)
  rcases r with r | r <;> fin_cases r
  exacts [k 3, k 4, k 5, k 0, k 1, k 2]

/-- The value of the vertex at such a configuration. -/
theorem w9_c9 (h : Fin 3 ⊕ Fin 3 → JLab N) : T3.mk (w9 V L (c9 h)) = dvx V (fun _ => L) h := by
  have e : w9 V L (c9 h) = fun n => v9 V L (fun r => h (m9 r)) n :=
    extS_apply (T := JSite) Sum.inl_injective (fun c => fun n => v9 V L c n) (fun r => (h (m9 r)).1) fun r => (h (m9 r)).2
  rw [e]
  refine T3.ext fun n => ?_
  show v9 V L (fun r => h (m9 r)) n = _
  refine congrFun (congrArg (fun y : T3 => fun n => y n) ?_) n
  unfold v9 dl9
  rw [if_pos ⟨rfl, rfl, rfl⟩, one_smul]
  unfold dvx
  rw [Fin.prod_univ_three]
  refine congrArg₂ (· * ·) (congrArg V ?_) rfl
  funext r; fin_cases r <;> rfl

/-- The vertex with the weight of the colours lives on these configurations. -/
theorem w9_supp {c : Fin 9 → JSlot N} (h : w9 V L c ≠ 0) (hc : dc9 c ≠ 0) : ∃ h, c9 h = c := by
  have q : ∃ s : Fin 9 → JLink, ∀ r, Sum.inl (s r) = (c r).1 := by
    by_contra q
    exact h (extS_off _ q)
  obtain ⟨s, hs⟩ := q
  have hcs : c = fun r => (Sum.inl (s r), (c r).2) := funext fun r => Prod.ext (hs r).symm rfl
  have e : w9 V L c = fun n => v9 V L (fun r => (s r, (c r).2)) n := by
    conv_lhs => rw [hcs]
    exact extS_apply (T := JSite) Sum.inl_injective (fun c => fun n => v9 V L c n) s fun r => (c r).2
  have hd : s 6 = s 3 ∧ s 7 = s 4 ∧ s 8 = s 5 := by
    by_contra q
    refine h ?_
    rw [e]
    have : v9 V L (fun r => (s r, (c r).2)) = 0 := by
      unfold v9 dl9
      rw [if_neg q, zero_smul]
    rw [this]; rfl
  have hk : (c 6).2 = (c 3).2 ∧ (c 7).2 = (c 4).2 ∧ (c 8).2 = (c 5).2 := by
    by_contra q
    exact hc (if_neg q)
  refine ⟨Sum.elim ![(s 3, (c 3).2), (s 4, (c 4).2), (s 5, (c 5).2)] ![(s 0, (c 0).2), (s 1, (c 1).2), (s 2, (c 2).2)], ?_⟩
  funext r
  have g : ∀ i, (Sum.inl (s i), (c i).2) = c i := fun i => Prod.ext (hs i) rfl
  fin_cases r
  · exact g 0
  · exact g 1
  · exact g 2
  · exact g 3
  · exact g 4
  · exact g 5
  · refine Eq.trans ?_ (g 6); rw [hd.1, hk.1]; rfl
  · refine Eq.trans ?_ (g 7); rw [hd.2.1, hk.2.1]; rfl
  · refine Eq.trans ?_ (g 8); rw [hd.2.2, hk.2.2]; rfl

theorem dc9_c9 (h : Fin 3 ⊕ Fin 3 → JLab N) : dc9 (c9 h) = 1 := if_pos ⟨rfl, rfl, rfl⟩

/-- The two configurations of nine slots. -/
@[expose] def cc9 (g : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLab N) : (Fin 9 → JSlot N) × (Fin 9 → JSlot N) :=
  (c9 fun r => g (eR (.inl r)), c9 fun r => g (eR (.inr r)))

theorem cc9_inj : Function.Injective (cc9 (N := N)) := fun g g' e => by
  funext r
  have h1 := c9_inj (show c9 (fun r => g (eR (.inl r))) = c9 fun r => g' (eR (.inl r)) from congrArg Prod.fst e)
  have h2 := c9_inj (show c9 (fun r => g (eR (.inr r))) = c9 fun r => g' (eR (.inr r)) from congrArg Prod.snd e)
  obtain ⟨r, rfl⟩ := eR.surjective r
  rcases r with r | r
  exacts [congrFun h1 r, congrFun h2 r]

/-- **The sum over two nine-slot vertices.** `ret` is the set of the retained labels, where the kernel and the lines are prescribed. -/
theorem two_nine {Lk : TKer N JSite JSite} {W : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLink) → ℝ}
    {w : (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} (ret : JLab N → Prop) (hX : ∀ i a, ¬ret a → L ![i, a] = 0)
    (hL : ∀ p q, ret p → ret q → T3.mk (fun m => Lk.lab m (YMFlow.Lib.Graphs.sJ p) (YMFlow.Lib.Graphs.sJ q)) = G ![p, q])
    (hw : ∀ g, w (cc9 g).1 (cc9 g).2 = W fun r => (g r).1) (hw0 : ∀ c₁ c₂, w c₁ c₂ ≠ 0 → dc9 c₁ ≠ 0 ∧ dc9 c₂ ≠ 0)
    (hs : Sc (jCellPt b) (.inr (.inl 0)) (D12 L V G W)) (n : Fin 3) :
    twoVertexSum (k₁ := 6) (k₂ := 6) b (w9 V L) (w9 V L) (fun _ => Lk) w n = (cs (jCellPt b) (.inr (.inl 0)) (D12 L V G W)) n := by
  let f := twoVertexSummand (k₁ := 6) (k₂ := 6) b (w9 V L) (w9 V L) (fun _ => Lk) w n
  let κ : {g : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLab N // jCellPt b (g (.inr (.inl 0))).1 = 0} → (Fin 9 → JSlot N) × (Fin 9 → JSlot N) := fun g => cc9 g.1
  have hκ : Function.Injective κ := fun g g' e => Subtype.ext (cc9_inj e)
  have fe : ∀ p, f p = if sCellPt b (p.1 0).1 = 0 then (w p.1 p.2 • (T3.mk (w9 V L p.1) * T3.mk (w9 V L p.2) *
      T3.mk (fun m => Lk.lab m (p.1 0) (p.2 0)) * T3.mk (fun m => Lk.lab m (p.1 1) (p.2 1)) * T3.mk fun m => Lk.lab m (p.1 2) (p.2 2))) n else 0 := fun p => by
    show (if _ then _ else _) = _
    refine if_congr Iff.rfl ?_ rfl
    rw [T3.smul_apply, T3.coefProd_eq_prod, Fin.prod_univ_five]
    rfl
  have hr : Function.support f ⊆ Set.range κ := fun p hp => by
    rw [Function.mem_support, fe] at hp
    split_ifs at hp with h0
    swap
    · exact absurd rfl hp
    have hne : w p.1 p.2 • (T3.mk (w9 V L p.1) * T3.mk (w9 V L p.2) *
      T3.mk (fun m => Lk.lab m (p.1 0) (p.2 0)) * T3.mk (fun m => Lk.lab m (p.1 1) (p.2 1)) * T3.mk fun m => Lk.lab m (p.1 2) (p.2 2)) ≠ 0 :=
      fun q => hp (by rw [q]; rfl)
    have w1 : w p.1 p.2 ≠ 0 := fun q => hne (by rw [q, zero_smul])
    have v1 : w9 V L p.1 ≠ 0 := fun q => hne (by
      rw [q, show T3.mk (0 : Fin 3 → ℝ) = 0 from rfl]; simp only [zero_mul, smul_zero])
    have v2 : w9 V L p.2 ≠ 0 := fun q => hne (by
      rw [q, show T3.mk (0 : Fin 3 → ℝ) = 0 from rfl]; simp only [zero_mul, mul_zero, smul_zero])
    obtain ⟨d1, d2⟩ := hw0 _ _ w1
    obtain ⟨h₁, e₁⟩ := w9_supp v1 d1
    obtain ⟨h₂, e₂⟩ := w9_supp v2 d2
    let g : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLab N := fun r => Sum.elim h₁ h₂ (eR.symm r)
    have g1 : (fun r => g (eR (.inl r))) = h₁ := funext fun r => by show Sum.elim h₁ h₂ (eR.symm (eR (.inl r))) = _; rw [Equiv.symm_apply_apply]; rfl
    have g2 : (fun r => g (eR (.inr r))) = h₂ := funext fun r => by show Sum.elim h₁ h₂ (eR.symm (eR (.inr r))) = _; rw [Equiv.symm_apply_apply]; rfl
    have ge : cc9 g = p := by
      unfold cc9
      rw [g1, g2, e₁, e₂]
    refine ⟨⟨g, ?_⟩, ge⟩
    have : sCellPt b ((cc9 g).1 0).1 = 0 := by rw [ge]; exact h0
    exact this
  have e1 : twoVertexSum (k₁ := 6) (k₂ := 6) b (w9 V L) (w9 V L) (fun _ => Lk) w n = ∑' g, f (κ g) := (hκ.tsum_eq hr).symm
  rw [e1, cs_eq, T3.tsum_apply (Sm.summable hs)]
  refine tsum_congr fun g => ?_
  rw [fe]
  have h0 : sCellPt b ((κ g).1 0).1 = 0 := g.2
  rw [if_pos h0]
  refine congrFun (congrArg (fun y : T3 => fun n => y n) ?_) n
  show w (cc9 g.1).1 (cc9 g.1).2 • _ = _
  rw [hw, D12_eq, smT, ← w9_c9, ← w9_c9]
  by_cases q : ∀ r, ret (g.1 (.inr r))
  · rw [L3_eq]
    refine congrArg _ ?_
    show _ = _ * (G ![g.1 (.inr (.inl 0)), g.1 (.inr (.inr 0))] * G ![g.1 (.inr (.inl 1)), g.1 (.inr (.inr 1))] * G ![g.1 (.inr (.inl 2)), g.1 (.inr (.inr 2))])
    rw [← hL _ _ (q (.inl 0)) (q (.inr 0)), ← hL _ _ (q (.inl 1)) (q (.inr 1)), ← hL _ _ (q (.inl 2)) (q (.inr 2)), ← mul_assoc, ← mul_assoc]
    rfl
  · obtain ⟨r, hr⟩ := not_forall.1 q
    have z : T3.mk (w9 V L (cc9 g.1).1) * T3.mk (w9 V L (cc9 g.1).2) = 0 := by
      show T3.mk (w9 V L (c9 _)) * T3.mk (w9 V L (c9 _)) = 0
      rw [w9_c9, w9_c9]
      unfold dvx
      rcases r with r | r
      · rw [Finset.prod_eq_zero (Finset.mem_univ r) (hX _ _ hr : L ![g.1 (eR (.inl (.inl r))), g.1 (eR (.inl (.inr r)))] = 0)]
        ring
      · rw [Finset.prod_eq_zero (f := fun r : Fin 3 => L ![g.1 (eR (.inr (.inl r))), g.1 (eR (.inr (.inr r)))]) (Finset.mem_univ r) (hX _ _ hr)]
        ring
    have z' : T3.mk (w9 V L (c9 fun r => g.1 (eR (.inl r)))) * T3.mk (w9 V L (c9 fun r => g.1 (eR (.inr r)))) = 0 := z
    show W _ • (T3.mk (w9 V L (cc9 g.1).1) * T3.mk (w9 V L (cc9 g.1).2) * _ * _ * _) = _
    rw [z, z']
    simp only [zero_mul]

end YMFlow.M3.Proofs.Ends
