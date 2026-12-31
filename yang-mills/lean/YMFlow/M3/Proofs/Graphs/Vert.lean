module

public import YMFlow.Lib.Ward.RV6
public import YMFlow.M3.Proofs.Graphs.Bound

/-!
# x.graphs, stage 5b: the vertices on the fine lattice

`vPhi`, `vW`, `vH`, `vD1`, `vD2`: the derivatives of `Φ`, of `W_{∞,1}`, of `-log 𝔥` and of `𝒟` (with the columns of `bℤ⁴` set to zero) at
the labels of the fine lattice, as elements of `T3`, and their bounds `FB` from a root label.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

variable {N : ℕ} {ε c c₁ : ℝ} {Cj Cj₁ : ℕ → ℝ}

/-- The position of a field label. -/
def lF (i : FLab N) : Dir → ℝ := midpt i.1
/-- The position of a gauge label. -/
def lG (φ : GLab N) : Dir → ℝ := ptR φ.1
/-- The distance of two field labels. -/
def dF (i j : FLab N) : ℝ := enorm4 (lF i - lF j)
/-- The distance of a gauge label and a field label. -/
def dG (φ : GLab N) (i : FLab N) : ℝ := enorm4 (lG φ - lF i)
/-- The distance of a field label to the origin. -/
def rF (i : FLab N) : ℝ := enorm4 (lF i)
/-- The distance of a gauge label to the origin. -/
def rG (φ : GLab N) : ℝ := enorm4 (lG φ)

theorem dF0 (i j : FLab N) : 0 ≤ dF i j := Lib.Misc.enorm4_nonneg _
theorem dG0 (φ : GLab N) (i : FLab N) : 0 ≤ dG φ i := Lib.Misc.enorm4_nonneg _
theorem rF0 (i : FLab N) : 0 ≤ rF i := Lib.Misc.enorm4_nonneg _
theorem rG0 (φ : GLab N) : 0 ≤ rG φ := Lib.Misc.enorm4_nonneg _

theorem dF_symm (i j : FLab N) : dF i j = dF j i := by
  unfold dF; rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]

theorem tri (x y z : Dir → ℝ) : enorm4 (x - z) ≤ enorm4 (x - y) + enorm4 (y - z) := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem dF_tri (i j k : FLab N) : dF i k ≤ dF i j + dF j k := tri _ _ _
theorem dG_tri (φ : GLab N) (j k : FLab N) : dG φ k ≤ dG φ j + dF j k := tri _ _ _

theorem dFG_tri (i : FLab N) (φ : GLab N) (k : FLab N) : dF i k ≤ dG φ i + dG φ k := by
  have h := tri (lF i) (lG φ) (lF k)
  have e : enorm4 (lF i - lG φ) = enorm4 (lG φ - lF i) := by rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
  rw [e] at h
  exact h

theorem rF_le (i j : FLab N) : rF i ≤ rF j + dF i j := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (lF j) (lF i - lF j)
  rwa [add_sub_cancel] at this

theorem rG_le (φ : GLab N) (j : FLab N) : rG φ ≤ rF j + dG φ j := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (lF j) (lG φ - lF j)
  rwa [add_sub_cancel] at this

theorem su_F : SU fun (i : FLab N) (j : FLab N) => dF j i := (su_lab sok_link finCell_link).reindex lF
theorem su_G : SU fun (i : FLab N) (φ : GLab N) => dG φ i := (su_lab sok_pt finCell_pt).reindex lF

/-! ## The bounds of the vertices -/

theorem vd_of_vok {X : Lie N} {m : ℕ} {V : (Fin m → FLab N) → T3} (h : VOk X linkSites fun _ : Unit => V) : VD lF V := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h.dec_unif sok_link finCell_link
  exact ⟨κ, hκ, C, hC, k, fun is r₀ r => h () (fun r => (is r).1) (fun r => (is r).2) r₀ r⟩

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)

/-- The derivatives of `Φ`. -/
def vPhi (d : ℕ) (is : Fin d → FLab N) : T3 := T3.mk (finePhiVert K W0 X is)

/-- The derivatives of `W_{∞,1}`. -/
def vW (d : ℕ) (is : Fin d → FLab N) : T3 := tT (PhL W1 (fineX K.b X) (List.ofFn is))

/-- The derivatives of `-log 𝔥`. -/
def vH (d : ℕ) (is : Fin d → FLab N) : T3 :=
  tT (PhG (fun e t (A : Link ℤ → Lie N) => hL H (fineX K.b X) e t (A e)) (List.ofFn is))

theorem vd_phi (l : ℕ) : VD lF (vPhi K W0 X (l + 1)) := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := fine_dec K W0 X l
  exact ⟨κ, hκ, C, hC, k, h⟩

theorem vd_W (l : ℕ) : VD lF (vW K W1 X (l + 1)) := vd_of_vok (vok_PhL W1 (fineX K.b X) l)

theorem vd_H (l : ℕ) : VD lF (vH K H X (l + 1)) := vd_of_vok ((frg_haar H (fineX K.b X)).vok sok_link l)

/-- The vertices of `𝒲 = W_{∞,1} - log 𝔥`. -/
theorem vW_add (l : ℕ) (is : Fin (l + 1) → FLab N) :
    T3.mk (calWVert W1 H (fineX K.b X) is) = vW K W1 X (l + 1) is + vH K H X (l + 1) is := by
  have hF := frg_haar H (fineX K.b X)
  have hl : List.ofFn is ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; omega
  have c2 : ContDiffAt ℝ 2 (PhG (fun e t (A : Link ℤ → Lie N) => hL H (fineX K.b X) e t (A e)) (List.ofFn is)) 0 := by
    rw [List.ofFn_succ]; exact hF.cd _ _
  unfold vW vH
  rw [← tT_add (contDiff_PhL W1 (fineX K.b X) l is 2).contDiffAt c2]
  refine tT_congr (hF.ev_lt.mono fun t ht => ?_)
  refine congrArg₂ (· + ·) (PhL_ofFn W1 (fineX K.b X) is t).symm ?_
  rw [← (hF.dD_total ht (List.ofFn is)).2 hl, List.map_ofFn]
  exact (YMFlow.Lib.Taylor.dD_ofFn_dirDeriv _ _ _ _).symm

/-! ## The derivatives of `𝒟` -/

/-- The links and the points as sites. -/
def lpSites : SiteData (Link ℤ ⊕ Pt ℤ) where
  pos := Sum.elim linkSites.pos ptSites.pos
  shift u := Sum.map (linkSites.shift u) (ptSites.shift u)
  inv := Sum.map linkSites.inv ptSites.inv
  invSign := Sum.elim linkSites.invSign ptSites.invSign
  perm π := Sum.map (linkSites.perm π) (ptSites.perm π)
  refl k := Sum.map (linkSites.refl k) (ptSites.refl k)
  reflSign k := Sum.elim (linkSites.reflSign k) (ptSites.reflSign k)

theorem sok_lp : SOk lpSites where
  neg u s := by
    cases s with
    | inl e => exact congrArg Sum.inl (sok_link.neg u e)
    | inr x => exact congrArg Sum.inr (sok_pt.neg u x)
  pos u s := by
    cases s with
    | inl e => exact sok_link.pos u e
    | inr x => exact sok_pt.pos u x

theorem finCell_lp : FinCell lpSites := by
  obtain ⟨E, hE⟩ := finCell_link
  obtain ⟨E', hE'⟩ := finCell_pt
  refine ⟨E.disjSum E', fun s => ?_⟩
  cases s with
  | inl e => obtain ⟨u, e', he, h⟩ := hE e; exact ⟨u, .inl e', Finset.inl_mem_disjSum.2 he, congrArg Sum.inl h⟩
  | inr x => obtain ⟨u, e', he, h⟩ := hE' x; exact ⟨u, .inr e', Finset.inr_mem_disjSum.2 he, congrArg Sum.inr h⟩

/-- The derivative of `𝒟` in the field label `i`, from the internal functions. -/
def vD1 (i k : FLab N) (φ : GLab N) : T3 := if InCoarseZ K.b φ.1 then 0 else T3.mk ((Dker (fineX K.b X) ![i]).entFG k φ)

/-- The second derivative of `𝒟`, from the internal functions. -/
def vD2 (i j k : FLab N) (φ : GLab N) : T3 := if InCoarseZ K.b φ.1 then 0 else T3.mk ((Dker (fineX K.b X) ![i, j]).entFG k φ)

theorem vd_D (l : ℕ) : VD (fun p : (Link ℤ ⊕ Pt ℤ) × LieIdx N => lpSites.pos p.1) fun cfg : Fin (l + 2) → (Link ℤ ⊕ Pt ℤ) × LieIdx N =>
    dSlots (fun k φ (is : Fin l → FLab N) => T3.mk ((Dker (fineX K.b X) is).entFG k φ)) cfg := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := (vok_DVert (N := N) (fineX K.b X) l (dS := lpSites) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl).dec_unif sok_lp finCell_lp
  exact ⟨κ, hκ, C, hC, k, fun is r₀ r => h () (fun r => (is r).1) (fun r => (is r).2) r₀ r⟩

theorem fb_D1 : FB (fun x : FLab N × FLab N × GLab N => dF x.2.1 x.1 + dG x.2.2 x.1) (fun x => rF x.1)
    fun x => vD1 K X x.1 x.2.1 x.2.2 := by
  have h := ((vd_D (N := N) K X 1).fb 2).comp fun x : FLab N × FLab N × GLab N =>
    Fin.cons (.inl x.2.1.1, x.2.1.2) (Fin.cons (.inr x.2.2.1, x.2.2.2) fun r : Fin 1 => (.inl ((![x.1] : Fin 1 → FLab N) r).1, (![x.1] r).2))
  simp only [dSlots_cons] at h
  refine (h.weak (fun _ => Lib.Misc.enorm4_nonneg _) (fun x => ?_) fun x => le_of_eq rfl).of_le fun x => ?_
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact add_le_add (le_of_eq rfl) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Lib.Misc.enorm4_nonneg _))
  · unfold vD1
    split_ifs
    · rw [n3_zero]; exact n3_nonneg _
    · exact le_rfl

theorem fb_D2 : FB (fun x : (FLab N × FLab N) × FLab N × GLab N => dF x.2.1 x.1.1 + dG x.2.2 x.1.1 + dF x.1.2 x.1.1)
    (fun x => rF x.1.1) fun x => vD2 K X x.1.1 x.1.2 x.2.1 x.2.2 := by
  have h := ((vd_D (N := N) K X 2).fb 2).comp fun x : (FLab N × FLab N) × FLab N × GLab N =>
    Fin.cons (.inl x.2.1.1, x.2.1.2) (Fin.cons (.inr x.2.2.1, x.2.2.2)
      fun r : Fin 2 => (.inl ((![x.1.1, x.1.2] : Fin 2 → FLab N) r).1, (![x.1.1, x.1.2] r).2))
  simp only [dSlots_cons] at h
  refine (h.weak (fun _ => Lib.Misc.enorm4_nonneg _) (fun x => ?_) fun x => le_of_eq rfl).of_le fun x => ?_
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, add_assoc]
    exact add_le_add (le_of_eq rfl) (add_le_add (le_of_eq rfl) (le_add_of_nonneg_left (Lib.Misc.enorm4_nonneg _)))
  · unfold vD2
    split_ifs
    · rw [n3_zero]; exact n3_nonneg _
    · exact le_rfl

/-! ## The vertices of low order from a root -/

variable {V : (d : ℕ) → (Fin d → FLab N) → T3}

theorem fb_one (h : VD lF (V 1)) : FB (fun _ : FLab N => 0) rF fun i => V 1 ![i] :=
  ((h.fb 0).comp fun i => ![i]).weak (fun _ => Lib.Misc.enorm4_nonneg _) (fun _ => Finset.sum_nonneg fun _ _ => Lib.Misc.enorm4_nonneg _) fun _ => le_rfl

theorem fb_two (h : VD lF (V 2)) : FB (fun x : FLab N × FLab N => dF x.2 x.1) (fun x => rF x.1) fun x => V 2 ![x.1, x.2] :=
  ((h.fb 0).comp fun x : FLab N × FLab N => ![x.1, x.2]).weak (fun _ => Lib.Misc.enorm4_nonneg _)
    (fun _ => by rw [Fin.sum_univ_two]; exact le_add_of_nonneg_left (Lib.Misc.enorm4_nonneg _)) fun _ => le_rfl

theorem fb_three (h : VD lF (V 3)) : FB (fun x : FLab N × FLab N × FLab N => dF x.2.1 x.1 + dF x.2.2 x.1) (fun x => rF x.1)
    fun x => V 3 ![x.1, x.2.1, x.2.2] :=
  ((h.fb 0).comp fun x : FLab N × FLab N × FLab N => ![x.1, x.2.1, x.2.2]).weak (fun _ => Lib.Misc.enorm4_nonneg _)
    (fun _ => by rw [Fin.sum_univ_three, add_assoc]; exact le_add_of_nonneg_left (Lib.Misc.enorm4_nonneg _)) fun _ => le_rfl

theorem fb_four (h : VD lF (V 4)) : FB (fun x : FLab N × FLab N × FLab N × FLab N => dF x.2.1 x.1 + dF x.2.2.1 x.1 + dF x.2.2.2 x.1)
    (fun x => rF x.1) fun x => V 4 ![x.1, x.2.1, x.2.2.1, x.2.2.2] :=
  ((h.fb 0).comp fun x : FLab N × FLab N × FLab N × FLab N => ![x.1, x.2.1, x.2.2.1, x.2.2.2]).weak (fun _ => Lib.Misc.enorm4_nonneg _)
    (fun _ => by rw [Fin.sum_univ_four, add_assoc, add_assoc, add_assoc]; exact le_add_of_nonneg_left (Lib.Misc.enorm4_nonneg _)) fun _ => le_rfl

end YMFlow.M3.Proofs.Graphs
