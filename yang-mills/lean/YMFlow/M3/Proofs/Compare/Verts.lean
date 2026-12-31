module

public import YMFlow.M3.Proofs.Compare.Two
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.FinRange

/-!
# l.compare: the vertices of the two-loop functional on the joint sites, and the cells

The vertices `Φ‴`, `Φ⁗`, `𝒲''`, `𝒟_i`, `𝒟_{ij}` as functions of slots with values in the power series, their symmetry,
and the comparison of sums over the labels of a cell with the sums `CG` over configurations (`cg_native`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## The cells -/

section Cells

variable {b : ℕ}

theorem cell_pt (c : ((Dir → Fin b) × Dir ⊕ Dir) × LieIdx N) : sCellPt b (.inl (jointCell b c).1) = 0 := by
  rcases c with ⟨p | i, α⟩
  · funext k
    exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (p.1 k).2)
  · rfl

theorem gcell_pt (c : (Dir → Fin b) × LieIdx N) : sCellPt b (.inr (jointGCell b c).1) = 0 := by
  funext k
  exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (c.1 k).2)

private theorem pt_of_ediv (hb : 0 < b) {x : Pt ℤ} (h : ∀ k, x k / (b : ℤ) = 0) : ∃ p : Dir → Fin b, (fun k => ((p k : ℕ) : ℤ)) = x := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 : ∀ k, 0 ≤ x k ∧ x k < b := fun k => by
    have e := Int.emod_add_mul_ediv (x k) b
    rw [h k, mul_zero, add_zero] at e
    rw [← e]
    exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩
  refine ⟨fun k => ⟨(x k).toNat, by have := h1 k; omega⟩, funext fun k => ?_⟩
  exact Int.toNat_of_nonneg (h1 k).1

theorem cell_surj (hb : 0 < b) (i : JLab N) (h : sCellPt b (.inl i.1) = 0) : ∃ c, jointCell b c = i := by
  rcases i with ⟨⟨x, k⟩ | ⟨x, k⟩, α⟩
  · obtain ⟨p, hp⟩ := pt_of_ediv (x := x) hb fun k => congrFun h k
    exact ⟨(.inl (p, k), α), by rw [← hp]; rfl⟩
  · have hx : x = 0 := h
    subst hx
    exact ⟨(.inr k, α), rfl⟩

theorem gcell_surj (hb : 0 < b) (φ : GLab N) (h : sCellPt b (.inr φ.1) = 0) : ∃ c, jointGCell b c = φ := by
  obtain ⟨p, hp⟩ := pt_of_ediv hb fun k => congrFun h k
  exact ⟨(p, φ.2), by rw [← Prod.mk.eta (p := φ), ← hp]; rfl⟩

private theorem natCast_fin_inj {p q : Dir → Fin b} (h : (fun k => ((p k : ℕ) : ℤ)) = fun k => ((q k : ℕ) : ℤ)) : p = q :=
  funext fun k => Fin.ext (Int.natCast_inj.1 (congrFun h k))

theorem cell_inj : Function.Injective (jointCell (N := N) b) := by
  rintro ⟨⟨p, i⟩ | i, α⟩ ⟨⟨q, j⟩ | j, β⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl_injective h1)
    have h5 : p = q := natCast_fin_inj h3
    have h6 : i = j := h4
    rw [h5, h6, h2]
  · exact absurd (Prod.mk.inj h).1 Sum.inl_ne_inr
  · exact absurd (Prod.mk.inj h).1 Sum.inr_ne_inl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [(Prod.mk.inj (Sum.inr_injective h1)).2, h2]

theorem gcell_inj : Function.Injective (jointGCell (N := N) b) := by
  rintro ⟨p, α⟩ ⟨q, β⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h5 : p = q := natCast_fin_inj h1
  have h6 : α = β := h2
  rw [h5, h6]

end Cells

/-- A sum over labels is a sum over configurations: `e` enumerates the configurations with the slot `a` in the cell at
which `w P` does not vanish. -/
theorem cg_native {ι J : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P : (ι → JSlot N) → T3} (e : J → ι → JSlot N)
    (he : Function.Injective e) (hc : ∀ j, sCellPt b (e j a).1 = 0)
    (hr : ∀ s : ι → JSlot N, sCellPt b (s a).1 = 0 → P s ≠ 0 → ∃ j, e j = s) :
    CG b a w P = ∑' j, w (fun r => (e j r).1) • P (e j) := by
  have h : Function.support (fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0) ⊆ Set.range e := by
    intro s hs
    by_cases h1 : sCellPt b (s a).1 = 0
    · refine hr s h1 fun h2 => hs ?_
      show (if _ then _ else _) = _
      rw [if_pos h1, h2, smul_zero]
    · exact absurd (if_neg h1) hs
  refine (he.tsum_eq h).symm.trans (tsum_congr fun j => if_pos (hc j))

/-- The summability over the labels. -/
theorem sm_native {ι J : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P : (ι → JSlot N) → T3} (e : J → ι → JSlot N)
    (he : Function.Injective e) (hc : ∀ j, sCellPt b (e j a).1 = 0)
    (h : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0) :
    Sm fun j => w (fun r => (e j r).1) • P (e j) :=
  Eq.mp (congrArg Sm (funext fun j => if_pos (hc j))) (h.comp_inj he)

/-! ## The vertices -/

section Verts

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁)
  (H : HaarChart N)

/-- The derivatives of `Φ`, zero at the points. -/
@[expose] def vP (m : ℕ) (c : Fin (m + 1) → JSlot N) : T3 := T3.mk (extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := m + 1)) c)

/-- The derivatives of `𝒲`, zero at the points. -/
@[expose] def vW (m : ℕ) (c : Fin (m + 1) → JSlot N) : T3 := T3.mk (extS (T := JSite) Sum.inl (jointWVert K W1 H X (l := m + 1)) c)

/-- The derivatives of `𝒟`: the slots are the value link, the gauge point, the links of the derivatives. -/
@[expose] def vD (b : ℕ) (X : Lie N) (l : ℕ) (c : Fin (l + 2) → JSlot N) : T3 := T3.mk (jointDVert b X (l := l) c)

theorem vok_vP (m : ℕ) : VOk X (jointSiteSites K.b) fun _ : Unit => vP K X W0 m :=
  (vok_jointPhiVert K X W0 m).ofLinks X (YMFlow.Lib.Misc.K_b_pos K)

theorem vok_vW (m : ℕ) : VOk X (jointSiteSites K.b) fun _ : Unit => vW K X W1 H m :=
  (vok_jointWVert X H K W1 m).ofLinks X (YMFlow.Lib.Misc.K_b_pos K)

theorem vok_vD (l : ℕ) : VOk X (jointSiteSites K.b) fun _ : Unit => vD (N := N) K.b X l :=
  vok_jointDVert (YMFlow.Lib.Misc.K_b_pos K) X l

theorem vP_links (m : ℕ) (i : Fin (m + 1) → JLab N) : vP K X W0 m (fun r => (.inl (i r).1, (i r).2)) = T3.mk (jointPhiVert K W0 X i) :=
  congrArg T3.mk (extS_apply Sum.inl_injective _ (fun r => (i r).1) fun r => (i r).2)

theorem vW_links (m : ℕ) (i : Fin (m + 1) → JLab N) : vW K X W1 H m (fun r => (.inl (i r).1, (i r).2)) = T3.mk (jointWVert K W1 H X i) :=
  congrArg T3.mk (extS_apply Sum.inl_injective _ (fun r => (i r).1) fun r => (i r).2)

theorem vP_ne {m : ℕ} {c : Fin (m + 1) → JSlot N} (h : vP K X W0 m c ≠ 0) : ∃ i : Fin (m + 1) → JLab N, c = fun r => (.inl (i r).1, (i r).2) := by
  by_contra hc
  refine h (congrArg T3.mk (extS_off _ fun ⟨s, hs⟩ => hc ⟨fun r => (s r, (c r).2), funext fun r => ?_⟩))
  exact Prod.ext (hs r).symm rfl

theorem vW_ne {m : ℕ} {c : Fin (m + 1) → JSlot N} (h : vW K X W1 H m c ≠ 0) : ∃ i : Fin (m + 1) → JLab N, c = fun r => (.inl (i r).1, (i r).2) := by
  by_contra hc
  refine h (congrArg T3.mk (extS_off _ fun ⟨s, hs⟩ => hc ⟨fun r => (s r, (c r).2), funext fun r => ?_⟩))
  exact Prod.ext (hs r).symm rfl

/-- The order of the derivatives of `Φ` does not matter. -/
theorem jointPhiVert_perm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1) → JLab N) :
    T3.mk (jointPhiVert K W0 X fun r => i (σ r)) = T3.mk (jointPhiVert K W0 X i) := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  have hp : (List.ofFn fun r => i (σ r)).Perm (List.ofFn i) := Equiv.Perm.ofFn_comp_perm σ i
  have hF := frg_cp K X hτ hfl
  refine T3.ext fun n => ?_
  refine YMFlow.Lib.Misc.taylorCoeff_congr (hF.ev_lt.mono fun t ht => ?_) n
  have h1 := phi_joint_fl K X W0 hτ hfl ht (fun r => i (σ r))
  have h2 := phi_joint_fl K X W0 hτ hfl ht i
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e1 : PhG (cpT0 K X) (List.ofFn fun r => i (σ r)) t = PhG (cpT0 K X) (List.ofFn i) t :=
    tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (hF.smL_term p ht _ _)
  have e2 : emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn fun r => i (σ r)) t = emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn i) t := by
    unfold emb
    have ha : AllL (List.ofFn fun r => i (σ r)) ↔ AllL (List.ofFn i) := by
      unfold AllL
      exact ⟨fun h x hx => h x (hp.mem_iff.2 hx), fun h x hx => h x (hp.mem_iff.1 hx)⟩
    by_cases h : AllL (List.ofFn i)
    · rw [if_pos h, if_pos (ha.2 h)]
      exact PhL_perm _ _ (hp.map _) t
    · rw [if_neg h, if_neg fun h' => h (ha.1 h')]
  rw [e1, e2]

theorem vP_perm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1) → JSlot N) : vP K X W0 m (fun r => c (σ r)) = vP K X W0 m c := by
  by_cases h : ∃ i : Fin (m + 1) → JLab N, c = fun r => (.inl (i r).1, (i r).2)
  · obtain ⟨i, rfl⟩ := h
    exact (vP_links K X W0 m fun r => i (σ r)).trans ((jointPhiVert_perm K X W0 m σ i).trans (vP_links K X W0 m i).symm)
  · rw [not_not.1 fun h' => h (vP_ne K X W0 h')]
    refine not_not.1 fun h' => h ?_
    obtain ⟨i, hi⟩ := vP_ne K X W0 h'
    refine ⟨fun r => i (σ.symm r), funext fun r => ?_⟩
    have := congrFun hi (σ.symm r)
    simpa using this

end Verts

end YMFlow.M3.Proofs.Compare
