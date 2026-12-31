module

public import YMFlow.M3.Proofs.Compare.Native
public import YMFlow.M3.Proofs.Compare.Flat

/-!
# l.compare: the graphs on the joint space as sums over configurations

The cubic graph and the ghost graph of (e.functional), and the terms of (e.var) with two vertices, are the sums `Two`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- The absolute convergence of `CG`. -/
abbrev SmC {ι : Type} (b : ℕ) (a : ι) (w : (ι → JSite) → ℝ) (P : (ι → JSlot N) → T3) : Prop :=
  Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0

/-- The weight `ψ(y - y')` of the cubic graph. -/
@[expose] def wC (b : ℕ) (ψ : (Dir → ℝ) → ℝ) (s : I6 → JSite) : ℝ :=
  ψ ((1 / 3 : ℝ) • ((jointSiteSites b).pos (s (.inl 0)) + (jointSiteSites b).pos (s (.inl 1)) + (jointSiteSites b).pos (s (.inl 2))) -
    (1 / 3 : ℝ) • ((jointSiteSites b).pos (s (.inr 0)) + (jointSiteSites b).pos (s (.inr 1)) + (jointSiteSites b).pos (s (.inr 2))))

/-- The weight `ψ(m_i - m_j)` of the ghost graph. -/
@[expose] def wL (b : ℕ) (ψ : (Dir → ℝ) → ℝ) (s : I6 → JSite) : ℝ :=
  ψ ((jointSiteSites b).pos (s (.inl 0)) - (jointSiteSites b).pos (s (.inr 0)))

/-- The weight one. -/
@[expose] def w1 {ι : Type} (_ : ι → JSite) : ℝ := 1

theorem V22_ne {V V' : (Fin 3 → JSlot N) → T3} {s : I6 → JSlot N} {P : T3} (h : V22 V V' s * P ≠ 0) :
    V (fun r => s (.inl r)) ≠ 0 ∧ V' (fun r => s (.inr r)) ≠ 0 :=
  ⟨fun e => h (by unfold V22; rw [e, zero_mul, zero_mul]), fun e => h (by unfold V22; rw [e, mul_zero, zero_mul])⟩

theorem sum_cfg {s : I6 → JSlot N} {u v : Fin 3 → JSlot N} (hu : (fun r => s (.inl r)) = u) (hv : (fun r => s (.inr r)) = v) :
    Sum.elim u v = s := by
  subst hu hv
  exact Sum.elim_comp_inl_inr s

/-- The sum over the labels of a family which is the summand of `CG` along an enumeration. -/
theorem conv_gen {ι J : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P : (ι → JSlot N) → T3} (e : J → ι → JSlot N)
    (he : Function.Injective e) (hc : ∀ j, sCellPt b (e j a).1 = 0)
    (hr : ∀ s : ι → JSlot N, sCellPt b (s a).1 = 0 → P s ≠ 0 → ∃ j, e j = s) (h : SmC b a w P) {g : J → T3}
    (hg : ∀ j, g j = w (fun r => (e j r).1) • P (e j)) : Sm g ∧ ∑' j, g j = CG b a w P := by
  rw [funext hg]
  exact ⟨sm_native e he hc h, (cg_native e he hc hr).symm⟩

section Cubic

variable {G₁ G₂ G₃ : TKer N JLink JLink}

/-- The summand of the cubic graph at a configuration. -/
theorem cub_at (i : JLab N) (l : Fin 5 → JLab N) :
    V22 (vP K X W0 2) (vP K X W0 2) (Sum.elim ![Lib.Graphs.sJ i, Lib.Graphs.sJ (l 0), Lib.Graphs.sJ (l 1)] ![Lib.Graphs.sJ (l 2), Lib.Graphs.sJ (l 3), Lib.Graphs.sJ (l 4)]) *
      L3 (sG G₁) (sG G₂) (sG G₃) (Sum.elim ![Lib.Graphs.sJ i, Lib.Graphs.sJ (l 0), Lib.Graphs.sJ (l 1)] ![Lib.Graphs.sJ (l 2), Lib.Graphs.sJ (l 3), Lib.Graphs.sJ (l 4)]) =
    T3.mk (jointPhiVert K W0 X ![i, l 0, l 1]) * T3.mk (jointPhiVert K W0 X ![l 2, l 3, l 4]) *
      (tl G₁.lab i (l 2) * tl G₂.lab (l 0) (l 3) * tl G₃.lab (l 1) (l 4)) :=
  congrArg₂ (· * ·) (congrArg₂ (· * ·) (vP2 K X W0 i (l 0) (l 1)) (vP2 K X W0 (l 2) (l 3) (l 4)))
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (lin_sG G₁ i (l 2)) (lin_sG G₂ (l 0) (l 3))) (lin_sG G₃ (l 1) (l 4)))

theorem cub_range (P : (I6 → JSlot N) → T3) (s : I6 → JSlot N) (hs : sCellPt K.b (s (.inl 0)).1 = 0)
    (h : V22 (vP K X W0 2) (vP K X W0 2) s * P s ≠ 0) :
    ∃ p, eCub (jointCell K.b) p = s := by
  obtain ⟨h1, h2⟩ := V22_ne h
  obtain ⟨a, b, c, e1⟩ := vP2_ne K X W0 h1
  obtain ⟨a', b', c', e2⟩ := vP2_ne K X W0 h2
  have e0 : s (.inl 0) = Lib.Graphs.sJ a := congrFun e1 0
  obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) a (by rw [e0] at hs; exact hs)
  exact ⟨(p, ![b, c, a', b', c']), sum_cfg e1 e2⟩

/-- The summand of the cubic graph. -/
theorem cub_summand (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) (p : (((Dir → Fin K.b) × Dir ⊕ Dir) × LieIdx N) × (Fin 5 → JLab N)) :
    (jointSpace K W0 X W1 H).cubicSummand ψ G₁.lab G₂.lab G₃.lab n p = (wC K.b ψ (fun r => (eCub (jointCell K.b) p r).1) •
      (V22 (vP K X W0 2) (vP K X W0 2) (eCub (jointCell K.b) p) * L3 (sG G₁) (sG G₂) (sG G₃) (eCub (jointCell K.b) p))) n := by
  have e : V22 (vP K X W0 2) (vP K X W0 2) (eCub (jointCell K.b) p) * L3 (sG G₁) (sG G₂) (sG G₃) (eCub (jointCell K.b) p) =
      T3.mk (jointPhiVert K W0 X ![jointCell K.b p.1, p.2 0, p.2 1]) * T3.mk (jointPhiVert K W0 X ![p.2 2, p.2 3, p.2 4]) *
        tl G₁.lab (jointCell K.b p.1) (p.2 2) * tl G₂.lab (p.2 0) (p.2 3) * tl G₃.lab (p.2 1) (p.2 4) := by
    refine (cub_at K X W0 (jointCell K.b p.1) p.2).trans ?_
    ring
  rw [e, T3.smul_ap]
  exact congrArg₂ (· * ·) rfl (T3.coefProd_five _ _ _ _ _ _)

/-- **The cubic graph** of (e.functional). -/
theorem cub_conv {ψ : (Dir → ℝ) → ℝ}
    (h : SmC K.b (.inl 0) (wC K.b ψ) fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG G₁) (sG G₂) (sG G₃) s) (n : Fin 3) :
    (jointSpace K W0 X W1 H).cubicGraph ψ G₁.lab G₂.lab G₃.lab n =
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b ψ) (sG G₁) (sG G₂) (sG G₃) n := by
  have hi := eCub_inj (N := N) (cell_inj (b := K.b))
  have hc : ∀ p, sCellPt K.b (eCub (N := N) (jointCell K.b) p (.inl 0)).1 = 0 := fun p => cell_pt p.1
  have e := cg_native (w := wC K.b ψ) (eCub (jointCell K.b)) hi hc (cub_range K X W0 (L3 (sG G₁) (sG G₂) (sG G₃)))
  refine (tsum_of_sm (sm_native (eCub (jointCell K.b)) hi hc h) (cub_summand K X W0 W1 H ψ n)).trans ?_
  exact (congrFun e n).symm

end Cubic

section Ghost

variable {G : TKer N JLink JLink} {N₁ N₂ : TKer N (Pt ℤ) JLink}

/-- The summand of the ghost graph at a configuration. -/
theorem gh_at (i j : JLab N) (φ : GLab N) (k : JLab N) (φ' : GLab N) (l : JLab N) :
    V22 (gV1 K.b X) (gV2 K.b X) (Sum.elim ![Lib.Graphs.sJ i, Lib.Graphs.sJ k, Lib.Graphs.sP φ'] ![Lib.Graphs.sJ j, Lib.Graphs.sP φ, Lib.Graphs.sJ l]) *
      L3 (sG G) (sN N₁).adj (sN N₂) (Sum.elim ![Lib.Graphs.sJ i, Lib.Graphs.sJ k, Lib.Graphs.sP φ'] ![Lib.Graphs.sJ j, Lib.Graphs.sP φ, Lib.Graphs.sJ l]) =
    T3.mk (fun n => jointDker K.b X ![i] n k.1 φ'.1 k.2 φ'.2) * T3.mk (fun n => jointDker K.b X ![j] n l.1 φ.1 l.2 φ.2) *
      (tl G.lab i j * tl N₁.lab φ k * tl N₂.lab φ' l) :=
  congrArg₂ (· * ·) (congrArg₂ (· * ·) (vD1 X K.b k φ' i) (vD1 X K.b l φ j))
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (lin_sG G i j) (lin_sNt N₁ φ k)) (lin_sN N₂ φ' l))

theorem gh_range (P : (I6 → JSlot N) → T3) (s : I6 → JSlot N) (hs : sCellPt K.b (s (.inl 0)).1 = 0)
    (h : V22 (gV1 K.b X) (gV2 K.b X) s * P s ≠ 0) : ∃ p, eGh (jointCell K.b) p = s := by
  obtain ⟨h1, h2⟩ := V22_ne h
  obtain ⟨i, k, φ', e1⟩ := gV1_ne X h1
  obtain ⟨j, φ, l, e2⟩ := gV2_ne X h2
  have e0 : s (.inl 0) = Lib.Graphs.sJ i := congrFun e1 0
  obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) i (by rw [e0] at hs; exact hs)
  exact ⟨(p, j, φ, k, φ', l), sum_cfg e1 e2⟩

theorem gc_range (P : (I6 → JSlot N) → T3) (s : I6 → JSlot N) (hs : sCellPt K.b (s (.inr 1)).1 = 0)
    (h : V22 (gV1 K.b X) (gV2 K.b X) s * P s ≠ 0) : ∃ p, eGc (jointGCell K.b) p = s := by
  obtain ⟨h1, h2⟩ := V22_ne h
  obtain ⟨i, k, φ', e1⟩ := gV1_ne X h1
  obtain ⟨j, φ, l, e2⟩ := gV2_ne X h2
  have e0 : s (.inr 1) = Lib.Graphs.sP φ := congrFun e2 1
  obtain ⟨p, rfl⟩ := gcell_surj (YMFlow.Lib.Misc.K_b_pos K) φ (by rw [e0] at hs; exact hs)
  exact ⟨((p, k), (i, j), φ', l), sum_cfg e1 e2⟩

/-- **The ghost graph** of (e.functional). -/
theorem gh_conv {ψ : (Dir → ℝ) → ℝ}
    (h : SmC K.b (.inl 0) (wL K.b ψ) fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN N₁).adj (sN N₂) s) (n : Fin 3) :
    (jointSpace K W0 X W1 H).ghostGraph ψ N₁.lab N₂.lab G.lab n =
      Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b ψ) (sG G) (sN N₁).adj (sN N₂) n := by
  have hi := eGh_inj (N := N) (cell_inj (b := K.b))
  have hc : ∀ p, sCellPt K.b (eGh (N := N) (jointCell K.b) p (.inl 0)).1 = 0 := fun p => cell_pt p.1
  obtain ⟨h1, h2⟩ := conv_gen (w := wL K.b ψ) (eGh (jointCell K.b)) hi hc (gh_range K X (L3 (sG G) (sN N₁).adj (sN N₂))) h
    (g := fun p => wL K.b ψ (fun r => (eGh (jointCell K.b) p r).1) • (V22 (gV1 K.b X) (gV2 K.b X) (eGh (jointCell K.b) p) *
      L3 (sG G) (sN N₁).adj (sN N₂) (eGh (jointCell K.b) p))) fun _ => rfl
  refine (tsum_of_sm h1 fun p => ?_).trans (congrFun h2 n)
  have e : V22 (gV1 K.b X) (gV2 K.b X) (eGh (jointCell K.b) p) * L3 (sG G) (sN N₁).adj (sN N₂) (eGh (jointCell K.b) p) =
      tl N₁.lab p.2.2.1 p.2.2.2.1 * T3.mk (fun n => jointDker K.b X ![jointCell K.b p.1] n p.2.2.2.1.1 p.2.2.2.2.1.1 p.2.2.2.1.2 p.2.2.2.2.1.2) *
        tl N₂.lab p.2.2.2.2.1 p.2.2.2.2.2 * T3.mk (fun n => jointDker K.b X ![p.2.1] n p.2.2.2.2.2.1 p.2.2.1.1 p.2.2.2.2.2.2 p.2.2.1.2) *
        tl G.lab (jointCell K.b p.1) p.2.1 := by
    refine (gh_at K X (jointCell K.b p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).trans ?_
    ring
  rw [e, T3.smul_ap]
  exact congrArg₂ (· * ·) rfl (T3.coefProd_five _ _ _ _ _ _)

end Ghost

end YMFlow.M3.Proofs.Compare
