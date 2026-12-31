module

public import YMFlow.M3.Proofs.Compare.Verts
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Graphs.XQ1

/-!
# l.compare: the sums of the two-loop functional as sums over configurations

The graphs of (e.functional) and of (e.var) on the joint space, native sums over labels, are the coefficients of the
sums `CG`, `Two` over the configurations of the slots.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The lines. -/
@[expose] def sG (G : TKer N JLink JLink) : TKer N JSite JSite := sblk G 0 0
/-- The line of the ghost from a point to a link. -/
@[expose] def sN (Nk : TKer N (Pt ℤ) JLink) : TKer N JSite JSite := sblk 0 0 Nk

theorem lin_sG (G : TKer N JLink JLink) (i j : JLab N) : lin (sG G) ![Lib.Graphs.sJ i, Lib.Graphs.sJ j] = tl G.lab i j := rfl
theorem lin_sN (Nk : TKer N (Pt ℤ) JLink) (φ : GLab N) (j : JLab N) : lin (sN Nk) ![Lib.Graphs.sP φ, Lib.Graphs.sJ j] = tl Nk.lab φ j := rfl
theorem lin_sNt (Nk : TKer N (Pt ℤ) JLink) (φ : GLab N) (j : JLab N) : lin (sN Nk).adj ![Lib.Graphs.sJ j, Lib.Graphs.sP φ] = tl Nk.lab φ j := rfl

section Verts

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁)
  (H : HaarChart N)

theorem vP2 (a b c : JLab N) : vP K X W0 2 ![Lib.Graphs.sJ a, Lib.Graphs.sJ b, Lib.Graphs.sJ c] = T3.mk (jointPhiVert K W0 X ![a, b, c]) := by
  rw [← vP_links]
  exact congrArg _ (funext fun r => by fin_cases r <;> rfl)

theorem vP3 (a b c d : JLab N) : vP K X W0 3 ![Lib.Graphs.sJ a, Lib.Graphs.sJ b, Lib.Graphs.sJ c, Lib.Graphs.sJ d] = T3.mk (jointPhiVert K W0 X ![a, b, c, d]) := by
  rw [← vP_links]
  exact congrArg _ (funext fun r => by fin_cases r <;> rfl)

theorem vW1 (a b : JLab N) : vW K X W1 H 1 ![Lib.Graphs.sJ a, Lib.Graphs.sJ b] = T3.mk (jointWVert K W1 H X ![a, b]) := by
  rw [← vW_links]
  exact congrArg _ (funext fun r => by fin_cases r <;> rfl)

theorem vP2_ne {s : Fin 3 → JSlot N} (h : vP K X W0 2 s ≠ 0) : ∃ a b c, s = ![Lib.Graphs.sJ a, Lib.Graphs.sJ b, Lib.Graphs.sJ c] := by
  obtain ⟨i, rfl⟩ := vP_ne K X W0 h
  exact ⟨i 0, i 1, i 2, funext fun r => by fin_cases r <;> rfl⟩

theorem vP3_ne {s : Fin 4 → JSlot N} (h : vP K X W0 3 s ≠ 0) : ∃ a b c d, s = ![Lib.Graphs.sJ a, Lib.Graphs.sJ b, Lib.Graphs.sJ c, Lib.Graphs.sJ d] := by
  obtain ⟨i, rfl⟩ := vP_ne K X W0 h
  exact ⟨i 0, i 1, i 2, i 3, funext fun r => by fin_cases r <;> rfl⟩

theorem vW1_ne {s : Fin 2 → JSlot N} (h : vW K X W1 H 1 s ≠ 0) : ∃ a b, s = ![Lib.Graphs.sJ a, Lib.Graphs.sJ b] := by
  obtain ⟨i, rfl⟩ := vW_ne K X W1 H h
  exact ⟨i 0, i 1, funext fun r => by fin_cases r <;> rfl⟩

/-- The vertex `𝒟_i` with the slots `(i, k, φ)`, `k` the value link. -/
@[expose] def gV1 (b : ℕ) (X : Lie N) (s : Fin 3 → JSlot N) : T3 := vD b X 1 ![s 1, s 2, s 0]

/-- The vertex `𝒟_i` with the slots `(i, φ, k)`. -/
@[expose] def gV2 (b : ℕ) (X : Lie N) (s : Fin 3 → JSlot N) : T3 := vD b X 1 ![s 2, s 1, s 0]

theorem vD1 (b : ℕ) (k : JLab N) (φ : GLab N) (i : JLab N) :
    vD b X 1 ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i] = T3.mk fun n => jointDker b X ![i] n k.1 φ.1 k.2 φ.2 := by
  have e : (![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i] : Fin (1 + 2) → JSlot N) =
      Fin.cons (.inl k.1, k.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl (![i] r).1, (![i] r).2)) :=
    funext fun r => by fin_cases r <;> rfl
  exact (congrArg (vD b X 1) e).trans (T3.ext fun n => jointDVert_cons (b := b) (X := X) k.1 φ.1 k.2 φ.2 ![i] n)

theorem vD2 (b : ℕ) (k : JLab N) (φ : GLab N) (i j : JLab N) :
    vD b X 2 ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i, Lib.Graphs.sJ j] = T3.mk fun n => jointDker b X ![i, j] n k.1 φ.1 k.2 φ.2 := by
  have e : (![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i, Lib.Graphs.sJ j] : Fin (2 + 2) → JSlot N) =
      Fin.cons (.inl k.1, k.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl (![i, j] r).1, (![i, j] r).2)) :=
    funext fun r => by fin_cases r <;> rfl
  exact (congrArg (vD b X 2) e).trans (T3.ext fun n => jointDVert_cons (b := b) (X := X) k.1 φ.1 k.2 φ.2 ![i, j] n)

theorem vD_ne {b l : ℕ} {s : Fin (l + 2) → JSlot N} (h : vD b X l s ≠ 0) :
    ∃ (k : JLab N) (φ : GLab N) (i : Fin l → JLab N), s = Fin.cons (Lib.Graphs.sJ k) (Fin.cons (Lib.Graphs.sP φ) fun r => Lib.Graphs.sJ (i r)) := by
  obtain ⟨k, x, i, q⟩ | q := dSlots_cases (N := N) (l := l) fun r => (s r).1
  · refine ⟨(k, (s 0).2), (x, (s 1).2), fun r => (i r, (s r.succ.succ).2), funext fun r => ?_⟩
    refine Prod.ext ((congrFun q r).trans ?_) ?_
    · refine Fin.cases rfl (fun r => ?_) r
      exact Fin.cases rfl (fun r => rfl) r
    · refine Fin.cases rfl (fun r => ?_) r
      exact Fin.cases rfl (fun r => rfl) r
  · exact absurd (q (R := Fin 3 → ℝ) (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) fun r => (s r).2) h

theorem vD2_ne {b : ℕ} {s : Fin 4 → JSlot N} (h : vD b X 2 s ≠ 0) : ∃ k φ i j, s = ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i, Lib.Graphs.sJ j] := by
  obtain ⟨k, φ, i, rfl⟩ := vD_ne X h
  exact ⟨k, φ, i 0, i 1, funext fun r => by fin_cases r <;> rfl⟩

theorem gV1_ne {b : ℕ} {s : Fin 3 → JSlot N} (h : gV1 b X s ≠ 0) : ∃ i k φ, s = ![Lib.Graphs.sJ i, Lib.Graphs.sJ k, Lib.Graphs.sP φ] := by
  obtain ⟨k, φ, i, e⟩ := vD_ne X h
  refine ⟨i 0, k, φ, funext fun r => ?_⟩
  fin_cases r
  · exact congrFun e 2
  · exact congrFun e 0
  · exact congrFun e 1

theorem gV2_ne {b : ℕ} {s : Fin 3 → JSlot N} (h : gV2 b X s ≠ 0) : ∃ i φ k, s = ![Lib.Graphs.sJ i, Lib.Graphs.sP φ, Lib.Graphs.sJ k] := by
  obtain ⟨k, φ, i, e⟩ := vD_ne X h
  refine ⟨i 0, φ, k, funext fun r => ?_⟩
  fin_cases r
  · exact congrFun e 2
  · exact congrFun e 1
  · exact congrFun e 0

theorem vok_gV1 : VOk X (jointSiteSites K.b) fun _ : Unit => gV1 (N := N) K.b X := by
  let σ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  have e : (fun _ : Unit => gV1 (N := N) K.b X) = fun _ s => vD K.b X 1 fun r => s (σ r) := funext fun _ => funext fun s =>
    congrArg (vD K.b X 1) (funext fun r => by fin_cases r <;> rfl)
  rw [e]
  exact (vok_vD K X 1).perm σ

theorem vok_gV2 : VOk X (jointSiteSites K.b) fun _ : Unit => gV2 (N := N) K.b X := by
  let σ : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
  have e : (fun _ : Unit => gV2 (N := N) K.b X) = fun _ s => vD K.b X 1 fun r => s (σ r) := funext fun _ => funext fun s =>
    congrArg (vD K.b X 1) (funext fun r => by fin_cases r <;> rfl)
  rw [e]
  exact (vok_vD K X 1).perm σ

end Verts

/-! ## The enumerations of the configurations -/

section Enum

variable {C CG : Type}

/-- The configurations of the cubic graph. -/
@[expose] def eCub (f : C → JLab N) (p : C × (Fin 5 → JLab N)) : I6 → JSlot N :=
  Sum.elim ![Lib.Graphs.sJ (f p.1), Lib.Graphs.sJ (p.2 0), Lib.Graphs.sJ (p.2 1)] ![Lib.Graphs.sJ (p.2 2), Lib.Graphs.sJ (p.2 3), Lib.Graphs.sJ (p.2 4)]

theorem eCub_inj {f : C → JLab N} (hf : Function.Injective f) : Function.Injective (eCub f) := fun p q h => by
  have hl : ∀ r, eCub f p (.inl r) = eCub f q (.inl r) := fun r => congrFun h _
  have hr : ∀ r, eCub f p (.inr r) = eCub f q (.inr r) := fun r => congrFun h _
  refine Prod.ext (hf (Lib.Graphs.sJ_inj (hl 0))) (funext fun r => ?_)
  fin_cases r
  · exact Lib.Graphs.sJ_inj (hl 1)
  · exact Lib.Graphs.sJ_inj (hl 2)
  · exact Lib.Graphs.sJ_inj (hr 0)
  · exact Lib.Graphs.sJ_inj (hr 1)
  · exact Lib.Graphs.sJ_inj (hr 2)

/-- The configurations of the ghost graph: `(i, j, φ, k, φ', l)`, the first vertex `(i, k, φ')`, the second `(j, φ, l)`. -/
@[expose] def eGh (f : C → JLab N) (p : C × JLab N × GLab N × JLab N × GLab N × JLab N) : I6 → JSlot N :=
  Sum.elim ![Lib.Graphs.sJ (f p.1), Lib.Graphs.sJ p.2.2.2.1, Lib.Graphs.sP p.2.2.2.2.1] ![Lib.Graphs.sJ p.2.1, Lib.Graphs.sP p.2.2.1, Lib.Graphs.sJ p.2.2.2.2.2]

theorem eGh_inj {f : C → JLab N} (hf : Function.Injective f) : Function.Injective (eGh f) := fun p q h => by
  have hl : ∀ r, eGh f p (.inl r) = eGh f q (.inl r) := fun r => congrFun h _
  have hr : ∀ r, eGh f p (.inr r) = eGh f q (.inr r) := fun r => congrFun h _
  exact Prod.ext (hf (Lib.Graphs.sJ_inj (hl 0))) (Prod.ext (Lib.Graphs.sJ_inj (hr 0)) (Prod.ext (Lib.Graphs.sP_inj (hr 1)) (Prod.ext (Lib.Graphs.sJ_inj (hl 1))
    (Prod.ext (Lib.Graphs.sP_inj (hl 2)) (Lib.Graphs.sJ_inj (hr 2))))))

/-- The configurations of the ghost graph with the gauge slot `φ` in the cell: `(φ, k, (i, j), (φ', l))`. -/
@[expose] def eGc (f : CG → GLab N) (p : (CG × JLab N) × (JLab N × JLab N) × GLab N × JLab N) : I6 → JSlot N :=
  Sum.elim ![Lib.Graphs.sJ p.2.1.1, Lib.Graphs.sJ p.1.2, Lib.Graphs.sP p.2.2.1] ![Lib.Graphs.sJ p.2.1.2, Lib.Graphs.sP (f p.1.1), Lib.Graphs.sJ p.2.2.2]

theorem eGc_inj {f : CG → GLab N} (hf : Function.Injective f) : Function.Injective (eGc f) := fun p q h => by
  have hl : ∀ r, eGc f p (.inl r) = eGc f q (.inl r) := fun r => congrFun h _
  have hr : ∀ r, eGc f p (.inr r) = eGc f q (.inr r) := fun r => congrFun h _
  exact Prod.ext (Prod.ext (hf (Lib.Graphs.sP_inj (hr 1))) (Lib.Graphs.sJ_inj (hl 1))) (Prod.ext (Prod.ext (Lib.Graphs.sJ_inj (hl 0)) (Lib.Graphs.sJ_inj (hr 0)))
    (Prod.ext (Lib.Graphs.sP_inj (hl 2)) (Lib.Graphs.sJ_inj (hr 2))))

end Enum

end YMFlow.M3.Proofs.Compare
