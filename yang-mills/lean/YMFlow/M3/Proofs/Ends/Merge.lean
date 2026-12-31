module

public import YMFlow.M3.Proofs.Ends.Dens

/-!
# l.ends, helper: the vertices which arise when the gapped lines are summed

`V3`, `V4` are vertices, `g` is a line with exponential decay, `p` a vertex with one slot. Summing the gapped lines gives the vertices
`P4 = ⟨V3, g V3⟩`, `U2 = Tr(g V4)`, `U4 = Tr(g V3 g V3)`, `U6 = ⟨p, g V3⟩` of the remaining slots (B:576-583). Each is a `Vx`, and the
sums per cell fold accordingly.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}

/-- Exponential decay with some constants. -/
abbrev Fe [Fintype I] (dS : SiteData S) (D : (I → S × LieIdx N) → T3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A D

section

variable [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]

theorem Fe.glue {D₁ : (I₁ → S × LieIdx N) → T3} {D₂ : (I₂ → S × LieIdx N) → T3} (h₁ : Fe dS D₁) (h₂ : Fe dS D₂)
    (e₁ : I₁ → I) (e₂ : I₂ → I) {a : I₁} {b : I₂} (hab : e₁ a = e₂ b) (hcov : ∀ r, (∃ x, e₁ x = r) ∨ ∃ x, e₂ x = r) :
    Fe dS fun g : I → S × LieIdx N => D₁ (fun r => g (e₁ r)) * D₂ fun r => g (e₂ r) := by
  obtain ⟨c, hc, K, A, hA, h⟩ := h₁
  obtain ⟨c', hc', K', A', hA', h'⟩ := h₂
  exact ⟨min c c', lt_min hc hc', _, A * A', mul_nonneg hA hA', (h.weak hA (min_le_left _ _) le_rfl le_rfl).glue
    (h'.weak hA' (min_le_right _ _) le_rfl le_rfl) hA hA' (lt_min hc hc').le e₁ e₂ hab hcov⟩

theorem Fe.pull {D : (I → S × LieIdx N) → T3} (h : Fe dS D) {e : I → J} (he : Function.Surjective e) :
    Fe dS fun g : J → S × LieIdx N => D fun r => g (e r) := by
  obtain ⟨c, hc, K, A, hA, h⟩ := h
  exact ⟨c, hc, _, A, hA, h.pull hA he⟩

theorem Fe.congr {D D' : (I → S × LieIdx N) → T3} (h : Fe dS D) (e : ∀ g, D' g = D g) : Fe dS D' := by
  rw [show D' = D from funext e]; exact h

theorem Fe.mul {D G : (I → S × LieIdx N) → T3} (h : Fe dS D) (h' : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A G) : Fe dS fun g => D g * G g := by
  obtain ⟨c, hc, K, A, hA, h⟩ := h
  obtain ⟨L, B, hB, h'⟩ := h'
  exact ⟨c, hc, K + L, A * B, mul_nonneg hA hB, h.mul h' hA⟩

end

theorem vec2 {P : Type} (f : Fin 2 → P) : ![f 0, f 1] = f := by funext r; fin_cases r <;> rfl

/-- The two slots `0` of the two vertices are summed. -/
@[expose] def eP : Fin 3 ⊕ Fin 3 ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 2 :=
  Equiv.ofBijective (Sum.elim ![.inr 0, .inl (.inl 0), .inl (.inl 1)] ![.inr 1, .inl (.inr 0), .inl (.inr 1)]) (by decide)

/-- The exchange of the two middle slots. -/
@[expose] def eX : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
  Equiv.ofBijective (Sum.elim ![.inl 0, .inr 0] ![.inl 1, .inr 1]) (by decide)

/-- The product of two vertices of three slots. -/
@[expose] def VV (V : (Fin 3 → S × LieIdx N) → T3) (z : Fin 3 ⊕ Fin 3 → S × LieIdx N) : T3 := V (fun r => z (.inl r)) * V fun r => z (.inr r)

/-- The three lines between two vertices. -/
@[expose] def L3 (L : Fin 3 → (Fin 2 → S × LieIdx N) → T3) (z : Fin 3 ⊕ Fin 3 → S × LieIdx N) : T3 := ∏ r, L r ![z (.inl r), z (.inr r)]

/-- `⟨V3, g V3⟩` (B:578). -/
@[expose] def P4 (V : (Fin 3 → S × LieIdx N) → T3) (g : (Fin 2 → S × LieIdx N) → T3) (x : Fin 2 ⊕ Fin 2 → S × LieIdx N) : T3 :=
  ∑' y : Fin 2 → S × LieIdx N, (V ![y 0, x (.inl 0), x (.inl 1)] * V ![y 1, x (.inr 0), x (.inr 1)]) * g y

/-- `Tr(g V4)` (B:581). -/
@[expose] def U2 (V : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (g : (Fin 2 → S × LieIdx N) → T3) (x : Fin 2 → S × LieIdx N) : T3 :=
  ∑' y : Fin 2 → S × LieIdx N, V (Sum.elim x y) * g y

/-- `Tr(g V3 g V3)` (B:581). -/
@[expose] def U4 (V : (Fin 3 → S × LieIdx N) → T3) (g : (Fin 2 → S × LieIdx N) → T3) (x : Fin 2 → S × LieIdx N) : T3 :=
  ∑' y : Fin 2 → S × LieIdx N, P4 V g (Sum.elim ![x 0, y 0] ![x 1, y 1]) * g y

/-- `⟨p, g V3⟩` (B:576). -/
@[expose] def U6 (V : (Fin 3 → S × LieIdx N) → T3) (p : S × LieIdx N → T3) (g : (Fin 2 → S × LieIdx N) → T3) (x : Fin 2 → S × LieIdx N) : T3 :=
  ∑' y : Fin 2 → S × LieIdx N, (p (y 0) * V ![y 1, x 0, x 1]) * g y

variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {p : S × LieIdx N → T3} {g : (Fin 2 → S × LieIdx N) → T3}

/-- The slots of a vertex and the end of its gapped line. -/
@[expose] def oS : Option (Fin 3) → Fin 3 ⊕ Fin 3 := fun o => o.elim (.inr 0) Sum.inl

@[expose] def oT : Fin 2 → Option (Fin 3) := ![some 0, none]

/-- Two vertices joined by one gapped line. -/
theorem vvg_fe (hV : Vx X dS V) (hg : Vx X dS g) : Fe dS fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => VV V z * g ![z (.inl 0), z (.inr 0)] := by
  have c1 : ∀ r : Option (Fin 3), (∃ x, some x = r) ∨ ∃ x, oT x = r := by decide
  have c2 : ∀ r : Fin 3 ⊕ Fin 3, (∃ x, oS x = r) ∨ ∃ x, Sum.inr x = r := by decide
  have h1 := Fe.glue hV.fd hg.fd (a := 0) (b := 0) some oT rfl c1
  have h2 := Fe.glue h1 hV.fd (a := none) (b := 0) oS Sum.inr rfl c2
  refine h2.congr fun z => ?_
  have e : (fun r => z (oS (oT r))) = ![z (.inl 0), z (.inr 0)] := by funext r; fin_cases r <;> rfl
  rw [← e]
  exact mul_right_comm _ _ _

theorem vv_cv (hV : Vx X dS V) : Cv X dS (VV V) := hV.cv.mul hV.cv

/-- The sum over the gapped line between two vertices. -/
theorem P4_fold (hV : Vx X dS V) (hg : Vx X dS g) : Cv X dS (fun z : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → S × LieIdx N => VV V fun r => z (eP r)) ∧
    (Fe dS fun z : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → S × LieIdx N => (VV V fun r => z (eP r)) * g fun r => z (.inr r)) ∧
    ∀ x, P4 V g x = ∑' y : Fin 2 → S × LieIdx N, (VV V fun r => Sum.elim x y (eP r)) * g y := by
  refine ⟨(vv_cv hV).equiv eP, ((vvg_fe hV hg).pull eP.surjective).congr fun z => ?_, fun x => tsum_congr fun y => ?_⟩
  · exact congrArg _ (congrArg g (funext fun r => by fin_cases r <;> rfl))
  · refine congrArg (· * g y) (congrArg₂ (· * ·) (congrArg V ?_) (congrArg V ?_)) <;> funext r <;> fin_cases r <;> rfl

theorem P4_vx (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) : Vx X dS (P4 V g) := by
  obtain ⟨h1, h2, h3⟩ := P4_fold hV hg
  rw [show P4 V g = _ from funext h3]
  exact (Vx.fold hS.ok hS.wt h1 hg.cv h2).2

/-- A vertex of four slots with the gapped line in two of them. -/
theorem quad_fe (hV : Vx X dS V') (hg : Vx X dS g) : Fe dS fun z : Fin 2 ⊕ Fin 2 → S × LieIdx N => V' z * g fun r => z (.inr r) := by
  obtain ⟨c, _, K, A, hA, h⟩ := hg.fd
  exact Fe.mul hV.fd ⟨_, A, hA, h.gb.pull hA Sum.inr⟩

theorem U2_vx (hS : StOk N dS cp) (hV : Vx X dS V') (hg : Vx X dS g) : Vx X dS (U2 V' g) :=
  (Vx.fold hS.ok hS.wt hV.cv hg.cv (quad_fe hV hg)).2

theorem U4_eq (x : Fin 2 → S × LieIdx N) : U4 V g x = U2 (fun z => P4 V g fun r => z (eX r)) g x := by
  refine tsum_congr fun y => congrArg (· * g y) (congrArg _ ?_)
  funext r; rcases r with r | r <;> fin_cases r <;> rfl

theorem U4_vx (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) : Vx X dS (U4 V g) := by
  rw [show U4 V g = _ from funext U4_eq]
  exact U2_vx hS ((P4_vx hS hV hg).equiv eX) hg

/-- The slots of `⟨p, g V3⟩`. -/
@[expose] def eU : Fin 1 ⊕ Fin 3 ≃ Fin 2 ⊕ Fin 2 := Equiv.ofBijective (Sum.elim ![.inr 0] ![.inr 1, .inl 0, .inl 1]) (by decide)

theorem U6_fold (hV : Vx X dS V) (hg : Vx X dS g) (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) :
    Cv X dS (fun z : Fin 2 ⊕ Fin 2 → S × LieIdx N => p (z (.inr 0)) * V ![z (.inr 1), z (.inl 0), z (.inl 1)]) ∧
    Fe dS fun z : Fin 2 ⊕ Fin 2 → S × LieIdx N => p (z (.inr 0)) * V ![z (.inr 1), z (.inl 0), z (.inl 1)] * g fun r => z (.inr r) := by
  have e : ∀ z : Fin 2 ⊕ Fin 2 → S × LieIdx N, (fun r => z (eU (.inr r))) = ![z (.inr 1), z (.inl 0), z (.inl 1)] := fun z => by
    funext r; fin_cases r <;> rfl
  have h1 : Cv X dS fun z : Fin 2 ⊕ Fin 2 → S × LieIdx N => p (z (eU (.inl 0))) * V fun r => z (eU (.inr r)) := (hp.cv.mul hV.cv).equiv eU
  simp only [e] at h1
  refine ⟨h1, ?_⟩
  have h2 : Fe dS fun z : Fin 2 ⊕ Fin 2 → S × LieIdx N => V (fun r => z ((![.inr 1, .inl 0, .inl 1] : Fin 3 → Fin 2 ⊕ Fin 2) r)) * g fun r => z (.inr r) :=
    Fe.glue hV.fd hg.fd (a := 0) (b := 1) ![.inr 1, .inl 0, .inl 1] Sum.inr rfl (by decide)
  obtain ⟨c, _, K, A, hA, h⟩ := hp.fd
  refine (Fe.mul h2 ⟨_, A, hA, h.gb.pull hA fun _ => .inr 0⟩).congr fun z => ?_
  have e' : (fun r => z ((![.inr 1, .inl 0, .inl 1] : Fin 3 → Fin 2 ⊕ Fin 2) r)) = ![z (.inr 1), z (.inl 0), z (.inl 1)] := by
    funext r; fin_cases r <;> rfl
  rw [e']; ring

theorem U6_vx (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) : Vx X dS (U6 V p g) := by
  obtain ⟨h1, h2⟩ := U6_fold hV hg hp
  exact (Vx.fold (J := Fin 2) hS.ok hS.wt h1 hg.cv h2).2

end YMFlow.M3.Proofs.Ends
