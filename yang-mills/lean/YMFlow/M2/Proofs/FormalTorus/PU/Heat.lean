module

public import YMFlow.M2.Proofs.FormalTorus.PU.Basic
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Ward.Ward01

/-!
# x.formaltorus, helper: the push-forward commutes with the trace, `𝓛`, the heat semigroup and `∂_x`
-/

@[expose] public section

noncomputable section

open Function

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co Fi' Co' A : Type} (qF : Fi → Fi') (qC : Co → Co')

theorem qt_cons {d : ℕ} (a : MSlot Fi Co N) (s : Fin d → MSlot Fi Co N) :
    qt qF qC (Fin.cons a s : Fin (d + 1) → MSlot Fi Co N) = Fin.cons (qm qF qC a) (qt qF qC s) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [qt]

theorem qt_traceArg {d : ℕ} (w : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) :
    qt qF qC (traceArg w s) = traceArg (qF w.1, qF w.2.1, w.2.2) (qt qF qC s) := by
  unfold traceArg
  rw [qt_cons, qt_cons]
  rfl

theorem qm_inl {p : MSlot Fi Co N} {x' : Fi'} {α : LieIdx N} (h : qm qF qC p = (Sum.inl x', α)) :
    ∃ x, qF x = x' ∧ p = (Sum.inl x, α) := by
  rcases p with ⟨x | c, β⟩
  · simp only [qm, Sum.map_inl, Prod.mk.injEq, Sum.inl.injEq] at h
    exact ⟨x, h.1, by rw [h.2]⟩
  · simp [qm] at h

theorem eq_cons_of_qt {d : ℕ} {s : Fin (d + 1) → MSlot Fi Co N} {x' : Fi'} {α : LieIdx N}
    {t : Fin d → MSlot Fi' Co' N} (h : qt qF qC s = Fin.cons (Sum.inl x', α) t) :
    ∃ x s', qF x = x' ∧ qt qF qC s' = t ∧ s = Fin.cons (Sum.inl x, α) s' := by
  obtain ⟨x, hx, hx'⟩ := qm_inl qF qC (p := s 0) (x' := x') (α := α) (by simpa [qt] using congrFun h 0)
  refine ⟨x, Fin.tail s, hx, funext fun i => ?_, ?_⟩
  · simpa [qt, Fin.tail] using congrFun h i.succ
  · rw [← hx', Fin.cons_self_tail]

theorem eq_traceArg_of_qt {d : ℕ} {s : Fin (d + 2) → MSlot Fi Co N} {w' : Fi' × Fi' × LieIdx N}
    {t : Fin d → MSlot Fi' Co' N} (h : qt qF qC s = traceArg w' t) : ∃ w s', s = traceArg w s' := by
  obtain ⟨x, s1, -, h1, rfl⟩ := eq_cons_of_qt qF qC h
  obtain ⟨y, s2, -, -, rfl⟩ := eq_cons_of_qt qF qC h1
  exact ⟨(x, y, w'.2.2), s2, rfl⟩

theorem traceArgA_injective {d : ℕ} :
    Injective fun p : (Fi × Fi × LieIdx N) × (A × (Fin d → MSlot Fi Co N)) => (p.2.1, traceArg p.1 p.2.2) := by
  rintro ⟨w, a, s⟩ ⟨w', a', s'⟩ h
  simp only [Prod.mk.injEq] at h
  have := Lib.Misc.traceArg_injective (a₁ := (w, s)) (a₂ := (w', s')) h.2
  simp only [Prod.mk.injEq] at this
  rw [this.1, this.2, h.1]

/-- The terms of the heat semigroup above the degree vanish. -/
theorem heat_eq_sum' (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) {D : ℕ} (hP : P.DegLE D) (t : ℝ) (d : ℕ) :
    MFam.heat Γ t P d = fun s => ∑ k ∈ Finset.range (D + 1), t ^ k / k.factorial *
      ((MFam.lapF Γ)^[k] P.symF) d s := by
  funext s
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h0 := Lib.Ward.iterate_lapF_zero_of Γ P.symF (fun d => D < d) (fun d h => by omega)
    (fun d hd => by simp [MFam.symF, hP d hd, Lib.Misc.sym_zero])
  have : ((MFam.lapF Γ)^[k] P.symF) d = 0 := by
    have h1 : ∀ k d, D < d + 2 * k → ((MFam.lapF Γ)^[k] P.symF) d = 0 := by
      intro k
      induction k with
      | zero => intro d hd; exact h0 0 d (by omega)
      | succ k ih =>
        intro d hd
        rw [Function.iterate_succ_apply']
        exact Lib.Ward.lapF_zero_of Γ _ d (ih (d + 2) (by omega))
    exact h1 k d (by omega)
  rw [this]
  simp

section Trace

variable [Fintype Fi'] (Γe : Fi → Fi → ℝ) (Γ' : Fi' → Fi' → ℝ) (hΓ : ∀ x y, Γe x y = Γ' (qF x) (qF y))
include hΓ

theorem SA_trace_pair {d : ℕ} {F : A → MKern Fi Co N (d + 2)} (hF : SA F) :
    Summable fun p : (Fi × Fi × LieIdx N) × (A × (Fin d → MSlot Fi Co N)) =>
      Γe p.1.1 p.1.2.1 * F p.2.1 (traceArg p.1 p.2.2) := by
  have h := summable_bdd_mul
    (fun p : (Fi × Fi × LieIdx N) × (A × (Fin d → MSlot Fi Co N)) => (qF p.1.1, qF p.1.2.1))
    (hF.comp_injective traceArgA_injective) (fun p : Fi' × Fi' => Γ' p.1 p.2)
  exact h.congr fun p => by rw [hΓ]; rfl

theorem SA_trace {d : ℕ} {F : A → MKern Fi Co N (d + 2)} (hF : SA F) : SA fun a => MKern.trace Γe (F a) :=
  ((Equiv.prodComm _ _).summable_iff.2 (SA_trace_pair qF Γe Γ' hΓ hF)).prod

theorem PA_trace {d : ℕ} {F : A → MKern Fi Co N (d + 2)} (hF : SA F) :
    PA qF qC (fun a => MKern.trace Γe (F a)) = MKern.trace Γ' (PA qF qC F) := by
  funext t
  have h := psh_inj (fun p : A × (Fin (d + 2) → MSlot Fi Co N) => qt qF qC p.2)
    (fun p : A × (Fin d → MSlot Fi Co N) => qt qF qC p.2)
    (fun w : Fi × Fi × LieIdx N => ((qF w.1, qF w.2.1, w.2.2) : Fi' × Fi' × LieIdx N))
    (fun w p => (p.1, traceArg w p.2)) (fun w' t => traceArg w' t) traceArgA_injective Lib.Misc.traceArg_injective
    (fun w p => qt_traceArg qF qC w p.2)
    (fun p w' u h => by
      obtain ⟨w, s', hs⟩ := eq_traceArg_of_qt qF qC h
      exact ⟨w, (p.1, s'), Prod.ext rfl hs⟩)
    (F := fun p => F p.1 p.2) hF (fun w' => Γ' w'.1 w'.2.1) t
  unfold MKern.trace PA
  refine (Eq.trans ?_ h.symm).trans (tsum_fintype _).symm
  simp only [hΓ]

theorem SA_lap {d : ℕ} {F : A → MFam Fi Co N} (hF : SA fun a => F a (d + 2)) : SA fun a => MFam.lapF Γe (F a) d :=
  (SA_trace qF Γe Γ' hΓ (SA_sym hF)).mul_left _

theorem PA_lap {d : ℕ} {F : A → MFam Fi Co N} (hF : SA fun a => F a (d + 2)) :
    PA qF qC (fun a => MFam.lapF Γe (F a) d) = MFam.lapF Γ' (fun d => PA qF qC fun a => F a d) d := by
  funext t
  show _ = _ * MKern.trace Γ' (PA qF qC fun a => F a (d + 2)).sym t
  rw [← PA_sym qF qC hF, ← PA_trace qF qC Γe Γ' hΓ (SA_sym hF)]
  unfold PA
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by rw [← pk_mul]; rfl

theorem PA_iter {F : A → MFam Fi Co N} (hF : ∀ d, SA fun a => F a d) : ∀ k d,
    (SA fun a => ((MFam.lapF Γe)^[k] (F a)) d) ∧
      PA qF qC (fun a => ((MFam.lapF Γe)^[k] (F a)) d) =
        ((MFam.lapF Γ')^[k] (fun d => PA qF qC fun a => F a d)) d
  | 0, d => ⟨hF d, rfl⟩
  | k + 1, d => by
    have ih := PA_iter hF k
    simp only [Function.iterate_succ_apply']
    refine ⟨SA_lap qF Γe Γ' hΓ (F := fun a => (MFam.lapF Γe)^[k] (F a)) (ih (d + 2)).1, ?_⟩
    rw [PA_lap qF qC Γe Γ' hΓ (F := fun a => (MFam.lapF Γe)^[k] (F a)) (ih (d + 2)).1]
    congr 1
    funext e
    exact (ih e).2

theorem PA_heat {F : A → MFam Fi Co N} (hF : ∀ d, SA fun a => F a d) {D : ℕ}
    (hD : ∀ a, (F a).DegLE D) (t : ℝ) (d : ℕ) :
    (SA fun a => MFam.heat Γe t (F a) d) ∧
      PA qF qC (fun a => MFam.heat Γe t (F a) d) = MFam.heat Γ' t (fun d => PA qF qC fun a => F a d) d := by
  have hI := PA_iter qF qC Γe Γ' hΓ (F := fun a => (F a).symF) fun d => SA_sym (hF d)
  have e1 : ∀ a, MFam.heat Γe t (F a) d = fun s => ∑ k ∈ Finset.range (D + 1), t ^ k / k.factorial *
      ((MFam.lapF Γe)^[k] (F a).symF) d s := fun a => heat_eq_sum' Γe (F a) (hD a) t d
  have hD' : MFam.DegLE (fun d => PA qF qC fun a => F a d) D := fun d hd => by
    funext t; simp [PA, hD _ d hd, pk_zero]
  have e2 := heat_eq_sum' Γ' (fun d => PA qF qC fun a => F a d) hD' t d
  have e3 : MFam.symF (fun d => PA qF qC fun a => F a d) = fun d => PA qF qC fun a => (F a).symF d := by
    funext d; exact (PA_sym qF qC (hF d)).symm
  simp only [e1]
  refine ⟨summable_sum fun k _ => (hI k d).1.mul_left _, ?_⟩
  rw [e2, e3]
  funext s
  unfold PA
  simp only [pk_sum]
  rw [Summable.tsum_finsetSum fun k _ => summable_pk ((hI k d).1.mul_left _) _]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pk_mul]
  rw [tsum_mul_left]
  exact congrArg (fun x => t ^ k / k.factorial * x) (congrFun (hI k d).2 s)

end Trace

end YMFlow.M2.Proofs.FormalTorus.PU
