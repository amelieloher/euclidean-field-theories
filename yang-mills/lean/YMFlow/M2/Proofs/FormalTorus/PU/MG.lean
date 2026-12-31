module

public import YMFlow.M2.Proofs.FormalTorus.PU.Bracket
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper: `𝓜_{Y'}(q_*f) = q_*(𝓜_Y f)`

`𝓜` on `ℤ⁴` with `Γ` in the link sum and `Γe = Γ' ∘ q` in the bracket, `𝓜` on the torus with `Γ'` in both.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co Fi' Co' A : Type} (qF : Fi → Fi') (qC : Co → Co')

theorem qt_split_iff {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) (t : Fin d → MSlot Fi' Co' N) :
    (qt qF qC s = t) = (qt qF qC (splitL h s) = splitL h t ∧ qt qF qC (splitR h s) = splitR h t) := by
  refine propext ⟨fun e => by rw [← e]; exact ⟨rfl, rfl⟩, fun e => ?_⟩
  exact (Lib.Majorant.splitEquiv h).injective (Prod.ext e.1 e.2)

/-- A summable function read through an equivalence with a product, summed factor by factor. -/
theorem tsum_equiv3 {L R R' T : Type} [Fintype L] (E : L × (R × R') ≃ T) {F : T → ℝ} (hF : Summable F) :
    ∑' t, F t = ∑ α, ∑' r, ∑' r', F (E (α, (r, r'))) := by
  have h : Summable fun u : L × (R × R') => F (E u) := E.summable_iff.2 hF
  have h1 : ∀ α, Summable fun u : R × R' => F (E (α, u)) := fun α => h.prod_factor α
  calc ∑' t, F t = ∑' u : L × (R × R'), F (E u) := (E.tsum_eq F).symm
    _ = ∑' α, ∑' u : R × R', F (E (α, u)) := Summable.tsum_prod h
    _ = ∑ α, ∑' u : R × R', F (E (α, u)) := tsum_fintype _
    _ = _ := Finset.sum_congr rfl fun α _ => Summable.tsum_prod (h1 α)

/-- The right side of `join_push` as one sum over `(x, sL)`, `(y, sR)`. -/
theorem join_right [Fintype Fi'] {p p' : ℕ} (Γ : Fi → Fi → ℝ) (Γ' : Fi' → Fi' → ℝ)
    (B : Fi → LieIdx N → MKern Fi Co N p) (D : Fi → LieIdx N → MKern Fi Co N p')
    (B' : Fi' → LieIdx N → MKern Fi' Co' N p) (D' : Fi' → LieIdx N → MKern Fi' Co' N p')
    (hBs : ∀ α, Summable fun r : Fi × (Fin p → MSlot Fi Co N) => B r.1 α r.2)
    (hB : ∀ x' α, B' x' α = PA qF qC fun x : Ov qF x' => B x.1 α)
    (hD : ∀ x α t, ∑ y', Γ' (qF x) y' * D' y' α t =
      ∑' r : Fi × (Fin p' → MSlot Fi Co N), pk (qt qF qC r.2 = t) (Γ x r.1 * D r.1 α r.2))
    (tL : Fin p → MSlot Fi' Co' N) (tR : Fin p' → MSlot Fi' Co' N) :
    ∑' w : Fi' × Fi' × LieIdx N, Γ' w.1 w.2.1 * B' w.1 w.2.2 tL * D' w.2.1 w.2.2 tR =
      ∑ α : LieIdx N, ∑' r : Fi × (Fin p → MSlot Fi Co N), pk (qt qF qC r.2 = tL) (B r.1 α r.2) *
        ∑' r' : Fi × (Fin p' → MSlot Fi Co N), pk (qt qF qC r'.2 = tR) (Γ r.1 r'.1 * D r'.1 α r'.2) := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ x' : Fi', ∑ y', ∑ α : LieIdx N, Γ' x' y' * B' x' α tL * D' y' α tR =
      ∑ α : LieIdx N, (∑ y', Γ' x' y' * D' y' α tR) * B' x' α tL := fun x' => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y' _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have e2 : ∀ x' : Fi', B' x' α tL = ∑' r : Fi × (Fin p → MSlot Fi Co N),
      pk (qF r.1 = x') (pk (qt qF qC r.2 = tL) (B r.1 α r.2)) := fun x' => by
    rw [hB]
    unfold PA
    have hinj : Injective fun r : Ov qF x' × (Fin p → MSlot Fi Co N) => (r.1.1, r.2) := fun r r' e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) e.2
    rw [← hinj.tsum_eq (f := fun r : Fi × (Fin p → MSlot Fi Co N) =>
      pk (qF r.1 = x') (pk (qt qF qC r.2 = tL) (B r.1 α r.2)))]
    · exact tsum_congr fun r => (pk_pos r.1.2 _).symm
    · intro r hr
      by_cases hx : qF r.1 = x'
      · exact ⟨(⟨r.1, hx⟩, r.2), rfl⟩
      · exact absurd (pk_neg hx _) hr
  simp only [e2]
  rw [psh_pair (fun r : Fi × (Fin p → MSlot Fi Co N) => qF r.1)
    (summable_pk (hBs α) fun r => qt qF qC r.2 = tL) fun x' => ∑ y', Γ' x' y' * D' y' α tR]
  exact tsum_congr fun r => by rw [hD]; ring

/-- The data of one factor: a family `B x α` (the brackets) and a family `D y α` (the derivatives of `Y`), and their
push-forwards `B'`, `D'`; `Σ_{y'} Γ'(q x, y') D'(y') = Σ'_y Γ(x, y) q_*(D y)`. -/
theorem join_push [Fintype Fi'] {p p' d : ℕ} (h : p + p' = d) (Γ : Fi → Fi → ℝ) (Γ' : Fi' → Fi' → ℝ)
    (B : Fi → LieIdx N → MKern Fi Co N p) (D : Fi → LieIdx N → MKern Fi Co N p')
    (B' : Fi' → LieIdx N → MKern Fi' Co' N p) (D' : Fi' → LieIdx N → MKern Fi' Co' N p')
    (hS : Summable fun r : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
      Γ r.1.1 r.1.2.1 * B r.1.1 r.1.2.2 (splitL h r.2) * D r.1.2.1 r.1.2.2 (splitR h r.2))
    (hBs : ∀ α, Summable fun r : Fi × (Fin p → MSlot Fi Co N) => B r.1 α r.2)
    (hB : ∀ x' α, B' x' α = PA qF qC fun x : Ov qF x' => B x.1 α)
    (hD : ∀ x α t, ∑ y', Γ' (qF x) y' * D' y' α t =
      ∑' r : Fi × (Fin p' → MSlot Fi Co N), pk (qt qF qC r.2 = t) (Γ x r.1 * D r.1 α r.2))
    (t : Fin d → MSlot Fi' Co' N) :
    ∑' s : Fin d → MSlot Fi Co N, pk (qt qF qC s = t) (∑' w : Fi × Fi × LieIdx N,
        Γ w.1 w.2.1 * B w.1 w.2.2 (splitL h s) * D w.2.1 w.2.2 (splitR h s)) =
      ∑' w : Fi' × Fi' × LieIdx N, Γ' w.1 w.2.1 * B' w.1 w.2.2 (splitL h t) * D' w.2.1 w.2.2 (splitR h t) := by
  set tL := splitL h t
  set tR := splitR h t
  rw [join_right qF qC Γ Γ' B D B' D' hBs hB hD tL tR]
  have hS1 := summable_pk hS fun r => qt qF qC r.2 = t
  have hS2 : Summable fun r : (Fin d → MSlot Fi Co N) × (Fi × Fi × LieIdx N) => pk (qt qF qC r.1 = t)
      (Γ r.2.1 r.2.2.1 * B r.2.1 r.2.2.2 (splitL h r.1) * D r.2.2.1 r.2.2.2 (splitR h r.1)) :=
    (Equiv.prodComm _ _).summable_iff.2 hS1
  simp only [pk_tsum]
  rw [← Summable.tsum_prod hS2]
  let Q := LieIdx N × ((Fi × (Fin p → MSlot Fi Co N)) × (Fi × (Fin p' → MSlot Fi Co N)))
  let eq : Q ≃ (Fin d → MSlot Fi Co N) × (Fi × Fi × LieIdx N) :=
    { toFun := fun u => ((Lib.Majorant.splitEquiv h).symm (u.2.1.2, u.2.2.2), (u.2.1.1, u.2.2.1, u.1))
      invFun := fun r => (r.2.2.2, ((r.2.1, splitL h r.1), (r.2.2.1, splitR h r.1)))
      left_inv := fun u => by
        have := (Lib.Majorant.splitEquiv (Fi := Fi) (Co := Co) (N := N) h).apply_symm_apply (u.2.1.2, u.2.2.2)
        have h1 := congrArg Prod.fst this
        have h2 := congrArg Prod.snd this
        exact Prod.ext rfl (Prod.ext (Prod.ext rfl h1) (Prod.ext rfl h2))
      right_inv := fun r => Prod.ext ((Lib.Majorant.splitEquiv h).symm_apply_apply r.1) rfl }
  rw [tsum_equiv3 eq hS2]
  refine Finset.sum_congr rfl fun α _ => tsum_congr fun r => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun r' => ?_
  have e0 := (Lib.Majorant.splitEquiv (Fi := Fi) (Co := Co) (N := N) h).apply_symm_apply (r.2, r'.2)
  have hl : splitL h ((Lib.Majorant.splitEquiv h).symm (r.2, r'.2)) = r.2 := congrArg Prod.fst e0
  have hr : splitR h ((Lib.Majorant.splitEquiv h).symm (r.2, r'.2)) = r'.2 := congrArg Prod.snd e0
  show pk (qt qF qC ((Lib.Majorant.splitEquiv h).symm (r.2, r'.2)) = t) (Γ r.1 r'.1 *
    B r.1 α (splitL h ((Lib.Majorant.splitEquiv h).symm (r.2, r'.2))) * D r'.1 α (splitR h ((Lib.Majorant.splitEquiv h).symm (r.2, r'.2)))) = _
  rw [qt_split_iff qF qC h, hl, hr, pk_and]
  by_cases c1 : qt qF qC r.2 = tL <;> by_cases c2 : qt qF qC r'.2 = tR
  · rw [pk_pos c1, pk_pos c2, pk_pos c1, pk_pos c2]; ring
  · rw [pk_pos c1, pk_neg c2, pk_neg c2, mul_zero]
  · rw [pk_neg c1, pk_neg c1, zero_mul]
  · rw [pk_neg c1, pk_neg c1, zero_mul]

end YMFlow.M2.Proofs.FormalTorus.PU
