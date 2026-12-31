module

public import YMFlow.M3.Proofs.Ends.Edge

/-!
# l.ends, helper: covariant functions of finitely many slots and the invariance of their products

`Cv X dS V`: under a magnetic translation of its slots `V` is multiplied by the orthogonal phases of the slots. Products over different slots are
covariant (`Cv.mul`, `Cv.prod`), and the product of two covariant functions of the same slots, summed over the colours, is invariant
(`Cv.inv`): the densities of the graphs, in which every slot belongs to exactly two factors, are invariant.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {I J : Type}

/-- Covariance under the magnetic translations. -/
@[expose] def Cv [Fintype I] [DecidableEq I] (X : Lie N) (dS : SiteData S) (V : (I → S × LieIdx N) → T3) : Prop :=
  ∀ (u : Pt ℤ) (s : I → S) (α : I → LieIdx N), V (fun r => (dS.shift u (s r), α r)) =
    ∑ β : I → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) * V fun r => (s r, β r)

/-- The phases are orthogonal. -/
theorem ph_orth (X : Lie N) (dS : SiteData S) (u : Pt ℤ) (s : S) (a b : LieIdx N) :
    ∑ γ, (tT fun t => phT X t u (dS.pos s) a γ) * (tT fun t => phT X t u (dS.pos s) b γ) = if a = b then 1 else 0 := by
  have := congrFun (congrFun (eM_mul_transpose X u (dS.pos s)) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

namespace Cv

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **The product of two covariant functions of the same slots is invariant.** -/
theorem inv {V W : (I → S × LieIdx N) → T3} (hV : Cv X dS V) (hW : Cv X dS W) : Inv dS fun g => V g * W g := fun u s => by
  have h : ∀ β γ : I → LieIdx N, ∑ α : I → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) *
      (∏ r, tT fun t => phT X t u (dS.pos (s r)) (γ r) (α r)) = if β = γ then 1 else 0 := fun β γ => by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
      fun r a => (tT fun t => phT X t u (dS.pos (s r)) (β r) a) * tT fun t => phT X t u (dS.pos (s r)) (γ r) a]
    simp only [ph_orth]
    by_cases q : β = γ
    · subst q; simp
    · rw [if_neg q]
      obtain ⟨r, hr⟩ := Function.ne_iff.1 q
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
  simp only [hV u s, hW u s]
  exact sum_orth (M := fun β α : I → LieIdx N => ∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) h _ _

/-- The product of two covariant functions of different slots. -/
theorem mul {V : (I → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (hV : Cv X dS V) (hW : Cv X dS W) :
    Cv X dS fun g : I ⊕ J → S × LieIdx N => V (fun r => g (.inl r)) * W fun r => g (.inr r) := fun u s α => by
  have e1 := hV u (fun r => s (.inl r)) fun r => α (.inl r)
  have e2 := hW u (fun r => s (.inr r)) fun r => α (.inr r)
  rw [← (Equiv.sumArrowEquivProdArrow I J (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type]
  refine (congrArg₂ (· * ·) e1 e2).trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **The product of covariant functions of two slots**, one for every slot of `I`. -/
theorem prod {L : I → (Fin 2 → S × LieIdx N) → T3} (hL : ∀ r, Cv X dS (L r)) :
    Cv X dS fun g : I ⊕ I → S × LieIdx N => ∏ r, L r ![g (.inl r), g (.inr r)] := fun u s α => by
  have e : ∀ r, L r ![(dS.shift u (s (.inl r)), α (.inl r)), (dS.shift u (s (.inr r)), α (.inr r))] =
      ∑ p : LieIdx N × LieIdx N, ((tT fun t => phT X t u (dS.pos (s (.inl r))) p.1 (α (.inl r))) *
        tT fun t => phT X t u (dS.pos (s (.inr r))) p.2 (α (.inr r))) * L r ![(s (.inl r), p.1), (s (.inr r), p.2)] := fun r => by
    have h := hL r u ![s (.inl r), s (.inr r)] ![α (.inl r), α (.inr r)]
    rw [sum_fin2] at h
    rw [Fintype.sum_prod_type]
    refine (congrArg (L r) ?_).trans (h.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
    · funext i; fin_cases i <;> rfl
    · rw [Fin.prod_univ_two, vec_pair]; rfl
  show ∏ r, L r ![(dS.shift u (s (.inl r)), α (.inl r)), (dS.shift u (s (.inr r)), α (.inr r))] = _
  simp only [e]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.sumArrowEquivProdArrow I I (LieIdx N)).symm.sum_comp,
    ← (Equiv.arrowProdEquivProdArrow I (fun _ => LieIdx N) fun _ => LieIdx N).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rfl

/-- Other names of the slots. -/
theorem equiv (e : I ≃ J) {V : (I → S × LieIdx N) → T3} (hV : Cv X dS V) : Cv X dS fun g : J → S × LieIdx N => V fun r => g (e r) :=
  fun u s α => by
    refine (hV u (fun r => s (e r)) fun r => α (e r)).trans ?_
    rw [← (e.arrowCongr (Equiv.refl (LieIdx N))).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ => congrArg₂ (· * ·) ?_ rfl
    exact Equiv.prod_comp e fun r => tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)

/-- A weight which depends on the sites and is invariant under the translations. -/
theorem smul {V : (I → S × LieIdx N) → T3} (hV : Cv X dS V) {w : (I → S) → ℝ} (hw : ∀ u s, w (fun r => dS.shift u (s r)) = w s) :
    Cv X dS fun g => w (fun r => (g r).1) • V g := fun u s α => by
  show w (fun r => dS.shift u (s r)) • V _ = _
  rw [hw, hV u s α, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => (mul_smul_comm _ _ _).symm

end Cv

/-- An invariant weight of the sites times an invariant density. -/
theorem Inv.smul [Fintype I] [DecidableEq I] {D : (I → S × LieIdx N) → T3} (h : Inv dS D) {w : (I → S) → ℝ}
    (hw : ∀ u s, w (fun r => dS.shift u (s r)) = w s) : Inv dS fun g => w (fun r => (g r).1) • D g := fun u s => by
  show ∑ α : I → LieIdx N, w (fun r => dS.shift u (s r)) • D _ = ∑ α : I → LieIdx N, w s • D _
  rw [hw, ← Finset.smul_sum, ← Finset.smul_sum, h u s]

end YMFlow.M3.Proofs.Ends
