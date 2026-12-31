module

public import YMFlow.M3.Proofs.Compare.Decay

/-!
# l.compare: moving the cell (B:300, "the label of one slot runs over one cell")

`Cv`: covariance under the coarse translations of a function of finitely many slots. For two covariant functions `A`, `B`
the sum of `w A B` over the configurations with the slot `a` in the cell at the origin does not depend on `a`
(`cell_move`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)

variable {N : ℕ} {S ι : Type} [Fintype ι] [DecidableEq ι]

/-- Covariance under the translations, in every slot. -/
@[expose] def Cv (X : Lie N) (dS : SiteData S) (P : (ι → S × LieIdx N) → T3) : Prop :=
  ∀ (u : Pt ℤ) (s : ι → S) (α : ι → LieIdx N), P (fun r => (dS.shift u (s r), α r)) =
    ∑ β : ι → LieIdx N, (∏ r, eM X u (dS.pos (s r)) (β r) (α r)) * P fun r => (s r, β r)

theorem cv_of_vok {κ : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : κ → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (i : κ) :
    Cv X dS (V i) := fun u s α => h.cv i u s α

theorem Cv.prod {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {X : Lie N} {dS : SiteData S} {A : (ι₁ → S × LieIdx N) → T3}
    {B : (ι₂ → S × LieIdx N) → T3} (hA : Cv X dS A) (hB : Cv X dS B) (e : ι₁ ⊕ ι₂ ≃ ι) :
    Cv X dS fun s : ι → S × LieIdx N => A (fun r => s (e (.inl r))) * B fun r => s (e (.inr r)) := by
  intro u s α
  have h1 := hA u (fun r => s (e (.inl r))) fun r => α (e (.inl r))
  have h2 := hB u (fun r => s (e (.inr r))) fun r => α (e (.inr r))
  simp only [h1, h2]
  refine (Finset.sum_mul_sum _ _ _ _).trans ((Fintype.sum_prod_type' _).symm.trans ?_)
  let E : (ι → LieIdx N) ≃ (ι₁ → LieIdx N) × (ι₂ → LieIdx N) :=
    (e.arrowCongr (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine (Fintype.sum_equiv E _ _ fun β => ?_).symm
  have h3 : ∏ r, eM X u (dS.pos (s r)) (β r) (α r) = (∏ r, eM X u (dS.pos (s (e (.inl r)))) (β (e (.inl r))) (α (e (.inl r)))) *
      ∏ r, eM X u (dS.pos (s (e (.inr r)))) (β (e (.inr r))) (α (e (.inr r))) := by
    rw [← Fintype.prod_sum_type fun q => eM X u (dS.pos (s (e q))) (β (e q)) (α (e q))]
    exact (e.prod_comp fun r => eM X u (dS.pos (s r)) (β r) (α r)).symm
  rw [h3]
  exact mul_mul_mul_comm _ _ _ _

/-- The contraction of two covariant functions in all slots is invariant. -/
theorem Cv.contract {X : Lie N} {dS : SiteData S} {A B : (ι → S × LieIdx N) → T3} (hA : Cv X dS A) (hB : Cv X dS B) (u : Pt ℤ)
    (s : ι → S) : ∑ α : ι → LieIdx N, A (fun r => (dS.shift u (s r), α r)) * B (fun r => (dS.shift u (s r), α r)) =
      ∑ α : ι → LieIdx N, A (fun r => (s r, α r)) * B fun r => (s r, α r) := by
  simp only [hA u s, hB u s]
  refine sum_orth (M := fun β α : ι → LieIdx N => ∏ r, eM X u (dS.pos (s r)) (β r) (α r)) (fun a b => ?_) _ _
  simp only [← Finset.prod_mul_distrib]
  have h1 : ∑ γ : ι → LieIdx N, ∏ r, eM X u (dS.pos (s r)) (a r) (γ r) * eM X u (dS.pos (s r)) (b r) (γ r) =
      ∏ r, ∑ c, eM X u (dS.pos (s r)) (a r) c * eM X u (dS.pos (s r)) (b r) c :=
    (Fintype.prod_sum fun r c => eM X u (dS.pos (s r)) (a r) c * eM X u (dS.pos (s r)) (b r) c).symm
  have h2 : ∀ r, ∑ c, eM X u (dS.pos (s r)) (a r) c * eM X u (dS.pos (s r)) (b r) c = if a r = b r then 1 else 0 := fun r => by
    have := congrFun (congrFun (eM_mul_transpose X u (dS.pos (s r))) (a r)) (b r)
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  rw [h1, Finset.prod_congr rfl fun r _ => h2 r]
  by_cases h : a = b
  · subst h
    simp
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)]

section Joint

variable {b : ℕ}

/-- The translation of a configuration of sites which exchanges the conditions at the slots `a` and `a'`. -/
@[expose] def mvS (b : ℕ) (a a' : ι) (s : ι → JSite) : ι → JSite :=
  fun r => (jointSiteSites b).shift (sCellPt b (s a) - sCellPt b (s a')) (s r)

omit [Fintype ι] [DecidableEq ι] in
theorem mvS_mvS (hb : 0 < b) (a a' : ι) (s : ι → JSite) : mvS b a' a (mvS b a a' s) = s := by
  funext r
  have h : sCellPt b (mvS b a a' s a') - sCellPt b (mvS b a a' s a) = -(sCellPt b (s a) - sCellPt b (s a')) := by
    simp only [mvS, sCellPt_tr hb]
    abel
  show (jointSiteSites b).shift (sCellPt b (mvS b a a' s a') - sCellPt b (mvS b a a' s a)) (mvS b a a' s r) = s r
  rw [h]
  exact (sok_jointSite hb).neg _ _

/-- The sum of `w P` over the configurations with the slot `a` in the cell at the origin. -/
@[expose] def CG (b : ℕ) (a : ι) (w : (ι → JSite) → ℝ) (P : (ι → JSlot N) → T3) : T3 :=
  ∑' s : ι → JSlot N, if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0

/-- Invariance of a function of the sites under the coarse translations. -/
@[expose] def WInv (b : ℕ) (w : (ι → JSite) → ℝ) : Prop := ∀ u s, w (fun r => (jointSiteSites b).shift u (s r)) = w s

theorem CG_sites (a : ι) (w : (ι → JSite) → ℝ) (P : (ι → JSlot N) → T3)
    (h : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0) :
    CG b a w P = ∑' s : ι → JSite, if sCellPt b (s a) = 0 then w s • ∑ α : ι → LieIdx N, P fun r => (s r, α r) else 0 := by
  let E : (ι → JSite) × (ι → LieIdx N) ≃ (ι → JSlot N) := (Equiv.arrowProdEquivProdArrow ι (fun _ => JSite) fun _ => LieIdx N).symm
  have h1 := (Sm.colours (h.comp_inj E.injective)).2
  rw [CG, ← E.tsum_eq]
  refine h1.symm.trans (tsum_congr fun s => ?_)
  show ∑ α : ι → LieIdx N, (if sCellPt b (s a) = 0 then w s • P (fun r => (s r, α r)) else 0) = _
  split_ifs
  · rw [Finset.smul_sum]
  · exact Finset.sum_const_zero

/-- **The cell may be moved from one slot to another.** -/
theorem cell_move (hb : 0 < b) {X : Lie N} {A B : (ι → JSlot N) → T3} (hA : Cv X (jointSiteSites b) A) (hB : Cv X (jointSiteSites b) B)
    {w : (ι → JSite) → ℝ} (hw : WInv b w) (a a' : ι)
    (h : ∀ c, Sm fun s : ι → JSlot N => if sCellPt b (s c).1 = 0 then w (fun r => (s r).1) • (A s * B s) else 0) :
    CG b a w (fun s => A s * B s) = CG b a' w fun s => A s * B s := by
  rw [CG_sites a w _ (h a), CG_sites a' w _ (h a')]
  let E : (ι → JSite) ≃ (ι → JSite) := ⟨mvS b a a', mvS b a' a, mvS_mvS hb a a', mvS_mvS hb a' a⟩
  refine Eq.trans (tsum_congr fun s => ?_) (E.tsum_eq _)
  have h1 : sCellPt b (E s a') = sCellPt b (s a) := by
    show sCellPt b (mvS b a a' s a') = _
    simp only [mvS, sCellPt_tr hb]
    abel
  rw [h1]
  refine if_congr Iff.rfl ?_ rfl
  have h2 := hA.contract hB (sCellPt b (s a) - sCellPt b (s a')) s
  have h3 := hw (sCellPt b (s a) - sCellPt b (s a')) s
  exact (congrArg₂ (· • ·) h3 h2).symm

end Joint

end YMFlow.M3.Proofs.Compare
