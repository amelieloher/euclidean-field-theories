module

public import YMFlow.M3.Proofs.Ends.Site

/-!
# l.ends, helper: the sums of the two-loop functional as sums per cell

The cell of a `LoopSpace` whose labels are sites with a colour index enumerates the labels with the cell point `0` (`CellMap`). So the sums of
(e.functional) are coefficients of the sums `cs`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I P : Type}

/-- The sum per cell through an enumeration of the configurations at which the density is not zero. -/
theorem cs_emb {k : I} {D : (I → S × LieIdx N) → T3} (ι : P → I → S × LieIdx N) (hi : Function.Injective ι) (h0 : ∀ p, cp (ι p k).1 = 0)
    (hr : ∀ g, cp (g k).1 = 0 → D g ≠ 0 → ∃ p, ι p = g) : cs cp k D = ∑' p, D (ι p) ∧ (Sc cp k D → Sm fun p => D (ι p)) := by
  constructor
  · unfold cs
    have h := hi.tsum_eq (f := fun g : I → S × LieIdx N => if cp (g k).1 = 0 then D g else 0) fun g hg => by
      by_cases h : cp (g k).1 = 0
      · exact hr g h fun e => hg (by simp only [e, ite_self])
      · exact absurd (if_neg h) hg
    rw [← h]
    exact tsum_congr fun p => if_pos (h0 p)
  · intro h
    exact Sm.comp_inj h (g := fun p => (⟨ι p, h0 p⟩ : {g : I → S × LieIdx N // cp (g k).1 = 0})) fun p q e => hi (congrArg Subtype.val e)

theorem cs_coef {k : I} {D : (I → S × LieIdx N) → T3} (ι : P → I → S × LieIdx N) (hi : Function.Injective ι) (h0 : ∀ p, cp (ι p k).1 = 0)
    (hr : ∀ g, cp (g k).1 = 0 → D g ≠ 0 → ∃ p, ι p = g) (hS : Sc cp k D) {f : P → ℝ} {n : Fin 3} (hf : ∀ p, f p = D (ι p) n) :
    ∑' p, f p = (cs cp k D) n := by
  obtain ⟨h1, h2⟩ := cs_emb ι hi h0 hr
  rw [h1, T3.tsum_apply (h2 hS).summable]
  exact tsum_congr hf

/-- The cell of a space of labels. -/
structure CellMap {C : Type} (cp : S → Pt ℤ) (c : C → S × LieIdx N) : Prop where
  inj : Function.Injective c
  zero : ∀ p, cp (c p).1 = 0
  surj : ∀ i : S × LieIdx N, cp i.1 = 0 → ∃ p, c p = i

/-- A line as a function of its two labels. -/
@[expose] def ln (G : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ) (x : Fin 2 → S × LieIdx N) : T3 := T3.mk fun m => G m (x 0) (x 1)

section Space

variable {Gp C CG : Type} (Sp : LoopSpace (S × LieIdx N) Gp C CG)

/-- The vertices of a space of labels. -/
@[expose] def spV (x : Fin 3 → S × LieIdx N) : T3 := T3.mk (Sp.phiV 3 x)

@[expose] def spQ (x : Fin 2 ⊕ Fin 2 → S × LieIdx N) : T3 := T3.mk (Sp.phiV 4 ![x (.inl 0), x (.inl 1), x (.inr 0), x (.inr 1)])

@[expose] def spW (x : Fin 2 → S × LieIdx N) : T3 := T3.mk (Sp.wV 2 x)

variable {Sp} {G : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ} (hC : CellMap cp Sp.cell)

include hC

theorem sum_w (hs : ∀ a b, ln G ![a, b] = ln G ![b, a]) (h : Sc cp (0 : Fin 2) fun x => spW Sp x * ln G x) (n : Fin 3) :
    ∑' p : C × (S × LieIdx N), coefProd ![Sp.wV 2 ![Sp.cell p.1, p.2], fun m => G m p.2 (Sp.cell p.1)] n = (qd cp (spW Sp) (ln G)) n := by
  refine cs_coef (fun p : C × (S × LieIdx N) => ![Sp.cell p.1, p.2]) (fun p q e => ?_) (fun p => hC.zero p.1) (fun g hg _ => ?_) h fun p => ?_
  · exact Prod.ext (hC.inj (congrFun e 0)) (congrFun e 1)
  · obtain ⟨c, hc⟩ := hC.surj _ hg
    exact ⟨(c, g 1), by simp only [hc]; exact vec2 g⟩
  · rw [T3.coefProd_two]
    exact congrArg (fun y : T3 => (T3.mk (Sp.wV 2 ![Sp.cell p.1, p.2]) * y) n) (hs p.2 (Sp.cell p.1))

theorem sum_q (h : Sc cp (.inl 0 : Fin 2 ⊕ Fin 2) fun z => spQ Sp z * (ln G (fun r => z (.inl r)) * ln G fun r => z (.inr r))) (n : Fin 3) :
    ∑' p : C × (Fin 3 → S × LieIdx N), coefProd ![Sp.phiV 4 ![Sp.cell p.1, p.2 0, p.2 1, p.2 2], fun m => G m (Sp.cell p.1) (p.2 0),
      fun m => G m (p.2 1) (p.2 2)] n = (qua cp (spQ Sp) (ln G) (ln G)) n := by
  refine cs_coef (fun p : C × (Fin 3 → S × LieIdx N) => Sum.elim ![Sp.cell p.1, p.2 0] ![p.2 1, p.2 2]) (fun p q e => ?_)
    (fun p => hC.zero p.1) (fun g hg _ => ?_) h fun p => ?_
  · refine Prod.ext (hC.inj (congrFun e (.inl 0))) (funext fun r => ?_)
    fin_cases r
    exacts [congrFun e (.inl 1), congrFun e (.inr 0), congrFun e (.inr 1)]
  · obtain ⟨c, hc⟩ := hC.surj _ hg
    refine ⟨(c, ![g (.inl 1), g (.inr 0), g (.inr 1)]), funext fun r => ?_⟩
    rcases r with r | r <;> fin_cases r
    exacts [hc, rfl, rfl, rfl]
  · rw [T3.coefProd_eq_prod, Fin.prod_univ_three, mul_assoc]
    rfl

theorem sum_cub {ψ : (Dir → ℝ) → ℝ} {ψ' : (Fin 3 ⊕ Fin 3 → S) → ℝ} (hψ : ∀ s, ψ' s = ψ (cen dS (fun r => s (.inl r)) - cen dS fun r => s (.inr r)))
    (hp : ∀ i, Sp.pos i = dS.pos i.1) {G₁ G₂ G₃ : Fin 3 → S × LieIdx N → S × LieIdx N → ℝ}
    (h : Sc cp (.inl 0) fun z => ψ' (fun r => (z r).1) • (VV (spV Sp) z * L3 ![ln G₁, ln G₂, ln G₃] z)) (n : Fin 3) :
    Sp.toLoopPhi.cubicGraph ψ G₁ G₂ G₃ n = (cub cp (spV Sp) ψ' ![ln G₁, ln G₂, ln G₃]) n := by
  refine cs_coef (fun p : C × (Fin 5 → S × LieIdx N) => Sum.elim ![Sp.cell p.1, p.2 0, p.2 1] ![p.2 2, p.2 3, p.2 4]) (fun p q e => ?_)
    (fun p => hC.zero p.1) (fun g hg _ => ?_) h fun p => ?_
  · refine Prod.ext (hC.inj (congrFun e (.inl 0))) (funext fun r => ?_)
    fin_cases r
    exacts [congrFun e (.inl 1), congrFun e (.inl 2), congrFun e (.inr 0), congrFun e (.inr 1), congrFun e (.inr 2)]
  · obtain ⟨c, hc⟩ := hC.surj _ hg
    refine ⟨(c, ![g (.inl 1), g (.inl 2), g (.inr 0), g (.inr 1), g (.inr 2)]), funext fun r => ?_⟩
    rcases r with r | r <;> fin_cases r
    exacts [hc, rfl, rfl, rfl, rfl, rfl]
  · unfold LoopPhi.cubicSummand
    simp only [hp]
    rw [T3.smul_apply, hψ, T3.coefProd_eq_prod, Fin.prod_univ_five, L3_eq]
    refine congrArg₂ (· * ·) rfl (congrArg (fun y : T3 => y n) ?_)
    rw [mul_assoc, mul_assoc, ← mul_assoc (T3.mk _) (T3.mk _) (T3.mk _)]
    rfl

end Space

/-- The cell of the joint space. -/
theorem cellMap_joint {b : ℕ} (hb : 0 < b) : CellMap (N := N) (jCellPt b) (jointCell b) where
  inj p q h := by
    obtain ⟨p | p, α⟩ := p <;> obtain ⟨q | q, β⟩ := q <;> simp only [jointCell, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have e : p = q := Prod.ext (funext fun k => Fin.ext (by exact_mod_cast congrFun h1 k)) h2
      rw [e, h3]
    · rw [h.1.2, h.2]
  zero p := by
    obtain ⟨p | p, α⟩ := p
    · funext k
      exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (p.1 k).2)
    · rfl
  surj i h := by
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    obtain ⟨⟨x, d⟩ | ⟨x, d⟩, α⟩ := i
    · have hx : ∀ k, 0 ≤ x k ∧ x k < b := fun k => by
        have h1 : x k / (b : ℤ) = 0 := congrFun h k
        have h2 := Int.emod_add_mul_ediv (x k) b
        rw [h1, mul_zero, add_zero] at h2
        exact ⟨h2 ▸ Int.emod_nonneg _ hb'.ne', h2 ▸ Int.emod_lt_of_pos _ hb'⟩
      refine ⟨(.inl (fun k => ⟨(x k).toNat, by have := hx k; omega⟩, d), α), ?_⟩
      refine Prod.ext (congrArg Sum.inl (Prod.ext (funext fun k => ?_) rfl)) rfl
      exact Int.toNat_of_nonneg (hx k).1
    · exact ⟨(.inr d, α), Prod.ext (congrArg Sum.inr (Prod.ext (Eq.symm h) rfl)) rfl⟩

/-- The cell of one lattice. -/
theorem cellMap_one : CellMap (N := N) (fun e : Link ℤ => e.1) cellF where
  inj _ _ h := Prod.ext (congrArg (fun i : FLab N => i.1.2) h) (congrArg (fun i : FLab N => i.2) h)
  zero _ := rfl
  surj i h := ⟨(i.1.2, i.2), Prod.ext (Prod.ext (Eq.symm h) rfl) rfl⟩

end YMFlow.M3.Proofs.Ends
