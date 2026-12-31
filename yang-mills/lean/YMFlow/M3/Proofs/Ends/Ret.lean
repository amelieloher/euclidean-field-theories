module

public import YMFlow.M3.Proofs.Ends.Func
public import YMFlow.M3.Proofs.Ends.Site
public import YMFlow.M3.Proofs.Ends.FineVert

/-!
# l.ends, helper: sums per cell on a space of retained labels

A density which lives on the image of an embedding of sites has the same sum per cell on the smaller space (`cs_ret`). On the fine lattice the sum over the coarse
cell is `b⁴` times the sum over the cell of one point, for a density which is invariant under the fine translations (`cs_box`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S S₁ : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J : Type}

theorem sm_fin {A : Type} {f : A → T3} {s : Set A} (hs : s.Finite) (h : ∀ a, f a ≠ 0 → a ∈ s) : Sm f :=
  summable_of_hasFiniteSupport (hs.subset fun a ha => h a fun q => ha (by show n3 (f a) = 0; rw [q, n3_zero]))

/-- The embedding of the labels. -/
@[expose] def lz (ι : S₁ → S) (z : I → S₁ × LieIdx N) : I → S × LieIdx N := fun r => (ι (z r).1, (z r).2)

theorem lz_inj {ι : S₁ → S} (hi : Function.Injective ι) : Function.Injective (lz (N := N) (I := I) ι) := fun _ _ e => funext fun r =>
  Prod.ext (hi (congrArg Prod.fst (congrFun e r))) (congrArg (fun p : S × LieIdx N => p.2) (congrFun e r))

/-- **The sum per cell of a density on the retained labels.** -/
theorem cs_ret {ι : S₁ → S} (hi : Function.Injective ι) (k : I) {D : (I → S × LieIdx N) → T3} (h : ∀ g, D g ≠ 0 → ∃ z, lz ι z = g) :
    cs cp k D = cs (fun s => cp (ι s)) k (fun z => D (lz ι z)) ∧ (Sc cp k D ↔ Sc (fun s => cp (ι s)) k fun z => D (lz ι z)) := by
  constructor
  · unfold cs
    exact ((lz_inj hi).tsum_eq (f := fun g : I → S × LieIdx N => if cp (g k).1 = 0 then D g else 0) fun g hg =>
      h g fun q => hg (by simp only [q, ite_self])).symm
  · let j : {z : I → S₁ × LieIdx N // cp (ι (z k).1) = 0} → {g : I → S × LieIdx N // cp (g k).1 = 0} := fun z => ⟨lz ι z.1, z.2⟩
    have hj : Function.Injective j := fun a b e => Subtype.ext (lz_inj hi (congrArg Subtype.val e))
    refine (hj.summable_iff (f := fun g : {g : I → S × LieIdx N // cp (g k).1 = 0} => n3 (D g.1)) fun g hg => ?_).symm
    by_contra q
    obtain ⟨z, hz⟩ := h g.1 fun e => q (by show n3 (D g.1) = 0; rw [e, n3_zero])
    refine hg ⟨⟨z, ?_⟩, Subtype.ext hz⟩
    have := g.2
    rw [← hz] at this
    exact this

/-- The graphs on the retained labels: the line lives there. -/
theorem fC_ret {ι : S₁ → S} (hi : Function.Injective ι) {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3}
    {w : (Fin 2 → S × LieIdx N) → T3} {ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ} {G : (Fin 2 → S × LieIdx N) → T3} (hG : ∀ x, G x ≠ 0 → ∃ z, lz ι z = x) :
    low cp V V' w ψ G = low (fun s => cp (ι s)) (fun z => V (lz ι z)) (fun z => V' (lz ι z)) (fun z => w (lz ι z)) (fun s => ψ fun r => ι (s r))
      fun z => G (lz ι z) := by
  have sp : ∀ {J : Type} (g : J → S × LieIdx N), (∀ r, ∃ p : S₁ × LieIdx N, (ι p.1, p.2) = g r) → ∃ z, lz ι z = g := fun g h => by
    choose z hz using h; exact ⟨z, funext hz⟩
  have one : ∀ x, G x ≠ 0 → ∀ r, ∃ p : S₁ × LieIdx N, (ι p.1, p.2) = x r := fun x hx r => by
    obtain ⟨z, hz⟩ := hG x hx; exact ⟨z r, congrFun hz r⟩
  unfold low
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_)
  · exact (cs_ret hi 0 fun g hg => hG g (right_ne_zero_of_mul hg)).1
  · refine (cs_ret hi (Sum.inl 0 : Fin 2 ⊕ Fin 2) fun g hg => ?_).1
    have h := right_ne_zero_of_mul hg
    refine sp g fun r => ?_
    rcases r with r | r
    · exact one _ (left_ne_zero_of_mul h) r
    · exact one _ (right_ne_zero_of_mul h) r
  · refine (cs_ret hi (Sum.inl 0 : Fin 3 ⊕ Fin 3) fun g hg => ?_).1.trans (cs_congr fun z _ => ?_)
    · have h : L3 ![G, G, G] g ≠ 0 := right_ne_zero_of_mul fun q => hg (by rw [q, smul_zero])
      rw [L3_eq, cons3_0, cons3_1, cons3_2] at h
      have h0 := one _ (left_ne_zero_of_mul (left_ne_zero_of_mul h))
      have h1 := one _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
      have h2 := one _ (right_ne_zero_of_mul h)
      refine sp g fun r => ?_
      rcases r with r | r <;> fin_cases r
      exacts [h0 0, h1 0, h2 0, h0 1, h1 1, h2 1]
    · have e : ∀ a : Fin 3, (![lz ι z (.inl a), lz ι z (.inr a)] : Fin 2 → S × LieIdx N) = lz ι ![z (.inl a), z (.inr a)] := fun a => by
        funext r; fin_cases r <;> rfl
      rw [L3_eq, L3_eq]
      simp only [cons3_0, cons3_1, cons3_2, e]
      rfl

/-! ## The cell of the fine lattice -/

theorem cs_box {b : ℕ} (hb : 0 < b) [Fintype I] [DecidableEq I] (k : I) {D : (I → FLab N) → T3} (hD : Inv linkSites D) (h : Sc (fun e : Link ℤ => e.1) k D)
    (h' : Sc (fun e : Link ℤ => jCellPt b (.inl e)) k D) :
    cs (fun e : Link ℤ => jCellPt b (.inl e)) k D = ((b : ℝ) ^ 4) • cs (fun e : Link ℤ => e.1) k D := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  let f : (I → Link ℤ) → T3 := fun s => ∑ α : I → LieIdx N, D fun r => (s r, α r)
  have hf : ∀ u s, f (fun r => linkSites.shift u (s r)) = f s := hD
  have e1 := (cs_sites h).2
  have s1 := (cs_sites h).1
  have e2 := (cs_sites h').2
  have s2 := (cs_sites h').1
  have hc : ∀ (x : Pt ℤ), (fun i => x i / (b : ℤ)) = (0 : Pt ℤ) ↔ ∃ v : Dir → Fin b, cpt _ v = x := fun x => by
    constructor
    · intro q
      have hx : ∀ i, 0 ≤ x i ∧ x i < b := fun i => by
        have h1 : x i / (b : ℤ) = 0 := congrFun q i
        have h2 := Int.emod_add_mul_ediv (x i) b
        rw [h1, mul_zero, add_zero] at h2
        exact ⟨h2 ▸ Int.emod_nonneg _ hb'.ne', h2 ▸ Int.emod_lt_of_pos _ hb'⟩
      exact ⟨fun i => ⟨(x i).toNat, by have := hx i; omega⟩, funext fun i => Int.toNat_of_nonneg (hx i).1⟩
    · rintro ⟨v, rfl⟩
      funext i
      exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (v i).2)
  let j : (Dir → Fin b) × {s : I → Link ℤ // (s k).1 = 0} → {s : I → Link ℤ // jCellPt b (.inl (s k)) = 0} := fun p =>
    ⟨fun r => linkSites.shift (cpt _ p.1) (p.2.1 r), (hc _).2 ⟨p.1, by show _ = (p.2.1 k).1 + cpt _ p.1; rw [p.2.2, zero_add]⟩⟩
  have hj : Function.Bijective j := by
    constructor
    · intro p q e
      have e' := congrArg Subtype.val e
      have e0 : cpt _ p.1 = cpt _ q.1 := by
        have := congrArg Prod.fst (congrFun e' k)
        have h1 : (p.2.1 k).1 + cpt _ p.1 = (q.2.1 k).1 + cpt _ q.1 := this
        rwa [p.2.2, q.2.2, zero_add, zero_add] at h1
      have e3 : p.1 = q.1 := funext fun i => Fin.ext (Int.ofNat_inj.1 (congrFun e0 i))
      refine Prod.ext e3 (Subtype.ext (funext fun r => ?_))
      have h1 := congrFun e' r
      have h2 : (p.2.1 r).1 + cpt _ p.1 = (q.2.1 r).1 + cpt _ q.1 := congrArg Prod.fst h1
      rw [e0] at h2
      have h3 : (linkSites.shift (cpt _ p.1) (p.2.1 r)).2 = (linkSites.shift (cpt _ q.1) (q.2.1 r)).2 := congrArg (fun e : Link ℤ => e.2) h1
      exact Prod.ext (add_right_cancel h2) h3
    · intro s
      obtain ⟨v, hv⟩ := (hc _).1 s.2
      refine ⟨(v, ⟨fun r => linkSites.shift (-cpt _ v) (s.1 r), by show (s.1 k).1 + -cpt _ v = 0; rw [hv, add_neg_cancel]⟩), Subtype.ext (funext fun r => ?_)⟩
      exact Prod.ext (neg_add_cancel_right _ _) rfl
  have s3 := s2.comp_inj hj.1
  rw [e1, e2, ← (Equiv.ofBijective j hj).tsum_eq]
  refine (Sm.tsum_prod s3).trans ?_
  have e4 : ∀ v : Dir → Fin b, ∑' s : {s : I → Link ℤ // (s k).1 = 0}, f (j (v, s)).1 = ∑' s : {s : I → Link ℤ // (s k).1 = 0}, f s.1 := fun v =>
    tsum_congr fun s => hf (cpt _ v) s.1
  refine (tsum_congr e4).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]

end YMFlow.M3.Proofs.Ends
