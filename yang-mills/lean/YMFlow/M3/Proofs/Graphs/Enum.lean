module

public import YMFlow.Paper.Defs.AppBGraph
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# x.graphs, stage 6a: the sum over the vacuum graphs as a sum over encodings

The pairs of permutations of the vertices and of the slots act on the encodings (`gAct`), the isomorphisms are the
elements of this group, so `symOrder` is the order of a stabiliser and `classCard` that of an orbit and their product is
`n! m!` (`sym_mul_class`). The sum over the pairings is the number of pairings times the sum at one pairing
(`sum_pairings`).
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow Equiv
open scoped Classical

variable {n m : ℕ}

theorem prm_self_inv {α : Type} (e : Perm α) (x : α) : e (e⁻¹ x) = x := e.apply_symm_apply x

theorem prm_inv_self {α : Type} (e : Perm α) (x : α) : e⁻¹ (e x) = x := e.symm_apply_apply x

/-- The image of an encoding under permutations of the vertices and the slots. -/
def gMap (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) : VacGraph n m :=
  (fun v => Γ.1 (p.1⁻¹ v), fun s => p.1 (Γ.2.1 (p.2⁻¹ s)), fun s => p.2 (Γ.2.2 (p.2⁻¹ s)))

theorem isMap_iff (Γ Γ' : VacGraph n m) (p : Perm (Fin n) × Perm (Fin m)) : Γ.IsMap Γ' p ↔ gMap p Γ = Γ' := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun s => ?_) (funext fun s => ?_))
    · have := h1 (p.1⁻¹ v); rw [prm_self_inv] at this; exact this.symm
    · have := h2 (p.2⁻¹ s); rw [prm_self_inv] at this; exact this.symm
    · have := h3 (p.2⁻¹ s); rw [prm_self_inv] at this; exact this.symm
  · rintro rfl
    refine ⟨fun v => ?_, fun s => ?_, fun s => ?_⟩
    · show Γ.1 (p.1⁻¹ (p.1 v)) = _; rw [prm_inv_self]; rfl
    · show p.1 (Γ.2.1 (p.2⁻¹ (p.2 s))) = _; rw [prm_inv_self]; rfl
    · show p.2 (Γ.2.2 (p.2⁻¹ (p.2 s))) = _; rw [prm_inv_self]; rfl

/-- The action on the encodings. -/
@[instance_reducible] def gAct (n m : ℕ) : MulAction (Perm (Fin n) × Perm (Fin m)) (VacGraph n m) where
  smul := gMap
  one_smul _ := rfl
  mul_smul p q Γ := by
    refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun s => ?_) (funext fun s => ?_))
    · show Γ.1 ((p.1 * q.1)⁻¹ v) = Γ.1 (q.1⁻¹ (p.1⁻¹ v)); rw [mul_inv_rev]; rfl
    · show (p.1 * q.1) (Γ.2.1 ((p.2 * q.2)⁻¹ s)) = p.1 (q.1 (Γ.2.1 (q.2⁻¹ (p.2⁻¹ s)))); rw [mul_inv_rev]; rfl
    · show (p.2 * q.2) (Γ.2.2 ((p.2 * q.2)⁻¹ s)) = p.2 (q.2 (Γ.2.2 (q.2⁻¹ (p.2⁻¹ s)))); rw [mul_inv_rev]; rfl

/-- **The orders of the symmetry group and of the isomorphism class.** -/
theorem sym_mul_class (Γ : VacGraph n m) : Γ.classCard * Γ.symOrder = n.factorial * m.factorial := by
  letI := gAct n m
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Perm (Fin n) × Perm (Fin m)) Γ
  have e1 : Γ.classCard = Fintype.card (MulAction.orbit (Perm (Fin n) × Perm (Fin m)) Γ) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun Γ' => ?_)
    exact exists_congr fun p => isMap_iff Γ Γ' p
  have e2 : Γ.symOrder = Fintype.card (MulAction.stabilizer (Perm (Fin n) × Perm (Fin m)) Γ) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => isMap_iff Γ Γ p)
  rw [e1, e2, h, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- The weight of an encoding. -/
theorem weight_eq (Γ : VacGraph n m) (s F : ℝ) :
    s / Γ.symOrder * F / Γ.classCard = (n.factorial * m.factorial : ℝ)⁻¹ * (s * F) := by
  have h : (Γ.classCard : ℝ) * Γ.symOrder = n.factorial * m.factorial := by exact_mod_cast sym_mul_class Γ
  rw [← h, mul_inv]
  ring

/-! ## The pairings -/

/-- The pairings of the slots. -/
def Prs (m : ℕ) : Finset (Fin m → Fin m) := Finset.univ.filter fun f => (∀ s, f (f s) = s) ∧ ∀ s, f s ≠ s

/-- The cycle type of a pairing. -/
theorem cyc_pair (H : Perm (Fin m)) (h1 : ∀ s, H (H s) = s) (h2 : ∀ s, H s ≠ s) :
    H.cycleType = Multiset.replicate (m / 2) 2 := by
  have h3 : H ^ 2 = 1 := Equiv.ext fun s => by rw [sq]; exact h1 s
  have h4 : ∀ c ∈ H.cycleType, c = 2 := fun c hc => by
    have h5 : c ∣ 2 := (Perm.dvd_of_mem_cycleType hc).trans (orderOf_dvd_of_pow_eq_one h3)
    have h6 := Perm.two_le_of_mem_cycleType hc
    exact le_antisymm (Nat.le_of_dvd (by norm_num) h5) h6
  have h7 := Multiset.eq_replicate_of_mem h4
  have h8 : H.cycleType.sum = m := by
    rw [Perm.sum_cycleType]
    have : H.support = Finset.univ := Finset.eq_univ_of_forall fun s => Perm.mem_support.2 (h2 s)
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [h7, Multiset.sum_replicate, smul_eq_mul] at h8
  rw [h7]
  congr 1
  omega

/-- The number of pairings of `2l` slots. -/
theorem card_prs (l : ℕ) (hl : 0 < l) : (Prs (2 * l)).card * (2 ^ l * l.factorial) = (2 * l).factorial := by
  have e : (Prs (2 * l)).card =
      (Finset.univ.filter fun g : Perm (Fin (2 * l)) => g.cycleType = Multiset.replicate l 2).card := by
    symm
    refine Finset.card_bij (fun g _ => (g : Fin (2 * l) → Fin (2 * l))) (fun g hg => ?_) (fun g _ g' _ h => Equiv.coe_fn_injective h)
      fun f hf => ?_
    · have hg := (Finset.mem_filter.1 hg).2
      have h1 : g ^ 2 = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hg, Multiset.lcm_dvd]
        exact fun c hc => (Multiset.eq_of_mem_replicate hc).dvd
      have h2 : g.support.card = 2 * l := by
        rw [← Perm.sum_cycleType, hg, Multiset.sum_replicate, smul_eq_mul, mul_comm]
      have h3 : g.support = Finset.univ := Finset.eq_univ_of_card _ (by rw [h2, Fintype.card_fin])
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s => ?_, fun s => ?_⟩
      · have := congrArg (fun P : Perm (Fin (2 * l)) => P s) h1
        rwa [sq] at this
      · exact Perm.mem_support.1 (by rw [h3]; exact Finset.mem_univ s)
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hf
      refine ⟨⟨f, f, h1, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cyc_pair _ h1 h2, Nat.mul_div_cancel_left _ (by norm_num)]
  have h := Perm.card_of_cycleType_mul_eq (Fin (2 * l)) (Multiset.replicate l 2)
  rw [if_pos ⟨by rw [Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul, mul_comm], fun a ha =>
    (Multiset.eq_of_mem_replicate ha).ge⟩, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul, mul_comm l 2, Nat.sub_self,
    Multiset.prod_replicate, Multiset.toFinset_replicate, if_neg hl.ne', Finset.prod_singleton, Multiset.count_replicate_self,
    Nat.factorial_zero, one_mul] at h
  rw [e, ← h]

/-- All pairings are conjugate. -/
theorem prs_conj {f g : Fin m → Fin m} (hf : f ∈ Prs m) (hg : g ∈ Prs m) : ∃ τ : Perm (Fin m), ∀ s, g (τ s) = τ (f s) := by
  obtain ⟨-, hf1, hf2⟩ := Finset.mem_filter.1 hf
  obtain ⟨-, hg1, hg2⟩ := Finset.mem_filter.1 hg
  let F : Perm (Fin m) := ⟨f, f, hf1, hf1⟩
  let G : Perm (Fin m) := ⟨g, g, hg1, hg1⟩
  have hc : F.cycleType = G.cycleType := by rw [cyc_pair F hf1 hf2, cyc_pair G hg1 hg2]
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 hc)
  refine ⟨τ, fun s => ?_⟩
  have h1 : τ (F (τ⁻¹ (τ s))) = G (τ s) := congrArg (fun P : Perm (Fin m) => P (τ s)) hτ
  rw [prm_inv_self] at h1
  exact h1.symm

/-- **The sum over the pairings** of a function invariant under the permutations of the slots. -/
theorem sum_pairings {f₀ : Fin m → Fin m} (h₀ : f₀ ∈ Prs m) (F : VacGraph n m → ℝ)
    (hF : ∀ (Γ : VacGraph n m) (τ : Perm (Fin m)), Γ.2.2 ∈ Prs m → F (gMap (1, τ) Γ) = F Γ) (κ : Fin n → VKind) :
    ∑ σ : Fin m → Fin n, ∑ f ∈ Prs m, F (κ, σ, f) = (Prs m).card * ∑ σ : Fin m → Fin n, F (κ, σ, f₀) := by
  rw [Finset.sum_comm]
  have h : ∀ f ∈ Prs m, ∑ σ : Fin m → Fin n, F (κ, σ, f) = ∑ σ : Fin m → Fin n, F (κ, σ, f₀) := fun f hf => by
    obtain ⟨τ, hτ⟩ := prs_conj hf h₀
    rw [← (Equiv.arrowCongr τ (Equiv.refl (Fin n))).sum_comp fun σ => F (κ, σ, f₀)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hF (κ, σ, f) τ hf]
    refine congrArg F (Prod.ext rfl (Prod.ext rfl (funext fun s => ?_)))
    show τ (f (τ⁻¹ s)) = f₀ s
    rw [← hτ, prm_self_inv]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

end YMFlow.M3.Proofs.Graphs
