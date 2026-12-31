module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Abel

/-!
# x.retained, stage C1: the trace identities in a ring with a trace ideal

`TrR R A`: an additive anti-automorphism `st`, a two-sided ideal `I` and a trace `tr` on `I` with values in `A`. A pair `(G, M)` for `(K, D)`
satisfies `GK + DM = p`, `MD = q`. If `SD = -KE`, the number `tr(GS) - 2tr(ME)` does not depend on the pair (`pair_indep`); in the direction
of a gauge transformation it is `-2tr B` (`pair_gauge`). Both hold over the dual numbers (`TrR.dual`), which gives the second derivatives.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

/-- A ring with a trace on an ideal. -/
structure TrR (R A : Type) [Ring R] [AddCommGroup A] where
  st : R →+ R
  st_mul : ∀ a b, st (a * b) = st b * st a
  I : AddSubgroup R
  mul_l : ∀ a b, b ∈ I → a * b ∈ I
  mul_r : ∀ a b, a ∈ I → a * b ∈ I
  st_mem : ∀ a, a ∈ I → st a ∈ I
  tr : R → A
  tr_add : ∀ a b, a ∈ I → b ∈ I → tr (a + b) = tr a + tr b
  tr_comm : ∀ a b, a ∈ I → tr (a * b) = tr (b * a)
  tr_st : ∀ a, a ∈ I → tr (st a) = tr a

namespace TrR

variable {R A : Type} [Ring R] [AddCommGroup A] (T : TrR R A)

theorem tr_zero : T.tr 0 = 0 := by
  have h := T.tr_add 0 0 T.I.zero_mem T.I.zero_mem
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem tr_neg {a : R} (ha : a ∈ T.I) : T.tr (-a) = -T.tr a := by
  have h := T.tr_add a (-a) ha (T.I.neg_mem ha)
  rw [add_neg_cancel, T.tr_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem tr_sub {a b : R} (ha : a ∈ T.I) (hb : b ∈ T.I) : T.tr (a - b) = T.tr a - T.tr b := by
  rw [sub_eq_add_neg, T.tr_add _ _ ha (T.I.neg_mem hb), T.tr_neg hb, sub_eq_add_neg]

/-- A pair of `(K, D)`. -/
structure Pair (p q K D G M : R) : Prop where
  g : T.st G = G
  gk : G * K + D * M = p
  md : M * D = q
  pg : p * G = G
  qm : q * M = M

variable {T} {p q K D G M G' M' S E B C : R}

/-- **The change of the pair.** -/
theorem pair_indep (hp : T.st p = p) (hK : T.st K = K) (h : T.Pair p q K D G M) (h' : T.Pair p q K D G' M') (hS : S ∈ T.I)
    (hSs : T.st S = S) (hE : E ∈ T.I) (hpE : p * E = E) (hSD : S * D = -(K * E)) :
    T.tr (G * S) - (T.tr (M * E) + T.tr (M * E)) = T.tr (G' * S) - (T.tr (M' * E) + T.tr (M' * E)) := by
  have gp : ∀ {G M}, T.Pair p q K D G M → G * p = G := fun h => by
    have := congrArg T.st h.pg; rwa [T.st_mul, hp, h.g] at this
  have kg : K * G + T.st M * T.st D = p := by
    have := congrArg T.st h.gk; rwa [map_add, T.st_mul, T.st_mul, hK, h.g, hp] at this
  have e1 : G' = G - D * M' * G + G' * T.st M * T.st D := by
    calc G' = G' * (K * G + T.st M * T.st D) := by rw [kg, gp h']
      _ = (G' * K + D * M') * G - D * M' * G + G' * T.st M * T.st D := by noncomm_ring
      _ = _ := by rw [h'.gk, h.pg]
  have m1 : D * M' * G * S ∈ T.I := T.mul_l _ _ hS
  have m2 : G' * T.st M * T.st D * S ∈ T.I := T.mul_l _ _ hS
  -- the two products with `SD`
  have key : ∀ {G₁ M₁ M₂ : R}, G₁ * K = p - D * M₁ → M₁ * D = q → M₂ * D = q → q * M₁ = M₁ →
      T.tr (S * D * (M₂ * G₁)) = T.tr (M₁ * E) - T.tr (M₂ * E) := fun {G₁ M₁ M₂} a b c d => by
    have i1 : E * (M₂ * G₁) ∈ T.I := T.mul_r _ _ hE
    have e : E * (M₂ * G₁) * K = E * (M₂ * p) - E * M₁ := by
      calc _ = E * M₂ * (G₁ * K) := by noncomm_ring
        _ = E * (M₂ * p) - E * ((M₂ * D) * M₁) := by rw [a]; noncomm_ring
        _ = _ := by rw [c, d]
    have e2 : T.tr (E * (M₂ * p)) = T.tr (M₂ * E) := by
      rw [T.tr_comm _ _ hE, mul_assoc, hpE]
    rw [hSD, neg_mul, mul_assoc, T.tr_neg (T.mul_l _ _ i1), ← T.tr_comm _ _ i1, e, T.tr_sub (T.mul_r _ _ hE) (T.mul_r _ _ hE), e2,
      T.tr_comm _ _ hE]
    abel
  have k1 := key (G₁ := G) (M₁ := M) (M₂ := M') (eq_sub_of_add_eq h.gk) h.md h'.md h.qm
  have k2 := key (G₁ := G') (M₁ := M') (M₂ := M) (eq_sub_of_add_eq h'.gk) h'.md h.md h'.qm
  have t1 : T.tr (D * M' * G * S) = T.tr (S * D * (M' * G)) := by
    rw [← T.tr_comm _ _ hS]; congr 1; noncomm_ring
  have t2 : T.tr (G' * T.st M * T.st D * S) = T.tr (S * D * (M * G')) := by
    have e : T.st (S * D * (M * G')) = G' * T.st M * T.st D * S := by
      simp only [T.st_mul, hSs, h'.g]; noncomm_ring
    rw [← e, T.tr_st _ (T.mul_r _ _ (T.mul_r _ _ hS))]
  have e3 : G' * S = G * S - D * M' * G * S + G' * T.st M * T.st D * S := by
    nth_rewrite 1 [e1]; noncomm_ring
  rw [e3, T.tr_add _ _ (T.I.sub_mem (T.mul_l _ _ hS) m1) m2, T.tr_sub (T.mul_l _ _ hS) m1, t1, t2, k1, k2]
  abel

/-- **The direction of a gauge transformation.** -/
theorem pair_gauge (hK : T.st K = K) (h : T.Pair p q K D G M) (hB : B ∈ T.I) (hpB : p * B = B) (hC : C ∈ T.I) (hqC : q * C = C)
    (hC0 : T.tr C = 0) (hS : S = -(K * B + T.st B * K)) (hE : E = B * D + D * C) :
    T.tr (G * S) - (T.tr (M * E) + T.tr (M * E)) = -(T.tr B + T.tr B) := by
  have hBs := T.st_mem _ hB
  have a1 : T.tr (G * K * B) = T.tr B - T.tr (D * M * B) := by
    rw [eq_sub_of_add_eq h.gk, sub_mul, hpB, T.tr_sub hB (T.mul_l _ _ hB)]
  have a2 : T.tr (G * T.st B * K) = T.tr (G * K * B) := by
    have e : T.st (K * B * G) = G * T.st B * K := by simp only [T.st_mul, hK, h.g]; noncomm_ring
    rw [← e, T.tr_st _ (T.mul_r _ _ (T.mul_l _ _ hB)), T.tr_comm _ _ (T.mul_l _ _ hB), mul_assoc]
  have a3 : T.tr (M * (B * D)) = T.tr (D * M * B) := by
    rw [← mul_assoc, T.tr_comm _ _ (T.mul_l _ _ hB), mul_assoc]
  have a4 : T.tr (M * (D * C)) = 0 := by rw [← mul_assoc, h.md, hqC, hC0]
  have b1 : T.tr (G * S) = -(T.tr (G * K * B) + T.tr (G * T.st B * K)) := by
    have e : G * S = -(G * K * B + G * T.st B * K) := by rw [hS]; noncomm_ring
    have i1 : G * T.st B * K ∈ T.I := T.mul_r _ _ (T.mul_l _ _ hBs)
    rw [e, T.tr_neg (T.I.add_mem (T.mul_l _ _ hB) i1), T.tr_add _ _ (T.mul_l _ _ hB) i1]
  have b2 : T.tr (M * E) = T.tr (D * M * B) := by
    rw [hE, mul_add, T.tr_add _ _ (T.mul_l _ _ (T.mul_r _ _ hB)) (T.mul_l _ _ (T.mul_l _ _ hC)), a3, a4, add_zero]
  rw [b1, b2, a2, a1]
  abel

/-! ## Dual numbers -/

variable (T) in
/-- The dual numbers: the trace is that of the coefficient of `s`. -/
def dual : TrR (TrivSqZeroExt R R) A where
  st := { toFun := fun x => TrivSqZeroExt.inl (T.st x.fst) + TrivSqZeroExt.inr (T.st x.snd)
          map_zero' := by ext <;> simp
          map_add' := fun x y => by ext <;> simp }
  st_mul a b := by ext <;> simp [T.st_mul, add_comm]
  I := { carrier := {x | x.fst ∈ T.I ∧ x.snd ∈ T.I}
         zero_mem' := ⟨T.I.zero_mem, T.I.zero_mem⟩
         add_mem' := fun ha hb => ⟨T.I.add_mem ha.1 hb.1, T.I.add_mem ha.2 hb.2⟩
         neg_mem' := fun ha => ⟨T.I.neg_mem ha.1, T.I.neg_mem ha.2⟩ }
  mul_l a b hb := ⟨T.mul_l _ _ hb.1, T.I.add_mem (T.mul_l _ _ hb.2) (T.mul_l _ _ hb.1)⟩
  mul_r a b ha := ⟨T.mul_r _ _ ha.1, T.I.add_mem (T.mul_r _ _ ha.1) (T.mul_r _ _ ha.2)⟩
  st_mem a ha := by
    refine ⟨?_, ?_⟩
    · simpa using T.st_mem _ ha.1
    · simpa using T.st_mem _ ha.2
  tr x := T.tr x.snd
  tr_add a b ha hb := T.tr_add _ _ ha.2 hb.2
  tr_comm a b ha := by
    show T.tr (a.fst * b.snd + a.snd * b.fst) = T.tr (b.fst * a.snd + b.snd * a.fst)
    rw [T.tr_add _ _ (T.mul_r _ _ ha.1) (T.mul_r _ _ ha.2), T.tr_add _ _ (T.mul_l _ _ ha.2) (T.mul_l _ _ ha.1), T.tr_comm _ _ ha.1,
      T.tr_comm _ _ ha.2, add_comm]
  tr_st a ha := by
    show T.tr (TrivSqZeroExt.inl (T.st a.fst) + TrivSqZeroExt.inr (T.st a.snd) : TrivSqZeroExt R R).snd = _
    simpa using T.tr_st _ ha.2

end TrR

end YMFlow.M3.Proofs.Retained
