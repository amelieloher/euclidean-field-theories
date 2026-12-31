module

public import YMFlow.M3.Proofs.Retained.TrAlg

/-!
# x.retained, stage C4: the first and second derivatives of the one-loop energy in a ring with a trace

`T.e1 G M S E = tr(GS) - 2tr(ME)` and its derivative `T.e2` in a second direction `(S', E')`, where the pair moves by `-GS'G`, `-ME'M`. Both do
not depend on the pair on shell (`pair_indep`, `pair_indep2`), and in a gauge direction the second one is `-2tr B₂` (`pair_gauge2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained.TrR

open TrivSqZeroExt

variable {R A : Type} [Ring R] [AddCommGroup A] (T : TrR R A)

/-- The first derivative of the one-loop energy. -/
def e1 (G M S E : R) : A := T.tr (G * S) - (T.tr (M * E) + T.tr (M * E))

/-- The second derivative of the one-loop energy. -/
def e2 (G M S E S' E' S2 E2 : R) : A :=
  T.tr (G * S2) - T.tr (G * S' * G * S) - (T.tr (M * E2) - T.tr (M * E' * M * E) + (T.tr (M * E2) - T.tr (M * E' * M * E)))

variable {T}

/-- `a + sb`. -/
def ds (a b : R) : TrivSqZeroExt R R := inl a + inr b

theorem ds_fst (a b : R) : (ds a b).fst = a := by simp [ds]

theorem ds_snd (a b : R) : (ds a b).snd = b := by simp [ds]

omit [Ring R] in
theorem ds_ext {x y : TrivSqZeroExt R R} (h : x.fst = y.fst) (h' : x.snd = y.snd) : x = y := TrivSqZeroExt.ext h h'

theorem ds_mul (a b c d : R) : ds a b * ds c d = ds (a * c) (a * d + b * c) := by
  refine ds_ext ?_ ?_
  · rw [ds_fst]; show (ds a b).fst * (ds c d).fst = _; rw [ds_fst, ds_fst]
  · rw [ds_snd]; show (ds a b).fst * (ds c d).snd + (ds a b).snd * (ds c d).fst = _; rw [ds_fst, ds_snd, ds_fst, ds_snd]

theorem ds_add (a b c d : R) : ds a b + ds c d = ds (a + c) (b + d) := by
  refine ds_ext ?_ ?_
  · rw [ds_fst, fst_add, ds_fst, ds_fst]
  · rw [ds_snd, snd_add, ds_snd, ds_snd]

theorem ds_neg (a b : R) : -ds a b = ds (-a) (-b) := by
  refine ds_ext ?_ ?_
  · rw [ds_fst, fst_neg, ds_fst]
  · rw [ds_snd, snd_neg, ds_snd]

theorem ds_st (a b : R) : T.dual.st (ds a b) = ds (T.st a) (T.st b) := by
  show ds (T.st (ds a b).fst) (T.st (ds a b).snd) = _
  rw [ds_fst, ds_snd]

theorem ds_mem {a b : R} (ha : a ∈ T.I) (hb : b ∈ T.I) : ds a b ∈ T.dual.I := by
  show (ds a b).fst ∈ T.I ∧ (ds a b).snd ∈ T.I
  rw [ds_fst, ds_snd]; exact ⟨ha, hb⟩

theorem ds_tr (a b : R) : T.dual.tr (ds a b) = T.tr b := by
  show T.tr (ds a b).snd = _
  rw [ds_snd]

variable {p q K D G M G' M' S E S' E' S2 E2 B B2 C : R}

/-- **The pair at first order in a background.** -/
theorem Pair.ds (hp : T.st p = p) (hpp : p * p = p) (h : T.Pair p q K D G M) (hS : T.st S = S) (hpS : p * S = S) (hpE : p * E = E)
    (hEq : E * q = E) (hSD : S * D = -(K * E)) :
    T.dual.Pair (ds p 0) (ds q 0) (ds K S) (ds D E) (ds G (-(G * S * G))) (ds M (-(M * E * M))) := by
  have hSp : S * p = S := by
    have := congrArg T.st hpS; rwa [T.st_mul, hS, hp] at this
  have hGK : G * K = p - D * M := eq_sub_of_add_eq h.gk
  have := hpp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ds_st, h.g, map_neg, T.st_mul, T.st_mul, h.g, hS]; congr 2; noncomm_ring
  · rw [ds_mul, ds_mul, ds_add, h.gk]
    have e : G * S + -(G * S * G) * K + (D * -(M * E * M) + E * M) = 0 := by
      have e1 : G * S * G * K = G * S - G * (S * D) * M := by
        calc _ = G * S * (G * K) := by noncomm_ring
          _ = G * (S * p) - G * (S * D) * M := by rw [hGK]; noncomm_ring
          _ = _ := by rw [hSp]
      have e2 : D * (M * E * M) = E * M - G * K * E * M := by
        calc _ = D * M * E * M := by noncomm_ring
          _ = (p - G * K) * E * M := by rw [← h.gk]; noncomm_ring
          _ = p * E * M - G * K * E * M := by noncomm_ring
          _ = _ := by rw [hpE]
      rw [neg_mul, mul_neg, e1, e2, hSD]; noncomm_ring
    rw [e]
  · rw [ds_mul, h.md]
    have e : M * E + -(M * E * M) * D = 0 := by
      have : M * E * M * D = M * (E * q) := by rw [← h.md]; noncomm_ring
      rw [neg_mul, this, hEq, add_neg_cancel]
    rw [e]
  · rw [ds_mul, h.pg, zero_mul, add_zero, mul_neg, ← mul_assoc, ← mul_assoc, h.pg]
  · rw [ds_mul, h.qm, zero_mul, add_zero, mul_neg, ← mul_assoc, ← mul_assoc, h.qm]

theorem e2_eq (hS : S ∈ T.I) (hS2 : S2 ∈ T.I) (hE : E ∈ T.I) (hE2 : E2 ∈ T.I) :
    T.e2 G M S E S' E' S2 E2 = T.dual.e1 (ds G (-(G * S' * G))) (ds M (-(M * E' * M))) (ds S S2) (ds E E2) := by
  unfold e1 e2
  rw [ds_mul, ds_mul, ds_tr, ds_tr, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    T.tr_sub (T.mul_l _ _ hS2) (T.mul_l _ _ hS), T.tr_sub (T.mul_l _ _ hE2) (T.mul_l _ _ hE)]

/-- **The second derivative does not depend on the pair.** -/
theorem pair_indep2 (hp : T.st p = p) (hpp : p * p = p) (hK : T.st K = K) (h : T.Pair p q K D G M) (h' : T.Pair p q K D G' M')
    (hS : S ∈ T.I) (hSs : T.st S = S) (hE : E ∈ T.I) (hpE : p * E = E) (hSD : S * D = -(K * E))
    (hSs' : T.st S' = S') (hpS' : p * S' = S') (hpE' : p * E' = E') (hEq' : E' * q = E') (hSD' : S' * D = -(K * E'))
    (hS2 : S2 ∈ T.I) (hSs2 : T.st S2 = S2) (hE2 : E2 ∈ T.I) (hpE2 : p * E2 = E2)
    (hSD2 : S2 * D + S * E' + S' * E + K * E2 = 0) :
    T.e2 G M S E S' E' S2 E2 = T.e2 G' M' S E S' E' S2 E2 := by
  rw [e2_eq hS hS2 hE hE2, e2_eq hS hS2 hE hE2]
  refine pair_indep (T := T.dual) (p := ds p 0) (q := ds q 0) (K := ds K S') (D := ds D E') ?_ ?_ (h.ds hp hpp hSs' hpS' hpE' hEq' hSD')
    (h'.ds hp hpp hSs' hpS' hpE' hEq' hSD') (ds_mem hS hS2) ?_ (ds_mem hE hE2) ?_ ?_
  · rw [ds_st, hp, map_zero]
  · rw [ds_st, hK, hSs']
  · rw [ds_st, hSs, hSs2]
  · rw [ds_mul, hpE, hpE2, zero_mul, add_zero]
  · rw [ds_mul, ds_mul, ds_neg, hSD]
    congr 1
    rw [eq_neg_iff_add_eq_zero, ← hSD2]
    abel

/-- **The second derivative in a gauge direction.** -/
theorem pair_gauge2 (hp : T.st p = p) (hpp : p * p = p) (hK : T.st K = K) (h : T.Pair p q K D G M)
    (hSs' : T.st S' = S') (hpS' : p * S' = S') (hpE' : p * E' = E') (hEq' : E' * q = E') (hSD' : S' * D = -(K * E'))
    (hB : B ∈ T.I) (hpB : p * B = B) (hB2 : B2 ∈ T.I) (hpB2 : p * B2 = B2) (hC : C ∈ T.I) (hqC : q * C = C)
    (hS : S = -(K * B + T.st B * K)) (hE : E = B * D + D * C)
    (hS2 : S2 = -(K * B2 + S' * B + (T.st B * S' + T.st B2 * K))) (hE2 : E2 = B * E' + B2 * D + E' * C) :
    T.e2 G M S E S' E' S2 E2 = -(T.tr B2 + T.tr B2) := by
  have i1 : S ∈ T.I := by
    rw [hS]; exact T.I.neg_mem (T.I.add_mem (T.mul_l _ _ hB) (T.mul_r _ _ (T.st_mem _ hB)))
  have i2 : E ∈ T.I := by rw [hE]; exact T.I.add_mem (T.mul_r _ _ hB) (T.mul_l _ _ hC)
  have i3 : S2 ∈ T.I := by
    rw [hS2]
    exact T.I.neg_mem (T.I.add_mem (T.I.add_mem (T.mul_l _ _ hB2) (T.mul_l _ _ hB))
      (T.I.add_mem (T.mul_r _ _ (T.st_mem _ hB)) (T.mul_r _ _ (T.st_mem _ hB2))))
  have i4 : E2 ∈ T.I := by
    rw [hE2]; exact T.I.add_mem (T.I.add_mem (T.mul_r _ _ hB) (T.mul_r _ _ hB2)) (T.mul_l _ _ hC)
  rw [e2_eq i1 i3 i2 i4]
  refine (pair_gauge (T := T.dual) (p := ds p 0) (q := ds q 0) (K := ds K S') (D := ds D E') (B := ds B B2) (C := ds C 0) ?_
    (h.ds hp hpp hSs' hpS' hpE' hEq' hSD') (ds_mem hB hB2) ?_ (ds_mem hC T.I.zero_mem) ?_ ?_ ?_ ?_).trans ?_
  · rw [ds_st, hK, hSs']
  · rw [ds_mul, hpB, hpB2, zero_mul, add_zero]
  · rw [ds_mul, hqC, mul_zero, zero_mul, add_zero]
  · rw [ds_tr, T.tr_zero]
  · rw [ds_st, ds_mul, ds_mul, ds_add, ds_neg, hS, hS2]
  · rw [ds_mul, ds_mul, ds_add, hE, hE2, mul_zero, zero_add]
  · rw [ds_tr]

/-- The two directions may be exchanged. -/
theorem e2_symm (hS : S ∈ T.I) (hE : E ∈ T.I) : T.e2 G M S E S' E' S2 E2 = T.e2 G M S' E' S E S2 E2 := by
  have k : ∀ {G S S' : R}, S ∈ T.I → T.tr (G * S' * G * S) = T.tr (G * S * G * S') := fun {G S S'} hS => by
    have e : G * S * G * S' = G * S * (G * S') := by noncomm_ring
    rw [e, T.tr_comm _ _ (T.mul_l _ _ hS)]
    congr 1; noncomm_ring
  unfold e2
  rw [k hS, k hE]

end YMFlow.M3.Proofs.Retained.TrR
