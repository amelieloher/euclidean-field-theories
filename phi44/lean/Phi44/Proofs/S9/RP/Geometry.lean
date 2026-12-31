module

public import Phi44.Defs.S7.Torus

/-! The two halves of an even torus and the nearest-neighbour bonds between them. -/

namespace Phi44.Proofs.RP

variable {N : ℕ} [NeZero N]

@[expose] public def reflect (k : Fin 4) (x : TorusSite N) : TorusSite N :=
  fun i => if i = k then 1 - x i else x i

@[expose] public def pos (k : Fin 4) (x : TorusSite N) : Prop :=
  1 ≤ (x k).val ∧ (x k).val ≤ N / 2

public instance (k : Fin 4) (x : TorusSite N) : Decidable (pos k x) :=
  by
    unfold pos
    infer_instance

omit [NeZero N] in
public theorem reflect_involutive (k : Fin 4) : Function.Involutive (reflect (N := N) k) := by
  intro x
  funext i
  by_cases hi : i = k
  · simp [reflect, hi]
  · simp [reflect, hi]

private theorem length_gt_one (h : Even N) : 1 < N := by
  obtain ⟨m, hm⟩ := h
  have hn := NeZero.ne N
  omega

private theorem val_reflect (hN : Even N) (a : ZMod N) (ha : 1 < a.val) :
    (1 - a).val = N + 1 - a.val := by
  have hv := ZMod.val_lt a
  have hN' := length_gt_one hN
  have he : (N + 1 - a.val : ℕ) + a.val = N + 1 := by omega
  have he' := congrArg (fun n : ℕ => (n : ZMod N)) he
  push_cast at he'
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val] at he'
  rw [show (1 - a : ZMod N) = ((N + 1 - a.val : ℕ) : ZMod N) by exact sub_eq_of_eq_add he'.symm]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

public theorem pos_reflect (hN : Even N) (k : Fin 4) (x : TorusSite N) :
    pos k (reflect k x) ↔ ¬ pos k x := by
  have hN' := length_gt_one hN
  obtain ⟨m, hm⟩ := hN
  have hv := ZMod.val_lt (x k)
  simp [pos, reflect]
  rcases Nat.lt_trichotomy (x k).val 1 with h | h | h
  · have hx : x k = 0 := (ZMod.val_eq_zero _).mp (by omega)
    rw [hx, sub_zero, ZMod.val_zero, ZMod.val_one'' (Nat.ne_of_gt hN')]
    omega
  · have hx : x k = 1 := by
      apply ZMod.val_injective N
      rw [h, ZMod.val_one'' (Nat.ne_of_gt hN')]
    rw [hx, sub_self, ZMod.val_zero, ZMod.val_one'' (Nat.ne_of_gt hN')]
    omega
  · rw [val_reflect ⟨m, hm⟩ _ h]
    omega

omit [NeZero N] in
public theorem reflect_add (k j : Fin 4) (x : TorusSite N) :
    reflect k (x + unitSite j) =
      if j = k then reflect k x - unitSite j else reflect k x + unitSite j := by
  funext i
  by_cases hj : j = k
  · subst j
    by_cases hi : i = k
    · simp [reflect, unitSite, hi]
    · simp [reflect, unitSite, hi]
  · by_cases hi : i = k
    · subst i
      simp [reflect, unitSite, hj]
    · simp [reflect, hi, hj]

omit [NeZero N] in
public theorem reflect_sub (k j : Fin 4) (x : TorusSite N) :
    reflect k (x - unitSite j) =
      if j = k then reflect k x + unitSite j else reflect k x - unitSite j := by
  have he := reflect_add k j (x - unitSite j)
  rw [sub_add_cancel] at he
  split_ifs at he ⊢ with hj
  · exact eq_add_of_sub_eq he.symm
  · exact eq_sub_of_add_eq he.symm

/-- A forward bond that changes halves joins a site to its reflection. -/
public theorem crossing_add (hN : Even N) (k j : Fin 4) (x : TorusSite N)
    (hc : ¬ (pos k x ↔ pos k (x + unitSite j))) :
    x + unitSite j = reflect k x := by
  have hN' := length_gt_one hN
  by_cases hj : j = k
  · subst j
    have hu : (x + (unitSite k : TorusSite N)) k = x k + 1 := by simp [unitSite]
    have hv := ZMod.val_lt (x k)
    have hv1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (Nat.ne_of_gt hN')
    have hs : (x k).val = 0 ∨ (x k).val = N / 2 := by
      unfold pos at hc
      rw [hu, ZMod.val_add, hv1] at hc
      by_cases hl : (x k).val + 1 < N
      · rw [Nat.mod_eq_of_lt hl] at hc
        omega
      · have : (x k).val + 1 = N := by omega
        rw [this, Nat.mod_self] at hc
        omega
    funext i
    by_cases hi : i = k
    · subst i
      rw [hu]
      simp [reflect]
      have hd : x k + x k = 0 := by
        rcases hs with hs | hs
        · rw [(ZMod.val_eq_zero _).mp hs, add_zero]
        · obtain ⟨m, hm⟩ := hN
          have hd : (x k).val + (x k).val = N := by omega
          rw [← ZMod.natCast_zmod_val (x k), ← Nat.cast_add, hd, ZMod.natCast_self]
      calc
        x k + 1 = (1 - x k) + (x k + x k) := by ring
        _ = 1 - x k := by rw [hd, add_zero]
    · simp [reflect, unitSite, hi]
  · exfalso
    apply hc
    have he : (x + (unitSite j : TorusSite N)) k = x k := by
      simp [unitSite, Pi.single_eq_of_ne (Ne.symm hj)]
    simp only [pos, he]

public theorem crossing_sub (hN : Even N) (k j : Fin 4) (x : TorusSite N)
    (hc : ¬ (pos k x ↔ pos k (x - unitSite j))) :
    x - unitSite j = reflect k x := by
  have he := crossing_add hN k j (x - unitSite j) (by rwa [sub_add_cancel, iff_comm])
  rw [sub_add_cancel] at he
  have hr := congrArg (reflect k) he
  rw [reflect_involutive k (x - unitSite j)] at hr
  exact hr.symm

end Phi44.Proofs.RP
