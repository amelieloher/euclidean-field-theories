module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Defs.Spins
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# GapParallel: descendants along one axis

P2:L5798. On the actual grid the parent map acts coordinatewise. In each coordinate the
descendants of one terminal site form an interval of the microscopic period of length between
`L ^ J` and `2 L ^ J`. The intervals are read on an integer lift, so that they may cross the cut.
-/

public section

namespace SigmaModel.GapParallel

open Compact Cal

/-- The parent of a coordinate after `k` observations. -/
@[expose] def coarse (L : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => axisIndex L (r k) (coarse L r k x)

/-- The first microscopic descendant of a coordinate of level `k`. -/
@[expose] def start (L : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => start L r k (axisStart L (r k) y)

theorem axisIndex_lt_iff {L : ℕ} (hL : 0 < L) (r x y : ℕ) :
    axisIndex L r x < y ↔ x < axisStart L r y := by
  unfold axisIndex axisStart
  split_ifs with h
  · rw [Nat.div_lt_iff_lt_mul (show 0 < L + 1 by omega)]
    rcases le_total y r with hy | hy
    · rw [min_eq_left hy, mul_comm, Nat.add_mul, one_mul]
    · rw [min_eq_right hy]
      have h1 : L * r ≤ L * y := Nat.mul_le_mul_left L hy
      have h2 : (L + 1) * r = L * r + r := by ring
      have h3 : y * (L + 1) = L * y + y := by ring
      constructor <;> intro _ <;> omega
  · have h2 : (L + 1) * r = L * r + r := by ring
    have hr : r ≤ x := by omega
    rw [Nat.div_lt_iff_lt_mul hL, mul_comm y L]
    rcases le_total y r with hy | hy
    · rw [min_eq_left hy]
      have h1 : L * y ≤ L * r := Nat.mul_le_mul_left L hy
      constructor <;> intro _ <;> omega
    · rw [min_eq_right hy]
      omega

/-- The parent and the first descendant are adjoint. -/
theorem coarse_lt_iff {L : ℕ} (hL : 0 < L) (r : ℕ → ℕ) (k x y : ℕ) :
    coarse L r k x < y ↔ x < start L r k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [coarse, start, axisIndex_lt_iff hL]
    exact ih _

theorem start_zero (L : ℕ) (r : ℕ → ℕ) (k : ℕ) : start L r k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [start, axisStart] using ih

/-- `ℓ` consecutive sites of level `k` have between `ℓ L^k` and `(ℓ+1) L^k` descendants. -/
theorem start_add_bounds {L : ℕ} (r : ℕ → ℕ) (J : ℕ) (hr : ∀ k < J, r k < L) :
    ∀ k ≤ J, ∀ y l : ℕ, start L r k y + l * L ^ k ≤ start L r k (y + l) ∧
      start L r k (y + l) + 1 ≤ start L r k y + (l + 1) * L ^ k := by
  intro k
  induction k with
  | zero => intro _ y l; simp [start, add_assoc]
  | succ k ih =>
    intro hk y l
    have hrk := hr k (by omega)
    set l' := L * l + (min (y + l) (r k) - min y (r k)) with hl'
    have e : axisStart L (r k) (y + l) = axisStart L (r k) y + l' := by
      have : min y (r k) ≤ min (y + l) (r k) := by omega
      unfold axisStart
      rw [hl', mul_add]
      omega
    have h1 : L * l ≤ l' := Nat.le_add_right _ _
    have h2 : l' + 1 ≤ L * (l + 1) := by
      have : min (y + l) (r k) - min y (r k) ≤ r k := by omega
      rw [mul_add, mul_one]
      omega
    obtain ⟨h3, h4⟩ := ih (by omega) (axisStart L (r k) y) l'
    rw [start, start, e]
    constructor
    · refine le_trans (Nat.add_le_add_left ?_ _) h3
      calc l * L ^ (k + 1) = (L * l) * L ^ k := by ring
        _ ≤ l' * L ^ k := Nat.mul_le_mul_right _ h1
    · refine h4.trans (Nat.add_le_add_left ?_ _)
      calc (l' + 1) * L ^ k ≤ (L * (l + 1)) * L ^ k := Nat.mul_le_mul_right _ h2
        _ = (l + 1) * L ^ (k + 1) := by ring

/-- The integer lift of the first descendant at the last level. -/
@[expose] def lift (N M : ℕ) (F : ℕ → ℕ) (u : ℤ) : ℤ :=
  (u / (M : ℤ)) * N + F (u % (M : ℤ)).toNat

theorem lift_add_mul {M : ℕ} (hM : 0 < M) (N : ℕ) (F : ℕ → ℕ) (u m : ℤ) :
    lift N M F (u + m * M) = lift N M F u + m * N := by
  have h : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold lift
  rw [Int.add_mul_ediv_right _ _ h, Int.add_mul_emod_self_right]
  ring

theorem lift_of_lt {M : ℕ} (N : ℕ) (F : ℕ → ℕ) {c : ℕ} (hc : c < M) :
    lift N M F c = F c := by
  have h : (c : ℤ) < M := by exact_mod_cast hc
  simp [lift, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg c) h,
    Int.emod_eq_of_lt (Int.natCast_nonneg c) h]

theorem lift_succ {N M : ℕ} (hM : 0 < M) {F : ℕ → ℕ} (h0 : F 0 = 0) (hN : F M = N) (u : ℤ) :
    ∃ m < M, ∃ q : ℤ, lift N M F u = q * N + F m ∧ lift N M F (u + 1) = q * N + F (m + 1) := by
  have h : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hm0 := Int.emod_nonneg u h
  have hm1 := Int.emod_lt_of_pos u (show (0 : ℤ) < M by exact_mod_cast hM)
  set m := (u % (M : ℤ)).toNat with hm
  set q := u / (M : ℤ)
  have hmu : (m : ℤ) = u % (M : ℤ) := Int.toNat_of_nonneg hm0
  have hmM : m < M := by omega
  have hu : u + 1 = ((m + 1 : ℕ) : ℤ) + q * M := by
    have h2 := Int.emod_add_mul_ediv u M
    push_cast
    rw [hmu]
    linear_combination (-1 : ℤ) * h2
  refine ⟨m, hmM, q, rfl, ?_⟩
  rw [hu, lift_add_mul hM, add_comm]
  congr 1
  rcases Nat.lt_or_ge (m + 1) M with hlt | hge
  · exact lift_of_lt N F hlt
  · have e : m + 1 = M := by omega
    have h2 := lift_add_mul hM N F 0 1
    rw [zero_add, one_mul, one_mul] at h2
    have h3 : lift N M F 0 = 0 := by
      have h4 := lift_of_lt N F hM
      rw [Nat.cast_zero] at h4
      rw [h4, h0, Nat.cast_zero]
    rw [e, h2, h3, zero_add, hN]

/-- Coordinatewise description of the descendants on the actual grid. -/
theorem exists_lift (s : Schedule) (hs : s.Valid) :
    ∃ G : ℤ → ℤ,
      (∀ u, G u + (s.L ^ s.J : ℕ) ≤ G (u + 1) ∧ G (u + 1) ≤ G u + 2 * (s.L ^ s.J : ℕ)) ∧
      (∀ u, G (u + (s.sideAt false s.J : ℕ)) = G u + (s.sideAt false 0 : ℕ)) ∧
      ∀ x : s.LevelSite false 0,
        (∀ v : ℤ, (v : ZMod (s.sideAt false (Fin.last s.J))) =
            (Cal.ancestor s false 0 (Fin.last s.J) x).1 →
          ∃ z : ℤ, (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = x.1 ∧
            G v ≤ z ∧ z < G (v + 1)) ∧
        (∀ v : ℤ, (v : ZMod (s.sideAt false (Fin.last s.J))) =
            (Cal.ancestor s false 0 (Fin.last s.J) x).2 →
          ∃ z : ℤ, (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = x.2 ∧
            G v ≤ z ∧ z < G (v + 1)) := by
  have hL : 0 < s.L := by have := hs.2.1; omega
  set r : ℕ → ℕ := fun k => s.sideAt false k - s.L * s.sideAt false (k + 1) with hrdef
  have hside : ∀ k, s.sideAt false (k + 1) = s.sideAt false k / s.L := by
    intro k
    change s.R / s.L ^ (k + 1) = s.R / s.L ^ k / s.L
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdiv : ∀ k, s.L * s.sideAt false (k + 1) + s.sideAt false k % s.L =
      s.sideAt false k := fun k => by
    rw [hside]; exact Nat.div_add_mod _ _
  have hrL : ∀ k < s.J, r k < s.L := by
    intro k _
    have h1 := hdiv k
    have h2 := Nat.mod_lt (s.sideAt false k) hL
    simp only [hrdef]
    omega
  have htop : ∀ k ≤ s.J, start s.L r k (s.sideAt false k) = s.sideAt false 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 := hdiv k
      have h2 : r k ≤ s.sideAt false (k + 1) := hs.2.2.2.2.2.2.2.2.2 k (by omega)
      have e : axisStart s.L (r k) (s.sideAt false (k + 1)) = s.sideAt false k := by
        unfold axisStart
        rw [min_eq_right h2]
        simp only [hrdef]
        omega
      rw [start, e]
      exact ih (by omega)
  have hM : 0 < s.sideAt false s.J := by
    have := hs.2.2.2.2.2.2.2.2.1 false s.J le_rfl
    omega
  set M := s.sideAt false s.J
  set N := s.sideAt false 0
  set F := start s.L r s.J
  have hF0 : F 0 = 0 := start_zero _ _ _
  have hFM : F M = N := htop s.J le_rfl
  refine ⟨lift N M F, fun u => ?_, fun u => ?_, fun x => ?_⟩
  · obtain ⟨m, -, q, e1, e2⟩ := lift_succ hM hF0 hFM u
    obtain ⟨h1, h2⟩ := start_add_bounds r s.J hrL s.J le_rfl m 1
    rw [one_mul] at h1
    have h3 : F (m + 1) ≤ F m + 2 * s.L ^ s.J := by
      rw [show (1 + 1) * s.L ^ s.J = 2 * s.L ^ s.J from rfl] at h2
      exact (Nat.le_succ _).trans h2
    have h1' : (F m : ℤ) + (s.L ^ s.J : ℕ) ≤ F (m + 1) := by exact_mod_cast h1
    have h3' : (F (m + 1) : ℤ) ≤ F m + 2 * (s.L ^ s.J : ℕ) := by exact_mod_cast h3
    rw [e1, e2]
    constructor <;> linarith
  · simpa using lift_add_mul hM N F u 1
  · have : NeZero N := s.levelNeZero hs false 0
    have hfold : ∀ m a b, (List.range m).foldl (fun a k =>
        let l := 0 + k
        let q := s.sideAt false l - s.L * s.sideAt false (l + 1)
        (axisIndex s.L q a.1, axisIndex s.L q a.2)) (a, b) =
          (coarse s.L r m a, coarse s.L r m b) := by
      intro m a b
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, ih]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, coarse, hrdef]
    have key : ∀ (z : ZMod N) (v : ℤ), (v : ZMod M) = (coarse s.L r s.J z.val : ZMod M) →
        ∃ y : ℤ, (y : ZMod N) = z ∧ lift N M F v ≤ y ∧ y < lift N M F (v + 1) := by
      intro z v hv
      set c := coarse s.L r s.J z.val with hc
      have hcM : c < M := by
        rw [hc, coarse_lt_iff hL, show start s.L r s.J M = N from hFM]
        exact z.val_lt
      have hlo : F c ≤ z.val := by
        refine le_of_not_gt fun h => ?_
        exact lt_irrefl c ((coarse_lt_iff hL r s.J z.val c).mpr h)
      have hhi : z.val < F (c + 1) := (coarse_lt_iff hL r s.J z.val (c + 1)).mp (by omega)
      have hdvd : (M : ℤ) ∣ v - c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hv, sub_self]
      obtain ⟨m, hm⟩ := hdvd
      have hv' : v = (c : ℤ) + m * M := by rw [mul_comm]; omega
      have hv1 : v + 1 = ((c : ℤ) + 1) + m * M := by rw [hv']; ring
      have hG : lift N M F ((c : ℤ) + 1) = F (c + 1) := by
        rcases Nat.lt_or_ge (c + 1) M with hlt | hge
        · exact_mod_cast lift_of_lt N F hlt
        · have e : c + 1 = M := by omega
          have h2 := lift_add_mul hM N F 0 1
          rw [zero_add, one_mul, one_mul] at h2
          have h3 := lift_of_lt N F hM
          rw [Nat.cast_zero, hF0, Nat.cast_zero] at h3
          rw [show (c : ℤ) + 1 = (M : ℤ) by exact_mod_cast e, h2, h3, zero_add, e, hFM]
      refine ⟨(z.val : ℤ) + m * N, ?_, ?_, ?_⟩
      · simp
      · rw [hv', lift_add_mul hM, lift_of_lt N F hcM]
        have : (F c : ℤ) ≤ z.val := by exact_mod_cast hlo
        omega
      · rw [hv1, lift_add_mul hM, hG]
        have : (z.val : ℤ) < F (c + 1) := by exact_mod_cast hhi
        omega
    have ha : Cal.ancestor s false 0 (Fin.last s.J) x =
        ((coarse s.L r s.J x.1.val : ZMod M), (coarse s.L r s.J x.2.val : ZMod M)) := by
      unfold Cal.ancestor
      simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]
      rw [hfold]
    rw [ha]
    exact ⟨fun v hv => key x.1 v hv, fun v hv => key x.2 v hv⟩

end SigmaModel.GapParallel
