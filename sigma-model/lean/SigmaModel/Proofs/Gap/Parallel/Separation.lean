module

public import SigmaModel.Defs.Excess.Rows
public import SigmaModel.Statements.Cal.Forward
public import SigmaModel.Proofs.Gap.Parallel.Axis
public import SigmaModel.Proofs.Gap.Parallel.Vertex
public import Mathlib.Tactic.GCongr

/-!
# GapParallel: separation of the retained microscopic spins

P2:L5796–5798. Two vertex sets separated by `t` steps in one coordinate, in a square of side
`l`, have retained sets separated by at least `K (t/8) L^J` microscopic steps in the same
coordinate, in a square of side `10 K l L^J`.
-/

public section

namespace SigmaModel.GapParallel

open Compact Cal

/-- Two nonempty separated sets in a square of side `l` are separated by less than `l`. -/
theorem le_of_separated {w : ℕ} [NeZero w] {S T : Finset (Site w w)} {t l : ℕ}
    (hsep : CountBandsSeparated t S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (o : Site w w) (hsq : S ∪ T ⊆ square o l) : t ≤ l := by
  rcases hsep with h | h | ⟨first, o₁, a, b, j, k, hsum, hj, hk, hSc, hTc⟩
  · exact absurd h hS.ne_empty
  · exact absurd h hT.ne_empty
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hT
  obtain ⟨i, hi, e1⟩ := hSc x hx
  obtain ⟨i', hi', e2⟩ := hTc y hy
  have coords : ∀ z ∈ S ∪ T, ∃ m < l,
      (if first then z.1 else z.2) = (if first then o.1 else o.2) + (m : ZMod w) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hsq hz)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    cases first
    · exact ⟨p.2, hp.2, rfl⟩
    · exact ⟨p.1, hp.1, rfl⟩
  obtain ⟨m, hm, f1⟩ := coords x (Finset.mem_union_left _ hx)
  obtain ⟨m', hm', f2⟩ := coords y (Finset.mem_union_right _ hy)
  have hdvd : (w : ℤ) ∣ (((a + j + i' : ℕ) : ℤ) - i) - ((m' : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := f2.symm.trans e2
    have h2 := f1.symm.trans e1
    simp only [Int.cast_sub, Int.cast_natCast]
    linear_combination h2 - h1
  by_contra hlt
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

section Windows

variable {w N : ℕ} [NeZero w] [NeZero N] (lo hi : ℤ → ℤ)
  (B : Finset (Site w w) → Finset (Site N N))
  (mem : ∀ A, ∀ x ∈ B A, ∃ y ∈ A,
    (∀ v : ℤ, (v : ZMod w) = y.1 → ∃ z : ℤ, (z : ZMod N) = x.1 ∧ lo v ≤ z ∧ z < hi v) ∧
    ∀ v : ℤ, (v : ZMod w) = y.2 → ∃ z : ℤ, (z : ZMod N) = x.2 ∧ lo v ≤ z ∧ z < hi v)
  (mlo : Monotone lo) (mhi : Monotone hi)

include mem mlo mhi

omit [NeZero N] in
/-- Windows of retained sets keep two separated bands separated. -/
theorem windows_separated (per : ∀ v : ℤ, lo (v + w) = lo v + N)
    (lt : ∀ v v' : ℤ, v ≤ v' → lo v < hi v')
    (s₀ t : ℕ) (gap : ∀ v v' : ℤ, v + t ≤ v' → hi v + s₀ ≤ lo v')
    {S T : Finset (Site w w)} (hsep : CountBandsSeparated t S T) (hS : S.Nonempty)
    (hT : T.Nonempty) : 2 * s₀ ≤ N ∧ CountBandsSeparated s₀ (B S) (B T) := by
  rcases hsep with h | h | ⟨first, o₁, a, b, j, k, hsum, hj, hk, hSc, hTc⟩
  · exact absurd h hS.ne_empty
  · exact absurd h hT.ne_empty
  set u : ℤ := (o₁.val : ℤ) with hu
  have hucast : (u : ZMod w) = o₁ := by simp [hu]
  -- the four ends of the two windows
  have h1 := lt u (u + a) (by omega)
  have h2 := gap (u + a) (u + a + j) (by omega)
  have h3 := lt (u + a + j) (u + a + j + b) (by omega)
  have h4 := gap (u + a + j + b) (u + w) (by omega)
  rw [per] at h4
  have cover : ∀ (A : Finset (Site w w)) (c : ℤ) (len : ℕ),
      (∀ y ∈ A, ∃ i : ℕ, i ≤ len ∧
        (if first then y.1 else y.2) = o₁ + (((c - u).toNat + i : ℕ) : ZMod w)) → u ≤ c →
      ∀ x ∈ B A, ∃ z : ℤ, (z : ZMod N) = (if first then x.1 else x.2) ∧
        lo c ≤ z ∧ z < hi (c + len) := by
    intro A c len hA hc x hx
    obtain ⟨y, hy, m1, m2⟩ := mem A x hx
    obtain ⟨i, hi', e⟩ := hA y hy
    have hv : ((c + i : ℤ) : ZMod w) = (if first then y.1 else y.2) := by
      have hcu : c + i = u + (((c - u).toNat + i : ℕ) : ℤ) := by omega
      rw [e, hcu, Int.cast_add, hucast, Int.cast_natCast]
    have m : ∃ z : ℤ, (z : ZMod N) = (if first then x.1 else x.2) ∧
        lo (c + i) ≤ z ∧ z < hi (c + i) := by
      cases first
      · exact m2 _ hv
      · exact m1 _ hv
    obtain ⟨z, ez, z1, z2⟩ := m
    exact ⟨z, ez, (mlo (by omega)).trans z1, z2.trans_le (mhi (by omega))⟩
  have hBS := cover S u a (fun y hy => by simpa using hSc y hy) le_rfl
  have hBT := cover T (u + a + j) b (fun y hy => by
    have e : (u + a + j - u).toNat = a + j := by omega
    simpa only [e] using hTc y hy) (by omega)
  refine ⟨by omega, Or.inr (Or.inr ⟨first, (lo u : ZMod N), (hi (u + a) - 1 - lo u).toNat,
    (hi (u + a + j + b) - 1 - lo (u + a + j)).toNat, (lo (u + a + j) - (hi (u + a) - 1)).toNat,
    (lo u + N - (hi (u + a + j + b) - 1)).toNat, by omega, by omega, by omega, ?_, ?_⟩)⟩
  · intro x hx
    obtain ⟨z, ez, z1, z2⟩ := hBS x hx
    refine ⟨(z - lo u).toNat, by omega, ?_⟩
    have hz : z = lo u + ((z - lo u).toNat : ℤ) := by omega
    rw [← ez]
    conv_lhs => rw [hz]
    push_cast
    rfl
  · intro x hx
    obtain ⟨z, ez, z1, z2⟩ := hBT x hx
    refine ⟨(z - lo (u + a + j)).toNat, by omega, ?_⟩
    have hz : z = lo u + (((hi (u + a) - 1 - lo u).toNat + (lo (u + a + j) - (hi (u + a) - 1)).toNat
        + (z - lo (u + a + j)).toNat : ℕ) : ℤ) := by omega
    rw [← ez]
    conv_lhs => rw [hz]
    rw [Int.cast_add, Int.cast_natCast]

omit [NeZero N] in
/-- Windows of retained sets of a square lie in a square. -/
theorem windows_square (l b : ℕ) (width : ∀ v : ℤ, hi (v + l - 1) ≤ lo v + b)
    (A : Finset (Site w w)) (o : Site w w) (hA : A ⊆ square o l) :
    B A ⊆ square ((lo o.1.val : ZMod N), (lo o.2.val : ZMod N)) b := by
  intro x hx
  obtain ⟨y, hy, m1, m2⟩ := mem A x hx
  obtain ⟨p, hp, e⟩ := Finset.mem_image.mp (hA hy)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have one : ∀ (c : ZMod w) (i : ℕ) (s : ZMod N), i < l →
      (∀ v : ℤ, (v : ZMod w) = c + i → ∃ z : ℤ, (z : ZMod N) = s ∧ lo v ≤ z ∧ z < hi v) →
      ∃ n < b, (lo c.val : ZMod N) + (n : ZMod N) = s := by
    intro c i s hil h
    obtain ⟨z, ez, z1, z2⟩ := h ((c.val : ℤ) + i) (by simp)
    have z3 : lo c.val ≤ z := (mlo (by omega)).trans z1
    have z4 : z < lo c.val + b := z2.trans_le ((mhi (by omega)).trans (width _))
    refine ⟨(z - lo c.val).toNat, by omega, ?_⟩
    have hz : z = lo c.val + ((z - lo c.val).toNat : ℤ) := by omega
    rw [← ez]
    conv_rhs => rw [hz]
    rw [Int.cast_add, Int.cast_natCast]
  obtain ⟨n1, hn1, e1⟩ := one o.1 p.1 x.1 hp.1 (by rw [← e] at m1; exact m1)
  obtain ⟨n2, hn2, e2⟩ := one o.2 p.2 x.2 hp.2 (by rw [← e] at m2; exact m2)
  refine Finset.mem_image.mpr ⟨(n1, n2), ?_, Prod.ext e1 e2⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn1, Finset.mem_range.mpr hn2⟩

end Windows

/-- Unit steps between `D` and `2 D` give linear bounds for all increments. -/
private theorem step_bounds {G : ℤ → ℤ} {D : ℕ}
    (hstep : ∀ u, G u + D ≤ G (u + 1) ∧ G (u + 1) ≤ G u + 2 * D) {u u' : ℤ} (h : u ≤ u') :
    G u + D * (u' - u) ≤ G u' ∧ G u' ≤ G u + 2 * D * (u' - u) := by
  have key : ∀ n : ℕ, G u + D * n ≤ G (u + n) ∧ G (u + n) ≤ G u + 2 * D * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep (u + n)
      push_cast at h1 ih ⊢
      rw [← add_assoc, mul_add, mul_one, mul_add, mul_one]
      constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]
  obtain ⟨n, rfl⟩ := Int.le.dest h
  simpa using key n

/-- The retained microscopic sets of two separated vertex sets, P2:L5796–5798. -/
theorem retained_bands (s : Schedule) (hs : s.Valid)
    [NeZero (s.sideAt false (Fin.last s.J) / s.mesh)]
    (S T : Finset (Site (s.sideAt false (Fin.last s.J) / s.mesh)
      (s.sideAt false (Fin.last s.J) / s.mesh))) (hS : S.Nonempty) (hT : T.Nonempty)
    (o : Site (s.sideAt false (Fin.last s.J) / s.mesh)
      (s.sideAt false (Fin.last s.J) / s.mesh)) (t l ρ : ℕ) (ht : 16 ≤ t) (htl : t ≤ l)
    (hρ : 4 * ρ ≤ t) (hsq : S ∪ T ⊆ square o l) (hsep : CountBandsSeparated t S T) :
    2 * (s.mesh * (t / 8) * s.L ^ s.J) ≤ s.sideAt false (0 : Fin (s.J + 1)) ∧
      CountBandsSeparated (s.mesh * (t / 8) * s.L ^ s.J)
        (retained s hs false S ρ) (retained s hs false T ρ) ∧
      ∃ o' : s.LevelSite false 0, retained s hs false S ρ ∪ retained s hs false T ρ ⊆
        square o' (10 * s.mesh * l * s.L ^ s.J) := by
  have hK : 0 < s.mesh := hs.2.2.2.1
  have : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
  have : NeZero (s.sideAt false (0 : Fin (s.J + 1))) := s.levelNeZero hs false 0
  have hw : 0 < s.sideAt false (Fin.last s.J) / s.mesh := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨G, hstep, hper, hanc⟩ := exists_lift s hs
  set D := s.L ^ s.J with hD
  have hD0 : 0 < D := by
    have := hs.2.1
    exact Nat.pow_pos (by omega)
  have glow : ∀ u u' : ℤ, u ≤ u' → G u + D * (u' - u) ≤ G u' := fun _ _ h =>
    (step_bounds hstep h).1
  have gup : ∀ u u' : ℤ, u ≤ u' → G u' ≤ G u + 2 * D * (u' - u) := fun _ _ h =>
    (step_bounds hstep h).2
  have gmono : Monotone G := fun u u' h => by
    have h1 := glow u u' h
    have h2 : (0 : ℤ) ≤ D * (u' - u) := mul_nonneg (Int.natCast_nonneg _) (by omega)
    omega
  let M : ℕ := s.sideAt false (Fin.last s.J)
  let K : ℕ := s.mesh
  replace hK : 0 < K := hK
  replace hw : 0 < M / K := hw
  set P := pos K M with hP
  have pmono : Monotone P := fun v v' h => by
    have h1 := pos_le_pos hK hw h
    have h2 : (0 : ℤ) ≤ K * (v' - v) := mul_nonneg (Int.natCast_nonneg _) (by omega)
    simp only [hP]
    omega
  set lo : ℤ → ℤ := fun v => G (P (v - 1) - ρ) with hlo
  set hi : ℤ → ℤ := fun v => G (P (v + 1) + ρ + 1) with hhi
  have mlo : Monotone lo := fun v v' h =>
    gmono (sub_le_sub_right (pmono (by omega)) _)
  have mhi : Monotone hi := fun v v' h =>
    gmono (add_le_add (add_le_add (pmono (by omega)) le_rfl) le_rfl)
  have mem : ∀ (A : Finset (Site (M / K) (M / K))), ∀ x ∈ retained s hs false A ρ, ∃ y ∈ A,
      (∀ v : ℤ, (v : ZMod (M / K)) = y.1 → ∃ z : ℤ,
        (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = x.1 ∧ lo v ≤ z ∧ z < hi v) ∧
      ∀ v : ℤ, (v : ZMod (M / K)) = y.2 → ∃ z : ℤ,
        (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = x.2 ∧ lo v ≤ z ∧ z < hi v := by
    intro A x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨y, hy, n1, n2⟩ := mem_neighbourhood_incidentSet hK hw A ρ _ hx'
    have one : ∀ (v : ℤ) (a : ZMod M) (b : ZMod (s.sideAt false (0 : Fin (s.J + 1)))),
        (∃ c : ℤ, a = (c : ZMod M) ∧ P (v - 1) - ρ ≤ c ∧ c ≤ P (v + 1) + ρ) →
        (∀ c : ℤ, (c : ZMod M) = a → ∃ z : ℤ,
          (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = b ∧ G c ≤ z ∧ z < G (c + 1)) →
        ∃ z : ℤ, (z : ZMod (s.sideAt false (0 : Fin (s.J + 1)))) = b ∧
          lo v ≤ z ∧ z < hi v := by
      rintro v a b ⟨c, e, c1, c2⟩ h
      obtain ⟨z, ez, z1, z2⟩ := h c e.symm
      exact ⟨z, ez, (gmono c1).trans z1, z2.trans_le (gmono (add_le_add c2 le_rfl))⟩
    exact ⟨y, hy, fun v hv => one v _ _ (n1 v hv) (hanc x).1,
      fun v hv => one v _ _ (n2 v hv) (hanc x).2⟩
  have per : ∀ v, lo (v + (M / K : ℕ)) = lo v + (s.sideAt false (0 : Fin (s.J + 1)) : ℕ) := by
    intro v
    have h1 := pos_add_mul (K := K) (R := M) hw (v - 1) 1
    rw [one_mul, one_mul] at h1
    have e : P (v + (M / K : ℕ) - 1) - ρ = (P (v - 1) - ρ) + (M : ℕ) := by
      rw [show v + ((M / K : ℕ) : ℤ) - 1 = v - 1 + (M / K : ℕ) by ring]
      simp only [hP, h1]
      ring
    simp only [hlo, e]
    exact hper _
  have lt : ∀ v v', v ≤ v' → lo v < hi v' := by
    intro v v' h
    have h1 : P (v - 1) - ρ < P (v' + 1) + ρ + 1 := by
      have := pmono (show v - 1 ≤ v' + 1 by omega)
      omega
    have h2 := glow _ _ h1.le
    have h3 : (0 : ℤ) < D * (P (v' + 1) + ρ + 1 - (P (v - 1) - ρ)) :=
      mul_pos (by exact_mod_cast hD0) (by omega)
    simp only [hlo, hhi]
    omega
  have gap : ∀ v v' : ℤ, v + t ≤ v' → hi v + (K * (t / 8) * D : ℕ) ≤ lo v' := by
    intro v v' h
    have h1 := pos_le_pos (R := M) hK hw (show v + 1 ≤ v' - 1 by omega)
    have h2 : (K : ℤ) * ((t : ℤ) - 2) ≤ K * (v' - 1 - (v + 1)) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have h3 : (K : ℤ) * (((t / 8 : ℕ) : ℤ) + ((t / 2 + 1 : ℕ) : ℤ)) ≤
        K * ((t : ℤ) - 2) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have h4 : ((t / 2 + 1 : ℕ) : ℤ) ≤ K * ((t / 2 + 1 : ℕ) : ℤ) :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hK)
    rw [mul_add] at h3
    have h5 : (K : ℤ) * ((t / 8 : ℕ) : ℤ) ≤ (P (v' - 1) - ρ) - (P (v + 1) + ρ + 1) := by
      simp only [hP]
      omega
    have h6 : (0 : ℤ) ≤ K * ((t / 8 : ℕ) : ℤ) := by positivity
    have h7 := glow (P (v + 1) + ρ + 1) (P (v' - 1) - ρ) (by omega)
    have h8 := mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg D)
    have e : ((K * (t / 8) * D : ℕ) : ℤ) = (D : ℤ) * (K * ((t / 8 : ℕ) : ℤ)) := by
      push_cast
      ring
    simp only [hlo, hhi, e]
    omega
  have width : ∀ v, hi (v + l - 1) ≤ lo v + (10 * K * l * D : ℕ) := by
    intro v
    have h1 := pos_le_add (R := M) hK hw (show v - 1 ≤ v + l by omega)
    rw [show v + (l : ℤ) - (v - 1) = l + 1 by ring] at h1
    have h2 := gup (P (v - 1) - ρ) (P (v + l) + ρ + 1)
      (by have := pmono (show v - 1 ≤ v + l by omega); omega)
    have h3 : P (v + l) + ρ + 1 - (P (v - 1) - ρ) ≤ 5 * K * l := by
      have h4 : (l : ℤ) ≤ K * l := le_mul_of_one_le_left (by omega) (by exact_mod_cast hK)
      have h5 : (K : ℤ) * 16 ≤ K * l :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      have h6 : 2 * (K : ℤ) * (l + 1) = 2 * (K * l) + 2 * K := by ring
      rw [show (5 : ℤ) * K * l = 5 * (K * l) by ring]
      simp only [hP]
      omega
    have h7 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ 2 * D by positivity)
    have e : ((10 * K * l * D : ℕ) : ℤ) = 2 * (D : ℤ) * (5 * K * l) := by
      push_cast
      ring
    simp only [hlo, hhi, e]
    rw [show v + (l : ℤ) - 1 + 1 = v + l by ring]
    omega
  obtain ⟨hN, hb⟩ := windows_separated lo hi (fun A => retained s hs false A ρ) mem mlo mhi
    per lt (K * (t / 8) * D) t gap hsep hS hT
  have hsq' := windows_square lo hi (fun A => retained s hs false A ρ) mem mlo mhi l
    (10 * K * l * D) width
  exact ⟨hN, hb, _, Finset.union_subset (hsq' S o (Finset.union_subset_left hsq))
    (hsq' T o (Finset.union_subset_right hsq))⟩

end SigmaModel.GapParallel
