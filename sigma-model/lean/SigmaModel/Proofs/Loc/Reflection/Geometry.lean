module

public import SigmaModel.Statements.Loc.Tiles
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-! Geometry of the lifted bond cuts for `LocObservationReflection` (L2799). -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.LocReflectionProof

private def stretch (L m : ℕ) : ZMod m →+ ZMod (L * m) :=
  ZMod.lift m ⟨(AddMonoidHom.mulLeft (L : ZMod (L * m))).comp (Int.castAddHom _), by
    change (L : ZMod (L * m)) * ((m : ℤ) : ZMod (L * m)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

@[simp] private theorem stretch_intCast (L m : ℕ) (z : ℤ) :
    stretch L m (z : ZMod m) = (L : ZMod (L * m)) * z := by
  simp [stretch]

@[simp] private theorem stretch_natCast (L m z : ℕ) :
    stretch L m (z : ZMod m) = (L : ZMod (L * m)) * z := by
  simpa only [Int.cast_natCast] using stretch_intCast L m (z : ℤ)

def liftOrigin (L : ℕ) {t w : ℕ} (o : Site t w) : Site (L * t) (L * w) :=
  (stretch L t o.1, stretch L w o.2)

theorem reflect_involutive {t w : ℕ} (o : Site t w) (d : Fin 2) :
    Function.Involutive (locBondReflection o d) := by
  fin_cases d <;> intro x <;> ext <;> simp [locBondReflection]

private theorem reflect_row_val {m : ℕ} [NeZero m] (a x : ZMod m) :
    ((2 * a - 1 - x) - a).val = m - 1 - (x - a).val := by
  have hn : (-1 : ZMod m).val = m - 1 := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => simpa only [Nat.add_sub_cancel] using ZMod.val_neg_one m
  rw [show 2 * a - 1 - x - a = -1 - (x - a) by ring, ZMod.val_sub, hn]
  rw [hn]
  have := ZMod.val_lt (x - a)
  omega

theorem reflect_half {t w : ℕ} [NeZero t] [NeZero w] (o : Site t w) (d : Fin 2)
    (he : if d = 0 then Even t else Even w) (x : Site t w) :
    locBondReflection o d x ∈ locCutHalf o d ↔ x ∉ locCutHalf o d := by
  fin_cases d
  · change Even t at he
    change ((2 * o.1 - 1 - x.1) - o.1).val < t / 2 ↔ ¬ (x.1 - o.1).val < t / 2
    rw [reflect_row_val]
    have := ZMod.val_lt (x.1 - o.1)
    obtain ⟨m, hm⟩ := he
    omega
  · change Even w at he
    change ((2 * o.2 - 1 - x.2) - o.2).val < w / 2 ↔ ¬ (x.2 - o.2).val < w / 2
    rw [reflect_row_val]
    have := ZMod.val_lt (x.2 - o.2)
    obtain ⟨m, hm⟩ := he
    omega

private theorem siteOf_eq {L t w : ℕ} (φ : ℝ → ℝ) (x : Site t w) (k : Lattice) :
    (Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w) x k =
      liftOrigin L x + ((k 0 : ZMod (L * t)), (k 1 : ZMod (L * w))) := by
  change (((((ordinaryGrid φ L).mat *ᵥ (Periods.square t w).lift x) 0 + k 0 : ℤ) :
    ZMod (L * t)), ((((ordinaryGrid φ L).mat *ᵥ (Periods.square t w).lift x) 1 + k 1 : ℤ) :
    ZMod (L * w))) = _
  simp only [ObsFold.ordinary_mulVec, Periods.square, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, liftOrigin, Prod.mk_add_mk]
  rw [← stretch_intCast, ← stretch_intCast]
  simp

private def reflectOffset (L : ℕ) (d : Fin 2) (k : Lattice) : Lattice :=
  fun j => if j = d then (L : ℤ) - 1 - k j else k j

private theorem reflectOffset_involutive (L : ℕ) (d : Fin 2) :
    Function.Involutive (reflectOffset L d) := by
  intro k
  funext j
  by_cases h : j = d <;> simp [reflectOffset, h]

private theorem reflectOffset_mem (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (d : Fin 2)
    {k : Lattice} (hk : k ∈ (ordinaryGrid φ L).block) :
    reflectOffset L d k ∈ (ordinaryGrid φ L).block := by
  rw [ObsGrid.ordinary_mem_block φ hL] at hk ⊢
  intro j
  by_cases h : j = d
  · subst j
    have := hk d
    simp only [reflectOffset, ite_true]
    omega
  · simpa only [reflectOffset, ite_eq_right h] using hk j

private theorem reflectOffset_weight (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (hφ : IsBump φ) (d : Fin 2) {k : Lattice} (hk : k ∈ (ordinaryGrid φ L).block) :
    (ordinaryGrid φ L).weight (reflectOffset L d k) = (ordinaryGrid φ L).weight k := by
  let g := ordinaryGrid φ L
  have hindex : g.index k = 0 := (Finset.mem_filter.mp hk).2
  have hindex' : g.index (reflectOffset L d k) = 0 :=
    (Finset.mem_filter.mp (reflectOffset_mem φ hL d hk)).2
  have hs (x : Lattice) (j : Fin 2) :
      g.slope x j = (L : ℤ) * (2 * x j - (L - 1 : ℤ)) := by
    obtain ⟨h₀, h₁⟩ := StepGrid.slope_apply g x
    fin_cases j
    · exact h₀.trans (by simp [g, ordinaryGrid])
    · exact h₁.trans (by simp [g, ordinaryGrid])
  have hc (j : Fin 2) :
      φ (g.coord (reflectOffset L d k) j) = φ (g.coord k j) := by
    by_cases h : j = d
    · rw [show g.coord (reflectOffset L d k) j = -g.coord k j by
          simp only [StepGrid.coord, hs, reflectOffset, h, ite_true]
          push_cast
          rw [← neg_div]
          congr 1
          ring]
      exact hφ.even _
    · simp only [StepGrid.coord, hs, reflectOffset, h, ite_false]
  change g.weight (reflectOffset L d k) = g.weight k
  unfold StepGrid.weight StepGrid.rawWeight
  rw [ite_eq_left hindex', ite_eq_left hindex]
  rw [show g.bump = φ from rfl, hc 0, hc 1]

private theorem siteOf_reflect {L t w : ℕ} (φ : ℝ → ℝ) (o x : Site t w)
    (d : Fin 2) (k : Lattice) :
    locBondReflection (liftOrigin L o) d
      ((Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w) x k) =
      (Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w)
        (locBondReflection o d x) (reflectOffset L d k) := by
  rw [siteOf_eq, siteOf_eq]
  have aux {m : ℕ} (a y : ZMod m) (r : ℤ) :
      2 * stretch L m a - 1 - (stretch L m y + r) =
        stretch L m (2 * a - 1 - y) + ((L : ℤ) - 1 - r : ℤ) := by
    rw [two_mul, two_mul, map_sub, map_sub, map_add]
    rw [show stretch L m 1 = (L : ZMod (L * m)) from by simpa using stretch_natCast L m 1]
    push_cast
    ring
  fin_cases d
  · apply Prod.ext
    · simpa [locBondReflection, liftOrigin, reflectOffset] using aux o.1 x.1 (k 0)
    · simp [locBondReflection, liftOrigin, reflectOffset]
  · apply Prod.ext
    · simp [locBondReflection, liftOrigin, reflectOffset]
    · simpa [locBondReflection, liftOrigin, reflectOffset] using aux o.2 x.2 (k 1)

private theorem site_coordinate_half {L m : ℕ} [NeZero L] [NeZero m] (he : Even m)
    (a y : ZMod m) {k : ℤ} (hk : 0 ≤ k ∧ k < L) :
    (stretch L m y + (k : ZMod (L * m)) - stretch L m a).val < (L * m) / 2 ↔
      (y - a).val < m / 2 := by
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have hm := ZMod.val_lt (y - a)
  have hk' : k.toNat < L := by exact_mod_cast (Int.toNat_of_nonneg hk.1).trans_lt hk.2
  have hval : (stretch L m y + (k : ZMod (L * m)) - stretch L m a).val =
      L * (y - a).val + k.toNat := by
    have hs : stretch L m (y - a) = ((L * (y - a).val : ℕ) : ZMod (L * m)) := by
      rw [Nat.cast_mul, ← stretch_natCast, ZMod.natCast_zmod_val]
    have hkcast : (k : ZMod (L * m)) = (k.toNat : ℕ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.1]
    rw [add_sub_right_comm, ← map_sub, hs, hkcast, ← Nat.cast_add, ZMod.val_natCast_of_lt]
    calc
      L * (y - a).val + k.toNat < L * (y - a).val + L := Nat.add_lt_add_left hk' _
      _ = L * ((y - a).val + 1) := by ring
      _ ≤ L * m := Nat.mul_le_mul_left _ hm
  rw [hval]
  obtain ⟨u, hu⟩ := he
  have hm2 : m / 2 = u := by omega
  have hLm2 : L * m / 2 = L * u := by
    rw [show L * m = L * u * 2 by rw [hu]; ring]
    exact Nat.mul_div_cancel _ (by decide)
  rw [hm2, hLm2]
  constructor
  · intro hh
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left L h)) ((Nat.le_add_right _ _).trans_lt hh)
  · intro hh
    calc
      L * (y - a).val + k.toNat < L * (y - a).val + L := Nat.add_lt_add_left hk' _
      _ = L * ((y - a).val + 1) := by ring
      _ ≤ L * u := Nat.mul_le_mul_left _ hh

theorem siteOf_half {L t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (φ : ℝ → ℝ) (o x : Site t w) (d : Fin 2)
    (he : if d = 0 then Even t else Even w) {k : Lattice}
    (hk : k ∈ (ordinaryGrid φ L).block) :
    (Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w) x k ∈
        locCutHalf (liftOrigin L o) d ↔ x ∈ locCutHalf o d := by
  have hb := (ObsGrid.ordinary_mem_block φ (Nat.pos_of_ne_zero (NeZero.ne L)) k).mp hk
  rw [siteOf_eq]
  fin_cases d
  · exact site_coordinate_half he o.1 x.1 (hb 0)
  · exact site_coordinate_half he o.2 x.2 (hb 1)

private theorem sum_reflectOffset {M : Type*} [AddCommMonoid M] {L : ℕ} (φ : ℝ → ℝ)
    (hL : 0 < L) (d : Fin 2) (f : Lattice → M) :
    (∑ k ∈ (ordinaryGrid φ L).block, f (reflectOffset L d k)) =
      ∑ k ∈ (ordinaryGrid φ L).block, f k := by
  refine Finset.sum_bij (fun k _ => reflectOffset L d k)
    (fun _ hk => reflectOffset_mem φ hL d hk)
    (fun _ _ _ _ he => (reflectOffset_involutive L d).injective he) ?_ (fun _ _ => rfl)
  intro k hk
  exact ⟨reflectOffset L d k, reflectOffset_mem φ hL d hk, reflectOffset_involutive L d k⟩

private theorem sum_kernel_terms {M : Type*} [AddCommMonoid M] {n L : ℕ}
    {φ : ℝ → ℝ} (hL : 0 < L) (hφ : IsBump φ) (d : Fin 2) {s t : Lattice → Amb n}
    (h : ∀ k ∈ (ordinaryGrid φ L).block, s k = t (reflectOffset L d k))
    (f : ℝ → Amb n → M) :
    let g := ordinaryGrid φ L
    (∑ k ∈ g.block, f (g.weight k) (s k)) = ∑ k ∈ g.block, f (g.weight k) (t k) := by
  let g := ordinaryGrid φ L
  calc
    _ = ∑ k ∈ g.block, f (g.weight (reflectOffset L d k)) (t (reflectOffset L d k)) :=
      Finset.sum_congr rfl fun k hk => by rw [h k hk, reflectOffset_weight φ hL hφ d hk]
    _ = _ := sum_reflectOffset φ hL d (fun k => f (g.weight k) (t k))

private theorem kernel_eq_of_offset {n L : ℕ} {φ : ℝ → ℝ} (hL : 0 < L)
    (hφ : IsBump φ) (d : Fin 2) (b : ℝ) (s t : Lattice → Amb n) (v : Amb n)
    (h : ∀ k ∈ (ordinaryGrid φ L).block, s k = t (reflectOffset L d k)) :
    (ordinaryGrid φ L).blockKernel b s v = (ordinaryGrid φ L).blockKernel b t v := by
  let g := ordinaryGrid φ L
  have hm : g.mean s = g.mean t := sum_kernel_terms hL hφ d h (· • ·)
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact sum_kernel_terms (M := ℝ) hL hφ d h (fun w u =>
    w * (Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
      ∫ z : Sph n, Real.exp (-b * ‖(z : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n))

theorem blockKernel_reflect {n L t w : ℕ} {φ : ℝ → ℝ} (hL : 0 < L)
    (hφ : IsBump φ) (o x : Site t w) (d : Fin 2) (b : ℝ)
    (q : Config (Site (L * t) (L * w)) n) (v : Sph n) :
    (ordinaryGrid φ L).blockKernel b (fun k =>
      (q ((Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w)
        (locBondReflection o d x) k) : Amb n)) v =
    (ordinaryGrid φ L).blockKernel b (fun k =>
      (q (locBondReflection (liftOrigin L o) d
        ((Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w)
          x k)) : Amb n)) v := by
  symm
  let site := (Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L) (Periods.square t w)
  let f (k : Lattice) : Amb n := q (locBondReflection (liftOrigin L o) d (site x k))
  let g (k : Lattice) : Amb n := q (site (locBondReflection o d x) k)
  have h (k : Lattice) : f k = g (reflectOffset L d k) :=
    congrArg (fun y => (q y : Amb n)) (siteOf_reflect φ o x d k)
  exact kernel_eq_of_offset hL hφ d b f g (v : Amb n) (fun k _ => h k)

theorem blockKernel_depends {n L t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (φ : ℝ → ℝ) (o x : Site t w) (d : Fin 2) (he : if d = 0 then Even t else Even w)
    (hx : x ∈ locCutHalf o d) (b : ℝ) (v : Sph n) :
    DependsOn (fun q : Config (Site (L * t) (L * w)) n => (ordinaryGrid φ L).blockKernel b
      (fun k => (q ((Periods.square (L * t) (L * w)).siteOf (ordinaryGrid φ L)
        (Periods.square t w) x k) : Amb n)) v) (locCutHalf (liftOrigin L o) d) := by
  intro q q' hq
  let g := ordinaryGrid φ L
  let site := (Periods.square (L * t) (L * w)).siteOf g (Periods.square t w) x
  have h (k : Lattice) (hk : k ∈ g.block) : q (site k) = q' (site k) :=
    hq (site k) ((siteOf_half φ o x d he hk).mpr hx)
  have hm : g.mean (fun k => (q (site k) : Amb n)) =
      g.mean (fun k => (q' (site k) : Amb n)) :=
    Finset.sum_congr rfl fun k hk =>
      congrArg (fun z : Sph n => g.weight k • (z : Amb n)) (h k hk)
  change g.blockKernel b _ _ = g.blockKernel b _ _
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

end SigmaModel.LocReflectionProof
