module

public import Phi44.Defs.S8b.Waves
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting the small momenta

The four-dimensional torus grid has (O(R^4)) points in a box of
integer radius (R). Weighted by the mass-regularized covariance its
mass is (O(R^2)), as needed for the small leg of a triple in line 4857.
-/

open Finset

namespace Phi44.Proofs

/-- The maximum coordinate of a centered momentum index, in integer
units of the grid spacing. -/
@[expose] public def cubicGridRadius {N : ℕ} (p : TorusSite N) : ℕ :=
  univ.sup (fun i => (p i).valMinAbs.natAbs)

private theorem cubic_radius_coord {N : ℕ} (p : TorusSite N) (i : Fin 4) :
    (p i).valMinAbs.natAbs ≤ cubicGridRadius p :=
  le_sup (f := fun i => (p i).valMinAbs.natAbs) (mem_univ i)

/-- The integer radius obeys the group triangle inequality on the torus. -/
public theorem cubicGridRadius_add_le {N : ℕ} (p q : TorusSite N) :
    cubicGridRadius (p + q) ≤ cubicGridRadius p + cubicGridRadius q := by
  apply Finset.sup_le
  intro i _
  exact ((ZMod.natAbs_valMinAbs_add_le (p i) (q i)).trans (Int.natAbs_add_le ..)).trans
    (add_le_add (cubic_radius_coord p i) (cubic_radius_coord q i))

/-- The integer radius agrees at opposite momenta. -/
public theorem cubicGridRadius_neg {N : ℕ} (p : TorusSite N) :
    cubicGridRadius (-p) = cubicGridRadius p := by
  simp only [cubicGridRadius, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]

private def cubic_boxIndex {N : ℕ} (R : ℕ) (p : TorusSite N)
    (hp : cubicGridRadius p ≤ R) : Fin 4 → Fin (2 * R + 1) :=
  fun i => ⟨((p i).valMinAbs + R).toNat, by
    have hi := (cubic_radius_coord p i).trans hp
    have h₁ : (p i).valMinAbs ≤ R := by omega
    have h₂ : -(R : ℤ) ≤ (p i).valMinAbs := by omega
    omega⟩

private theorem cubic_boxIndex_inj {N R : ℕ} {p q : TorusSite N}
    (hp : cubicGridRadius p ≤ R) (hq : cubicGridRadius q ≤ R)
    (h : cubic_boxIndex R p hp = cubic_boxIndex R q hq) : p = q := by
  funext i
  apply ZMod.injective_valMinAbs
  have hpi := (cubic_radius_coord p i).trans hp
  have hqi := (cubic_radius_coord q i).trans hq
  have hh := congrArg (fun f : Fin 4 → Fin (2 * R + 1) => (f i).val) h
  change ((p i).valMinAbs + R).toNat = ((q i).valMinAbs + R).toNat at hh
  omega

/-- Cardinality bound for the centered grid box. -/
public theorem cubic_grid_ball_card {N : ℕ} [NeZero N] (R : ℕ) :
    (univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R).card ≤ (2 * R + 1) ^ 4 := by
  classical
  let S := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R
  let f (p : S) := cubic_boxIndex R p.val (mem_filter.mp p.2).2
  have hf : Function.Injective f := by
    intro p q hpq
    exact Subtype.ext (cubic_boxIndex_inj _ _ hpq)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ] using hc

private theorem cubic_grid_face_card {N : ℕ} [NeZero N] (R : ℕ) (i : Fin 4) (v : ℤ) :
    (univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R ∧ (p i).valMinAbs = v).card ≤
      (2 * R + 1) ^ 3 := by
  classical
  let S := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R ∧ (p i).valMinAbs = v
  let f (p : S) : Fin 3 → Fin (2 * R + 1) :=
    fun k => cubic_boxIndex R p.val (mem_filter.mp p.2).2.1 (i.succAbove k)
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply cubic_boxIndex_inj (hp := (mem_filter.mp p.2).2.1) (hq := (mem_filter.mp q.2).2.1)
    funext k
    by_cases hk : k = i
    · subst k
      have hp := (mem_filter.mp p.2).2.2
      have hq := (mem_filter.mp q.2).2.2
      apply Fin.ext
      change ((p.val i).valMinAbs + R).toNat = ((q.val i).valMinAbs + R).toNat
      rw [hp, hq]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      exact congrFun he l
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ] using hc

/-- A radius layer is covered by its eight signed coordinate faces. -/
public theorem cubic_grid_layer_card {N : ℕ} [NeZero N] (R : ℕ) :
    (univ.filter fun p : TorusSite N => cubicGridRadius p = R).card ≤ 8 * (2 * R + 1) ^ 3 := by
  classical
  let F (i : Fin 4 × Bool) :=
    univ.filter fun p : TorusSite N =>
      cubicGridRadius p ≤ R ∧ (p i.1).valMinAbs = (if i.2 then (R : ℤ) else -(R : ℤ))
  have hs : (univ.filter fun p : TorusSite N => cubicGridRadius p = R) ⊆ univ.biUnion F := by
    intro p hp
    have hrad := (mem_filter.mp hp).2
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin 4))) (by simp)
      (fun i => (p i).valMinAbs.natAbs)
    have h : (p i).valMinAbs.natAbs = R :=
      hi.symm.trans ((Finset.sup'_eq_sup (by simp : (univ : Finset (Fin 4)).Nonempty) _).trans hrad)
    by_cases hsg : 0 ≤ (p i).valMinAbs
    · exact mem_biUnion.mpr ⟨(i, true), mem_univ _, mem_filter.mpr ⟨mem_univ _, hrad.le, by
        simp only [ite_true]
        omega⟩⟩
    · exact mem_biUnion.mpr ⟨(i, false), mem_univ _, mem_filter.mpr ⟨mem_univ _, hrad.le, by
        simp only [Bool.false_eq_true, ite_false]
        omega⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : Fin 4 × Bool, (2 * R + 1) ^ 3 :=
      Finset.sum_le_sum fun i _ => cubic_grid_face_card R i.1 _
    _ = _ := by simp [Fintype.card_prod]

/-- Summing the regularized covariance over a box gives at most a constant
times its squared radius in grid units. -/
public theorem cubic_grid_cov_ball {N : ℕ} [NeZero N] (R : ℕ) :
    ∑ p ∈ (univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R),
      (((cubicGridRadius p : ℝ) + 1) ^ 2)⁻¹ ≤ 64 * ((R : ℝ) + 1) ^ 2 := by
  classical
  let S := (univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R)
  let f (r : ℕ) : ℝ := (((r : ℝ) + 1) ^ 2)⁻¹
  change ∑ p ∈ S, f (cubicGridRadius p) ≤ _
  rw [← sum_fiberwise_of_maps_to (t := range (R + 1)) (g := cubicGridRadius)
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))]
  calc
    _ ≤ ∑ i ∈ range (R + 1), 64 * ((R : ℝ) + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hir := Nat.le_of_lt_succ (mem_range.mp hi)
      have hmem : (S.filter fun p => cubicGridRadius p = i) =
          univ.filter fun p : TorusSite N => cubicGridRadius p = i := by
        ext p
        simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro hp
        exact hp ▸ hir
      have hsum : (∑ p ∈ (univ.filter fun p : TorusSite N => cubicGridRadius p = i),
          f (cubicGridRadius p)) = (∑ _p ∈ (univ.filter fun p : TorusSite N => cubicGridRadius p = i), f i) :=
        sum_congr rfl fun p hp => congrArg f (mem_filter.mp hp).2
      rw [hmem, hsum, sum_const, nsmul_eq_mul]
      have hcard : ((univ.filter fun p : TorusSite N => cubicGridRadius p = i).card : ℝ) ≤
          8 * (2 * (i : ℝ) + 1) ^ 3 := by exact_mod_cast cubic_grid_layer_card (N := N) i
      have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hRi : (i : ℝ) ≤ R := Nat.cast_le.mpr hir
      calc
        _ ≤ (8 * (2 * (i : ℝ) + 1) ^ 3) * f i :=
          mul_le_mul_of_nonneg_right hcard (by dsimp [f]; positivity)
        _ ≤ (64 * ((i : ℝ) + 1) ^ 3) * f i := by
          have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (i : ℝ) + 1)
            (show 2 * (i : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) by linarith) 3
          have h := mul_le_mul_of_nonneg_left hcube (show (0 : ℝ) ≤ 8 by norm_num)
          rw [mul_pow] at h
          exact mul_le_mul_of_nonneg_right (by nlinarith only [h]) (by dsimp [f]; positivity)
        _ = 64 * ((i : ℝ) + 1) := by dsimp [f]; field_simp
        _ ≤ _ := by linarith
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- The positive momentum radius, including the zero mode at grid spacing. -/
@[expose] public def cubicLegRadius {N : ℕ} (p : TorusSite N) : ℕ := cubicGridRadius p + 1

private theorem cubicLegRadius_neg {N : ℕ} (p : TorusSite N) : cubicLegRadius (-p) = cubicLegRadius p := by
  simp only [cubicLegRadius, cubicGridRadius_neg]

private theorem cubicLegRadius_triangle {N : ℕ} (p q : TorusSite N) :
    cubicLegRadius (p + q) ≤ cubicLegRadius p + cubicLegRadius q := by
  have h := cubicGridRadius_add_le p q
  unfold cubicLegRadius
  omega

private theorem cubic_two_large {N : ℕ} (p q : TorusSite N) {r : ℕ}
    (h : r ≤ max (cubicLegRadius p) (max (cubicLegRadius q) (cubicLegRadius (-p - q)))) :
    (r ≤ 2 * cubicLegRadius p ∧ r ≤ 2 * cubicLegRadius q) ∨
      (r ≤ 2 * cubicLegRadius p ∧ r ≤ 2 * cubicLegRadius (-p - q)) ∨
      (r ≤ 2 * cubicLegRadius q ∧ r ≤ 2 * cubicLegRadius (-p - q)) := by
  have h₁ : cubicLegRadius (-p - q) ≤ cubicLegRadius p + cubicLegRadius q := by
    simpa only [sub_eq_add_neg, cubicLegRadius_neg] using cubicLegRadius_triangle (-p) (-q)
  have h₂ : cubicLegRadius p ≤ cubicLegRadius q + cubicLegRadius (-p - q) := by
    have hh := cubicLegRadius_triangle q (-p - q)
    rw [show q + (-p - q) = -p by abel, cubicLegRadius_neg] at hh
    exact hh
  have h₃ : cubicLegRadius q ≤ cubicLegRadius p + cubicLegRadius (-p - q) := by
    have hh := cubicLegRadius_triangle p (-p - q)
    rw [show p + (-p - q) = -q by abel, cubicLegRadius_neg] at hh
    exact hh
  omega

private theorem cubic_cov_leg {N : ℕ} [NeZero N]
    (a : ℝ) (ha : 0 < a) (S : TorusSite N → ℝ)
    (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (p : TorusSite N) :
    (S p)⁻¹ ≤ ((N : ℝ) ^ 2 / a) * (((cubicGridRadius p : ℝ) + 1) ^ 2)⁻¹ := by
  have hr : (0 : ℝ) < cubicLegRadius p := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  refine (inv_le_inv₀ (lt_of_lt_of_le (by positivity) (hS p)) (by positivity)).mpr (hS p) |>.trans_eq ?_
  simp only [cubicLegRadius, Nat.cast_add, Nat.cast_one]
  rw [inv_div, ← div_div, div_eq_mul_inv (↑N ^ 2 / a)]

private theorem cubic_cov_box {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) (S : TorusSite N → ℝ)
    (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p) (R : ℕ) :
    ∑ p ∈ (univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R), (S p)⁻¹ ≤
      ((N : ℝ) ^ 2 / a) * (64 * ((R : ℝ) + 1) ^ 2) := by
  refine (sum_le_sum fun p _ => cubic_cov_leg a ha S hS p).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cubic_grid_cov_ball (N := N) R) (by positivity)

private theorem cubic_cov_sum_shift {N : ℕ} [NeZero N] (S : TorusSite N → ℝ)
    (hS : ∀ p, 0 ≤ S p) (p : TorusSite N) (R : ℕ) (hp : cubicGridRadius p ≤ R) :
    ∑ q ∈ (univ.filter fun q : TorusSite N => cubicGridRadius q ≤ R), (S (-p - q))⁻¹ ≤
      ∑ q ∈ (univ.filter fun q : TorusSite N => cubicGridRadius q ≤ 2 * R), (S q)⁻¹ := by
  classical
  have hInj : Function.Injective (fun q : TorusSite N => -p - q) := fun x y h => by
    linear_combination -h
  have hh := Finset.sum_image (s := univ.filter (fun q : TorusSite N => cubicGridRadius q ≤ R))
    (g := fun q : TorusSite N => -p - q) (f := fun q => (S q)⁻¹) (fun _ _ _ _ h => hInj h)
  refine hh.ge.trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => inv_nonneg.mpr (hS x))
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  have hx' := (mem_filter.mp hx).2
  have he := (cubicGridRadius_add_le (-p) (-x)).trans (by
    simp only [cubicGridRadius_neg]
    omega : cubicGridRadius (-p) + cubicGridRadius (-x) ≤ 2 * R)
  exact mem_filter.mpr ⟨mem_univ _, by simpa only [sub_eq_add_neg] using he⟩

private theorem cubic_cov_triple_box {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) (S : TorusSite N → ℝ)
    (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p) (R : ℕ) :
    let B := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ R
    ∑ p ∈ B, ∑ q ∈ B, ((S p)⁻¹ + (S q)⁻¹ + (S (-p - q))⁻¹) ≤
      3 * (2 * (R : ℝ) + 1) ^ 4 * (((N : ℝ) ^ 2 / a) * (64 * ((2 * R : ℕ) + 1 : ℝ) ^ 2)) := by
  classical
  intro B
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hSp p : 0 ≤ S p := (by positivity : 0 ≤ a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans (hS p)
  let A := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ 2 * R
  let V := ∑ q ∈ A, (S q)⁻¹
  have hsub : B ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (by omega)⟩
  have hB : ∑ q ∈ B, (S q)⁻¹ ≤ V :=
    sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => inv_nonneg.mpr (hSp x)
  have hV : V ≤ ((N : ℝ) ^ 2 / a) * (64 * ((2 * R : ℕ) + 1 : ℝ) ^ 2) :=
    cubic_cov_box ha S hS _
  have hcount : (B.card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 4 := by
    exact_mod_cast cubic_grid_ball_card (N := N) R
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hshift : (∑ p ∈ B, ∑ q ∈ B, (S (-p - q))⁻¹) ≤ (B.card : ℝ) * V := by
    refine (sum_le_sum (g := fun _ => V) fun p hp => ?_).trans_eq ?_
    · exact cubic_cov_sum_shift S hSp p R (mem_filter.mp hp).2
    · simp [nsmul_eq_mul]
  have hB' := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg B.card)
  have hBV : (B.card : ℝ) * V ≤ (2 * (R : ℝ) + 1) ^ 4 *
      (((N : ℝ) ^ 2 / a) * (64 * ((2 * R : ℕ) + 1 : ℝ) ^ 2)) :=
    mul_le_mul hcount hV (sum_nonneg fun x _ => inv_nonneg.mpr (hSp x)) (by positivity)
  linarith only [hshift, hB', hBV]

private theorem cubic_shell_pointwise {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (r : ℕ) (hr : 0 < r) (p q : TorusSite N)
    (h : r ≤ max (cubicLegRadius p) (max (cubicLegRadius q) (cubicLegRadius (-p - q)))) :
    let T := a * ((r : ℝ) / 2) ^ 2 / (N : ℝ) ^ 2
    (S p)⁻¹ * (S q)⁻¹ * (S (-p - q))⁻¹ / (u + S p + S q + S (-p - q)) ^ 2 ≤
      (T⁻¹ ^ 2 / (u + T) ^ 2) * ((S p)⁻¹ + (S q)⁻¹ + (S (-p - q))⁻¹) := by
  intro T
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hSp (p : TorusSite N) : 0 < S p := by
    have hh : (0 : ℝ) < cubicLegRadius p := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact (by positivity : 0 < a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans_le (hS p)
  have hlarge (x : TorusSite N) (hx : r ≤ 2 * cubicLegRadius x) : T ≤ S x := by
    have hx' : (r : ℝ) / 2 ≤ cubicLegRadius x := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2) ha.le) (by positivity)).trans (hS x)
  let z := -p - q
  have hcore (x y w : TorusSite N) (hx : T ≤ S x) (hy : T ≤ S y) :
      (S x)⁻¹ * (S y)⁻¹ * (S w)⁻¹ / (u + S x + S y + S w) ^ 2 ≤
        (T⁻¹ ^ 2 / (u + T) ^ 2) * (S w)⁻¹ := by
    have ha' := (inv_le_inv₀ (hSp x) hT).mpr hx
    have hb' := (inv_le_inv₀ (hSp y) hT).mpr hy
    have hn : (S x)⁻¹ * (S y)⁻¹ ≤ T⁻¹ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul ha' hb' (inv_nonneg.mpr (hSp y).le) (inv_nonneg.mpr hT.le)
    have hd : u + T ≤ u + S x + S y + S w := by linarith only [hx, hSp y, hSp w]
    calc
      _ = ((S x)⁻¹ * (S y)⁻¹ / (u + S x + S y + S w) ^ 2) * (S w)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hn (sq_nonneg _)
          |>.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) hd 2))) (inv_nonneg.mpr (hSp w).le)
  have hpos : 0 ≤ T⁻¹ ^ 2 / (u + T) ^ 2 := by positivity
  rcases cubic_two_large p q h with hpq | hpz | hqz
  · exact (hcore p q z (hlarge _ hpq.1) (hlarge _ hpq.2)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [inv_nonneg.mpr (hSp p).le, inv_nonneg.mpr (hSp q).le]) hpos)
  · calc
      _ = (S p)⁻¹ * (S z)⁻¹ * (S q)⁻¹ / (u + S p + S z + S q) ^ 2 := by ring
      _ ≤ _ := (hcore p z q (hlarge _ hpz.1) (hlarge _ hpz.2)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [inv_nonneg.mpr (hSp p).le, inv_nonneg.mpr (hSp z).le]) hpos)
  · calc
      _ = (S q)⁻¹ * (S z)⁻¹ * (S p)⁻¹ / (u + S q + S z + S p) ^ 2 := by ring
      _ ≤ _ := (hcore q z p (hlarge _ hqz.1) (hlarge _ hqz.2)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [inv_nonneg.mpr (hSp q).le, inv_nonneg.mpr (hSp z).le]) hpos)

/-- With a quadratic lower bound on the dispersion, the contribution of
one dyadic shell of momentum pairs is bounded by the shell volume times
the three covariance factors and the squared rate denominator. -/
public theorem cubic_momentum_shell {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (r : ℕ) (hr : 0 < r) :
    let B := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ 2 * r
    let T := a * ((r : ℝ) / 2) ^ 2 / (N : ℝ) ^ 2
    let Q := fun p q : TorusSite N => max (cubicLegRadius p) (max (cubicLegRadius q) (cubicLegRadius (-p - q)))
    (∑ p ∈ B, ∑ q ∈ B, if r ≤ Q p q ∧ Q p q ≤ 2 * r then
      (S p)⁻¹ * (S q)⁻¹ * (S (-p - q))⁻¹ / (u + S p + S q + S (-p - q)) ^ 2 else 0) /
        (N : ℝ) ^ 8 ≤
      48000000 / a ^ 3 * ((r : ℝ) / N) ^ 2 / (u + T) ^ 2 := by
  classical
  intro B T Q
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hSp (p : TorusSite N) : 0 < S p := by
    have hh : (0 : ℝ) < cubicLegRadius p := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact (by positivity : 0 < a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans_le (hS p)
  let E := T⁻¹ ^ 2 / (u + T) ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hPt p q : (if r ≤ Q p q ∧ Q p q ≤ 2 * r then
      (S p)⁻¹ * (S q)⁻¹ * (S (-p - q))⁻¹ / (u + S p + S q + S (-p - q)) ^ 2 else 0) ≤
        E * ((S p)⁻¹ + (S q)⁻¹ + (S (-p - q))⁻¹) := by
    split_ifs with h
    · exact cubic_shell_pointwise ha hu S hS r hr p q h.1
    · exact mul_nonneg hE (add_nonneg (add_nonneg
        (inv_nonneg.mpr (hSp p).le) (inv_nonneg.mpr (hSp q).le)) (inv_nonneg.mpr (hSp (-p - q)).le))
  refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ => hPt p q)
    (by positivity)).trans ?_
  simp only [← mul_sum]
  have hbox := cubic_cov_triple_box ha S hS (2 * r)
  change (∑ p ∈ B, ∑ q ∈ B, _) ≤ _ at hbox
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₄ : 2 * ((2 * r : ℕ) : ℝ) + 1 ≤ 5 * (r : ℝ) := by push_cast; linarith
  have h₂ : ((2 * (2 * r) : ℕ) : ℝ) + 1 ≤ 5 * (r : ℝ) := by push_cast; linarith
  have hbox' : (∑ p ∈ B, ∑ q ∈ B, ((S p)⁻¹ + (S q)⁻¹ + (S (-p - q))⁻¹)) ≤
      3000000 * ((N : ℝ) ^ 2 / a) * (r : ℝ) ^ 6 := by
    refine hbox.trans ?_
    calc
      _ ≤ 3 * (5 * (r : ℝ)) ^ 4 * (((N : ℝ) ^ 2 / a) * (64 * (5 * (r : ℝ)) ^ 2)) := by
        gcongr
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbox' hE) (by positivity)).trans_eq ?_
  dsimp [E, T]
  field_simp
  ring

end Phi44.Proofs
