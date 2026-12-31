module

public import Phi44.Defs.S7.Torus
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A torus partition for Lemma 12.5

A maximal separated set covers the torus. The signed coordinate lifts of
its centers close to a given point occupy distinct boxes of a fixed grid.
Normalizing the tent functions yields the squared partition at line 4178.
-/

open Finset

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem locality_cdist_lift (a b : ZMod L) :
    cdist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, show b - a = -(a - b) by abel]
  by_cases h : a - b = 0
  · simp [h]
  · have : NeZero (a - b) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (a - b)]

private theorem locality_cdist_le_lift_sub (x y z : ZMod L) :
    cdist y z ≤ ((y - x).valMinAbs - (z - x).valMinAbs).natAbs := by
  rw [locality_cdist_lift]
  apply ZMod.natAbs_min_of_le_div_two L
  · rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    abel
  · exact ZMod.natAbs_valMinAbs_le _

omit [NeZero L] in
private theorem locality_coord_le_dist (x y : TorusSite L) (k : Fin 4) :
    (cdist (x k) (y k) : ℝ) ≤ torusDist x y := by
  unfold torusDist
  rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg ((cdist (x j) (y j) : ℕ) : ℝ))
    (mem_univ k))

private theorem locality_exists_net (r : ℝ) (hr : 0 ≤ r) :
    ∃ S : Finset (TorusSite L),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < torusDist a b) ∧
        ∀ x, ∃ a ∈ S, torusDist x a ≤ r := by
  classical
  let P (S : Finset (TorusSite L)) := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < torusDist a b
  let pool := (univ : Finset (TorusSite L)).powerset.filter P
  have hp : pool.Nonempty := ⟨∅, by simp [pool, P]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image pool card hp
  have hsep := (mem_filter.mp hS).2
  refine ⟨S, hsep, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ S := fun hx => (by simpa only [coercive_dist_self] using h x hx : r < 0).not_ge hr
  have hi : P (insert x S) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haS
    · rcases mem_insert.mp hb with rfl | hbS
      · exact (hab rfl).elim
      · exact h b hbS
    · rcases mem_insert.mp hb with rfl | hbS
      · rw [coercive_dist_comm]
        exact h a haS
      · exact hsep a haS b hbS hab
  have hcard := hmax (insert x S) (mem_filter.mpr ⟨by simp, hi⟩)
  rw [card_insert_of_notMem hx] at hcard
  omega

private theorem locality_net_overlap {S : Finset (TorusSite L)} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < torusDist a b) (x : TorusSite L) :
    (S.filter fun a => torusDist x a < 2 * r).card ≤ 8 ^ 4 := by
  classical
  let T := S.filter fun a => torusDist x a < 2 * r
  let v (a : TorusSite L) (k : Fin 4) : ℝ := ((a k - x k).valMinAbs : ℤ)
  let t (a : TorusSite L) (k : Fin 4) := (v a k + 2 * r) / (r / 2)
  have ht (a : TorusSite L) (ha : a ∈ T) (k : Fin 4) : 0 ≤ t a k ∧ t a k < 8 := by
    have hh : |v a k| < 2 * r := by
      have hb := (locality_coord_le_dist a x k).trans_lt
        ((coercive_dist_comm x a) ▸ (mem_filter.mp ha).2)
      change |((a k - x k).valMinAbs : ℝ)| < 2 * r
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [locality_cdist_lift] at hb
    rw [abs_lt] at hh
    exact ⟨div_nonneg (by dsimp [v]; dsimp [v] at hh; linarith only [hh.1]) (by positivity),
      (div_lt_iff₀ (by positivity : 0 < r / 2)).mpr (by linarith only [hh.2])⟩
  let code (a : T) (k : Fin 4) : Fin 8 := ⟨⌊t a k⌋₊,
    (Nat.floor_lt (ht a a.property k).1).mpr (by exact_mod_cast (ht a a.property k).2)⟩
  have hinj : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hbound (k : Fin 4) : (cdist (a.val k) (b.val k) : ℝ) ≤ r / 2 := by
      have he := congrArg (fun c : Fin 4 → Fin 8 => (c k).val) hab
      change ⌊t a k⌋₊ = ⌊t b k⌋₊ at he
      have ha₁ := Nat.floor_le (ht a a.property k).1
      have hb₁ := Nat.floor_le (ht b b.property k).1
      have ha₂ := Nat.lt_floor_add_one (t a k)
      have hb₂ := Nat.lt_floor_add_one (t b k)
      rw [← he] at hb₁ hb₂
      have hδ : |t a k - t b k| ≤ 1 := by
        rw [abs_sub_le_iff]
        constructor <;> linarith only [ha₁, hb₁, ha₂, hb₂]
      have hδ' : t a k - t b k = (v a k - v b k) / (r / 2) := by
        dsimp [t]
        ring
      rw [hδ', abs_div, abs_of_nonneg (by positivity : 0 ≤ r / 2)] at hδ
      have hh := (div_le_iff₀ (by positivity : 0 < r / 2)).mp hδ
      have hle := locality_cdist_le_lift_sub (x k) (a.val k) (b.val k)
      have hh' : (cdist (a.val k) (b.val k) : ℝ) ≤ |v a k - v b k| := by
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hle
      simpa only [one_mul] using hh'.trans hh
    have hdist : torusDist a.val b.val ≤ r := by
      unfold torusDist
      rw [← Real.sqrt_sq hr.le]
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _k : Fin 4, (r / 2) ^ 2 :=
          sum_le_sum fun k _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound k) _
        _ = r ^ 2 := by simp; ring
    exact (hsep a (mem_filter.mp a.property).1 b (mem_filter.mp b.property).1 hne).not_ge hdist
  simpa only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, Fintype.card_coe] using
    Fintype.card_le_of_injective code hinj

private theorem locality_abs_sqrt_sub {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / 2 := by
  have ha' : 1 ≤ Real.sqrt a := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have hb' : 1 ≤ Real.sqrt b := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb
  have he : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans ha), Real.sq_sqrt (zero_le_one.trans hb)]
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith only [ha', hb']) (abs_nonneg _)

/-- The squared partition has uniformly bounded overlap and variation and
each support has diameter at most half the prescribed distance. -/
public theorem locality_partition (L : ℕ) [NeZero L] {d : ℝ} (hd : 0 < d) :
    ∃ (S : Finset (TorusSite L)) (p : TorusSite L → TorusSite L → ℝ),
      (∀ a x, 0 ≤ p a x) ∧ (∀ x, ∑ a ∈ S, p a x ^ 2 = 1) ∧
      (∀ a x y, p a x ≠ 0 → p a y ≠ 0 → torusDist x y ≤ d / 2) ∧
      (∀ x, (S.filter fun a => p a x ≠ 0).card ≤ 8 ^ 4) ∧
      (∀ a x y, |p a x - p a y| ≤ (8 * (1 + 8 * (8 : ℝ) ^ 4)) * (torusDist x y / d)) ∧
      ∀ x y, (∑ a ∈ S, (p a x - p a y) ^ 2) ≤
        (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2 * (torusDist x y / d) ^ 2 := by
  classical
  let r := d / 8
  have hr : 0 < r := by positivity
  obtain ⟨S, hsep, hcov⟩ := locality_exists_net (L := L) r hr.le
  let a (i x : TorusSite L) := max (2 - torusDist x i / r) 0
  let T (x : TorusSite L) := S.filter fun i => torusDist x i < 2 * r
  let N (x : TorusSite L) := ∑ i ∈ S, a i x ^ 2
  let p (i x : TorusSite L) := a i x / Real.sqrt (N x)
  have ha₀ (i x : TorusSite L) : 0 ≤ a i x := le_max_right _ _
  have ha₂ (i x : TorusSite L) : a i x ≤ 2 := max_le
    (sub_le_self _ (div_nonneg (coercive_dist_nonneg x i) hr.le)) (by norm_num)
  have ha_support (i x : TorusSite L) : a i x ≠ 0 ↔ torusDist x i < 2 * r := by
    change max (2 - torusDist x i / r) 0 ≠ 0 ↔ _
    rw [ne_eq, max_eq_right_iff, not_le, sub_pos, div_lt_iff₀ hr]
  have hN (x : TorusSite L) : 1 ≤ N x := by
    obtain ⟨i, hi, hdist⟩ := hcov x
    have hh : 1 ≤ a i x := (show 1 ≤ 2 - torusDist x i / r from by
      have := (div_le_one hr).mpr hdist
      linarith only [this]).trans (le_max_left _ _)
    exact (one_le_pow₀ hh).trans (single_le_sum (fun j _ => sq_nonneg (a j x)) hi)
  have hN₁ (x : TorusSite L) : 1 ≤ Real.sqrt (N x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hN x)
  have hNp (x : TorusSite L) : 0 < Real.sqrt (N x) := zero_lt_one.trans_le (hN₁ x)
  have hP (i x : TorusSite L) : p i x ≠ 0 ↔ a i x ≠ 0 :=
    ⟨fun h ha => h (by simp [p, ha]), fun h => div_ne_zero h (hNp x).ne'⟩
  have hcard (x y : TorusSite L) : (T x ∪ T y).card ≤ 2 * 8 ^ 4 :=
    (card_union_le _ _).trans (by
      have h := add_le_add (locality_net_overlap hr hsep x) (locality_net_overlap hr hsep y)
      omega)
  have hsub (x y : TorusSite L) : T x ∪ T y ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hz (x y i : TorusSite L) (hi : i ∈ S) (h : i ∉ T x ∪ T y) :
      a i x = 0 ∧ a i y = 0 := by
    constructor
    · exact not_not.mp fun hh => h (mem_union_left _ (mem_filter.mpr ⟨hi, (ha_support i x).mp hh⟩))
    · exact not_not.mp fun hh => h (mem_union_right _ (mem_filter.mpr ⟨hi, (ha_support i y).mp hh⟩))
  have hLip_a (i x y : TorusSite L) : |a i x - a i y| ≤ torusDist x y / r := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have he : (2 - torusDist x i / r) - (2 - torusDist y i / r) =
        -(torusDist x i - torusDist y i) / r := by ring
    rw [he, abs_div, abs_neg, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (coercive_dist_increment x y i) hr.le
  have hLip_N (x y : TorusSite L) :
      |N x - N y| ≤ (8 * (8 : ℝ) ^ 4) * (torusDist x y / r) := by
    have he : N x - N y = ∑ i ∈ T x ∪ T y, (a i x ^ 2 - a i y ^ 2) := by
      unfold N
      rw [← sum_sub_distrib, ← sum_subset (hsub x y)]
      intro i hi h
      rw [(hz x y i hi h).1, (hz x y i hi h).2, sub_self]
    rw [he]
    calc
      _ ≤ ∑ i ∈ T x ∪ T y, |a i x ^ 2 - a i y ^ 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T x ∪ T y, 4 * (torusDist x y / r) := by
        apply sum_le_sum
        intro i _
        rw [show a i x ^ 2 - a i y ^ 2 = (a i x - a i y) * (a i x + a i y) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (ha₀ i x) (ha₀ i y))]
        have hh := mul_le_mul (hLip_a i x y) (add_le_add (ha₂ i x) (ha₂ i y))
          (add_nonneg (ha₀ i x) (ha₀ i y)) (div_nonneg (coercive_dist_nonneg x y) hr.le)
        linarith only [hh]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hh := mul_le_mul_of_nonneg_right
          (show ((T x ∪ T y).card : ℝ) ≤ 2 * (8 : ℝ) ^ 4 by exact_mod_cast hcard x y)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg (coercive_dist_nonneg x y) hr.le))
        linarith only [hh]
  have hLip_p (i x y : TorusSite L) :
      |p i x - p i y| ≤ (8 * (1 + 8 * (8 : ℝ) ^ 4)) * (torusDist x y / d) := by
    let s := Real.sqrt (N x)
    let t := Real.sqrt (N y)
    have he : p i x - p i y = (a i x - a i y) / s + a i y * ((t - s) / (s * t)) := by
      dsimp [p]
      change a i x / s - a i y / t = _
      have hs : s ≠ 0 := (hNp x).ne'
      have ht : t ≠ 0 := (hNp y).ne'
      field_simp
      ring
    have h₁ : |(a i x - a i y) / s| ≤ torusDist x y / r := by
      rw [abs_div, abs_of_pos (hNp x)]
      exact (div_le_self (abs_nonneg _) (hN₁ x)).trans (hLip_a i x y)
    have h₂ : |a i y * ((t - s) / (s * t))| ≤ |N y - N x| := by
      rw [abs_mul, abs_of_nonneg (ha₀ i y), abs_div, abs_of_pos (mul_pos (hNp x) (hNp y))]
      have hst : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le (hN₁ x) (hN₁ y)
      have hh := mul_le_mul (ha₂ i y) ((div_le_self (abs_nonneg _) hst).trans
        (locality_abs_sqrt_sub (hN y) (hN x))) (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hh]
    rw [he]
    refine (abs_add_le ..).trans ((add_le_add h₁ (h₂.trans (hLip_N y x))).trans_eq ?_)
    rw [coercive_dist_comm y x]
    dsimp [r]
    ring
  refine ⟨S, p, fun i x => div_nonneg (ha₀ i x) (hNp x).le, ?_, ?_, ?_, hLip_p, ?_⟩
  · intro x
    simp only [p, div_pow, Real.sq_sqrt ((zero_le_one : (0 : ℝ) ≤ 1).trans (hN x))]
    rw [← sum_div]
    exact div_self (zero_lt_one.trans_le (hN x)).ne'
  · intro i x y hx hy
    have hx' := (ha_support i x).mp ((hP i x).mp hx)
    have hy' := (ha_support i y).mp ((hP i y).mp hy)
    have hh := coercive_dist_triangle x i y
    rw [coercive_dist_comm i y] at hh
    dsimp [r] at hx' hy'
    linarith only [hh, hx', hy']
  · intro x
    simpa only [hP, ha_support] using locality_net_overlap hr hsep x
  · intro x y
    rw [← sum_subset (hsub x y)]
    · calc
        _ ≤ ∑ _i ∈ T x ∪ T y, ((8 * (1 + 8 * (8 : ℝ) ^ 4)) * (torusDist x y / d)) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLip_p i x y) _
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hc : ((T x ∪ T y).card : ℝ) ≤ 2 * (8 : ℝ) ^ 4 := by exact_mod_cast hcard x y
          have hh := mul_le_mul_of_nonneg_right hc
            (sq_nonneg ((8 * (1 + 8 * (8 : ℝ) ^ 4)) * (torusDist x y / d)))
          simpa only [mul_pow, mul_assoc] using hh
    · intro i hi hh
      obtain ⟨h₁, h₂⟩ := hz x y i hi hh
      simp only [p, h₁, h₂, zero_div, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Phi44.Proofs
