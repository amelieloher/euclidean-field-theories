module

public import SigmaModel.Proofs.Screen.CommTwo.Tiles
public import SigmaModel.Proofs.Screen.CommTwo.ProfileBounds
public import SigmaModel.Proofs.Screen.CommTwo.Counting
import Mathlib.Tactic.Positivity

/-! Multiscale differences of the two-form coefficient, L6034–L6041. -/

@[expose] public section

namespace SigmaModel.ScreenCommTwo

open Finset

noncomputable section

namespace Chart

variable {t w : ℕ}

def apart (c : Chart t w) (j : ℕ) (x y : Site t w) : Prop :=
  ∀ u ∈ c.cell j x, ∀ v ∈ c.cell j y, 10 * c.L ^ j ≤ siteMaxDist u v

theorem apart_down (c : Chart t w) {i j : ℕ} (hi : i ≤ c.k) (hij : i ≤ j)
    {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X)
    (h : c.apart j x y) : c.apart i x y := by
  intro u hu v hv
  exact (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by have := c.hL; omega : 0 < c.L) hij)).trans
    (h u (c.nested hi hij hx hu) v (c.nested hi hij hy hv))

theorem not_apart_dist (c : Chart t w) {j : ℕ} {x y : Site t w}
    (hx : x ∈ c.X) (hy : y ∈ c.X) (h : ¬ c.apart j x y) :
    siteMaxDist x y ≤ 14 * c.L ^ j := by
  unfold apart at h
  push Not at h
  obtain ⟨u, hu, v, hv, hdist⟩ := h
  have h₁ := c.cell_dist hx hu
  have h₂ := c.cell_dist hy hv
  have h₃ := maxDist_triangle x u y
  have h₄ := maxDist_triangle u v y
  rw [maxDist_symm v y] at h₄
  omega

def approx (c : Chart t w) (f : Site t w → Site t w → ℝ)
    (j : ℕ) (x y : Site t w) : ℝ :=
  open Classical in
  if c.apart j x y then f (c.rep (c.cell j x)) (c.rep (c.cell j y)) else 0

def diff (c : Chart t w) (f : Site t w → Site t w → ℝ)
    (j : ℕ) (x y : Site t w) : ℝ :=
  if j = c.J then c.approx f j x y else c.approx f j x y - c.approx f (j + 1) x y

def remainder (c : Chart t w) (f : Site t w → Site t w → ℝ) (x y : Site t w) : ℝ :=
  open Classical in
  if c.apart 0 x y then 0 else f x y

theorem approx_eq (c : Chart t w) (f : Site t w → Site t w → ℝ) {i j : ℕ}
    (hi : i ≤ c.k) (hij : i ≤ j) {x y x' y' : Site t w}
    (hx : x ∈ c.X) (hy : y ∈ c.X) (hx' : x' ∈ c.cell i x) (hy' : y' ∈ c.cell i y) :
    c.approx f j x' y' = c.approx f j x y := by
  have e₁ := c.ancestor_eq hi hij hx hx'
  have e₂ := c.ancestor_eq hi hij hy hy'
  unfold approx apart
  simp only [e₁, e₂]
  split_ifs <;> rfl

theorem diff_eq (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) {x y x' y' : Site t w}
    (hx : x ∈ c.X) (hy : y ∈ c.X) (hx' : x' ∈ c.cell j x) (hy' : y' ∈ c.cell j y) :
    c.diff f j x' y' = c.diff f j x y := by
  unfold diff
  rw [c.approx_eq f hj le_rfl hx hy hx' hy',
    c.approx_eq f hj (Nat.le_succ j) hx hy hx' hy']

theorem diff_eq_zero_of_not_apart (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X)
    (h : ¬ c.apart j x y) : c.diff f j x y = 0 := by
  have h' : ¬ c.apart (j + 1) x y := fun h' =>
    h (c.apart_down hj (Nat.le_succ j) hx hy h')
  simp [diff, approx, h, h']

theorem approx_zero_level (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X) :
    c.approx f 0 x y + c.remainder f x y = f x y := by
  have ex : c.cell 0 x = {x} := by simpa [cell] using tile_one c.hb hx
  have ey : c.cell 0 y = {y} := by simpa [cell] using tile_one c.hb hy
  have rx : c.rep (c.cell 0 x) = x := by
    have h := c.rep_mem (j := 0) (c.tile_mem hx)
    rw [ex, Finset.mem_singleton] at h
    simpa only [ex] using h
  have ry : c.rep (c.cell 0 y) = y := by
    have h := c.rep_mem (j := 0) (c.tile_mem hy)
    rw [ey, Finset.mem_singleton] at h
    simpa only [ey] using h
  by_cases h : c.apart 0 x y <;> simp [approx, remainder, h, rx, ry]

theorem telescope (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X) :
    f x y = c.remainder f x y + ∑ j ∈ range (c.J + 1), c.diff f j x y := by
  rw [Finset.sum_range_succ, show c.diff f c.J x y = c.approx f c.J x y by simp [diff]]
  have hsum : (∑ j ∈ range c.J, c.diff f j x y) =
      c.approx f 0 x y - c.approx f c.J x y := by
    rw [← Finset.sum_range_sub' (fun j => c.approx f j x y)]
    apply Finset.sum_congr rfl
    intro i hi
    simp [diff, (Finset.mem_range.mp hi).ne]
  rw [hsum]
  linarith [c.approx_zero_level f hx hy]

theorem not_apart_zero (c : Chart t w) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X) :
    ¬ c.apart 0 x y ↔ siteMaxDist x y < 10 := by
  have ex : c.cell 0 x = {x} := by simpa [cell] using tile_one c.hb hx
  have ey : c.cell 0 y = {y} := by simpa [cell] using tile_one c.hb hy
  unfold apart
  simp [ex, ey]

theorem diff_bound_top (c : Chart t w) {f : Site t w → Site t w → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x y, |f x y| ≤ C) (x y : Site t w) :
    |c.diff f c.J x y| ≤ C := by
  rw [show c.diff f c.J x y = c.approx f c.J x y by simp [diff]]
  unfold approx
  split_ifs
  · exact hf _ _
  · simpa using hC

theorem diff_bound_birth (c : Chart t w) {f : Site t w → Site t w → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x y, |f x y| ≤ C) {j : ℕ} (hj : j < c.J)
    {x y : Site t w} (h : ¬ c.apart (j + 1) x y) : |c.diff f j x y| ≤ C := by
  simp only [diff, ite_eq_right hj.ne, approx, ite_eq_right h, sub_zero]
  split_ifs
  · exact hf _ _
  · simpa using hC

theorem diff_bound_change (c : Chart t w) {f : Site t w → Site t w → ℝ} {D : ℝ}
    (hD : 0 ≤ D)
    (hf : ∀ x y x' y', |f x y - f x' y'| ≤
      D * ((siteMaxDist x x' : ℝ) + siteMaxDist y y'))
    {j : ℕ} (hj : j < c.J) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X)
    (h : c.apart (j + 1) x y) :
    |c.diff f j x y| ≤ 8 * D * (c.L ^ (j + 1) : ℕ) := by
  have hjk := hj.le.trans c.hJk
  have h₀ := c.apart_down hjk (Nat.le_succ j) hx hy h
  simp only [diff, ite_eq_right hj.ne, approx, ite_eq_left h₀, ite_eq_left h]
  have hrep (z : Site t w) (hz : z ∈ c.X) :
      siteMaxDist (c.rep (c.cell j z)) (c.rep (c.cell (j + 1) z)) ≤
        4 * c.L ^ (j + 1) := by
    have h₁ := c.cell_dist hz (c.rep_mem (c.tile_mem (j := j + 1) hz))
    have h₂ := c.cell_dist hz (c.nested hjk (Nat.le_succ j) hz
      (c.rep_mem (c.tile_mem (j := j) hz)))
    have h₃ := maxDist_triangle (c.rep (c.cell j z)) z (c.rep (c.cell (j + 1) z))
    rw [maxDist_symm (c.rep (c.cell j z)) z] at h₃
    change siteMaxDist z (c.rep (c.cell j z)) ≤ 2 * c.L ^ (j + 1) at h₂
    omega
  refine (hf _ _ _ _).trans ?_
  have hsum : (siteMaxDist (c.rep (c.cell j x)) (c.rep (c.cell (j + 1) x)) : ℝ) +
      siteMaxDist (c.rep (c.cell j y)) (c.rep (c.cell (j + 1) y)) ≤
      8 * (c.L ^ (j + 1) : ℕ) := by
    exact_mod_cast (show _ + _ ≤ 8 * c.L ^ (j + 1) by
      have := hrep x hx
      have := hrep y hy
      omega)
  calc
    _ ≤ D * (8 * (c.L ^ (j + 1) : ℕ)) := mul_le_mul_of_nonneg_left hsum hD
    _ = _ := by ring

theorem diff_support (c : Chart t w) {f : Site t w → Site t w → ℝ} {v : ℝ}
    (hv : (c.L ^ c.J : ℕ) ≤ v)
    (hf : ∀ x y, 2 * v ≤ siteMaxDist x y → f x y = 0)
    {j : ℕ} (hj : j ≤ c.J) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X)
    (h : 6 * v ≤ siteMaxDist x y) : c.diff f j x y = 0 := by
  have zero_approx (i : ℕ) (hi : i ≤ c.J) : c.approx f i x y = 0 := by
    unfold approx
    split_ifs
    · have h₁ := c.cell_dist hx (c.rep_mem (c.tile_mem (j := i) hx))
      have h₂ := c.cell_dist hy (c.rep_mem (c.tile_mem (j := i) hy))
      have h₃ := maxDist_triangle x (c.rep (c.cell i x)) y
      have h₄ := maxDist_triangle (c.rep (c.cell i x)) (c.rep (c.cell i y)) y
      rw [maxDist_symm (c.rep (c.cell i y)) y] at h₄
      have h₅ : (siteMaxDist x y : ℝ) ≤
          4 * (c.L ^ i : ℕ) + siteMaxDist (c.rep (c.cell i x)) (c.rep (c.cell i y)) := by
        exact_mod_cast (show _ ≤ 4 * c.L ^ i + _ by omega)
      have hpow : ((c.L ^ i : ℕ) : ℝ) ≤ v := by
        exact (by exact_mod_cast Nat.pow_le_pow_right (by have := c.hL; omega) hi :
          ((c.L ^ i : ℕ) : ℝ) ≤ (c.L ^ c.J : ℕ)).trans hv
      exact hf _ _ (by linarith)
    · rfl
  by_cases htop : j = c.J
  · simp [diff, htop, zero_approx c.J le_rfl]
  · simp [diff, htop, zero_approx j hj, zero_approx (j + 1) (by omega)]

def tileCoeff (c : Chart t w) (f : Site t w → Site t w → ℝ) (j : ℕ)
    (P : Finset (Site t w) × Finset (Site t w)) : ℝ :=
  c.diff f j (c.rep P.1) (c.rep P.2)

theorem tileCoeff_eq (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X) :
    c.tileCoeff f j (c.pairCell j (x, y)) = c.diff f j x y :=
  c.diff_eq f hj hx hy (c.rep_mem (c.tile_mem hx)) (c.rep_mem (c.tile_mem hy))

def separated (c : Chart t w) (j : ℕ) :
    Finset (Finset (Site t w) × Finset (Site t w)) :=
  open Classical in
  (c.tiles j ×ˢ c.tiles j).filter fun P =>
    ∀ x ∈ P.1, ∀ y ∈ P.2, 10 * c.L ^ j ≤ siteMaxDist x y

theorem tileCoeff_zero (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) {P : Finset (Site t w) × Finset (Site t w)}
    (hP : P ∈ c.tiles j ×ˢ c.tiles j) (h : P ∉ c.separated j) :
    c.tileCoeff f j P = 0 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hP
  obtain ⟨x, hx, ex⟩ := c.tile_rep h₁
  obtain ⟨y, hy, ey⟩ := c.tile_rep h₂
  have he : c.pairCell j (x, y) = P := Prod.ext ex ey
  rw [← he, c.tileCoeff_eq f hj hx hy]
  apply c.diff_eq_zero_of_not_apart f hj hx hy
  intro ha
  apply h
  refine Finset.mem_filter.mpr ⟨hP, ?_⟩
  rw [← ex, ← ey]
  exact ha

private theorem pair_count_real (X : Finset (Site t w))
    (p : Site t w × Site t w → Prop) [DecidablePred p] {v : ℝ} (hv : 1 ≤ v)
    (hp : ∀ x ∈ X, ∀ y ∈ X, p (x, y) → (siteMaxDist x y : ℝ) ≤ 6 * v) :
    (((X ×ˢ X).filter p).card : ℝ) ≤ 225 * v ^ 2 * X.card := by
  let R := ⌈6 * v⌉₊
  have hcount := pairCardLEOfDist X X p R (fun x hx y hy hxy => by
    exact_mod_cast (hp x hx y hy hxy).trans (Nat.le_ceil _))
  have hc : (((X ×ˢ X).filter p).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 2 * X.card := by
    exact_mod_cast hcount
  have hR : (R : ℝ) < 6 * v + 1 := Nat.ceil_lt_add_one (by positivity)
  refine hc.trans ?_
  calc
    _ ≤ (15 * v) ^ 2 * X.card := by
      gcongr
      linarith
    _ = _ := by ring

private theorem weighted_count (X : Finset (Site t w))
    (p : Site t w × Site t w → Prop) [DecidablePred p] (R : ℝ) :
    (∑ z ∈ X ×ˢ X, if p z then R else 0) = ((X ×ˢ X).filter p).card * R := by
  rw [← Finset.sum_filter]
  simp

theorem coefficient_budget (c : Chart t w) {C v : ℝ} (hC : 0 ≤ C)
    (hv : (c.L ^ c.J : ℕ) ≤ v) {f : Site t w → Site t w → ℝ}
    (hf : ∀ x y, |f x y| ≤ C)
    (hzero : ∀ x y, 2 * v ≤ siteMaxDist x y → f x y = 0)
    (hlip : ∀ x y x' y', |f x y - f x' y'| ≤
      C / (c.L ^ c.J : ℕ) * ((siteMaxDist x x' : ℝ) + siteMaxDist y y'))
    {j : ℕ} (hj : j ≤ c.J) :
    (∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2) ≤
      (16000 * (c.L : ℝ) ^ 2 * C ^ 2) * c.X.card * v ^ 2 *
        ((c.L ^ j : ℕ) / (c.L ^ c.J : ℕ) : ℝ) ^ 2 := by
  classical
  let r : ℝ := (c.L ^ c.J : ℕ)
  let e : ℝ := (c.L ^ j : ℕ)
  let N : ℝ := c.X.card
  have hr : 1 ≤ r := by
    dsimp only [r]
    exact_mod_cast (show 1 ≤ c.L ^ c.J from c.pos c.J)
  have he : 1 ≤ e := by
    dsimp only [e]
    exact_mod_cast (show 1 ≤ c.L ^ j from c.pos j)
  have hL : (2 : ℝ) ≤ c.L := by exact_mod_cast c.hL
  have hrv : r ≤ v := hv
  let support (z : Site t w × Site t w) := (siteMaxDist z.1 z.2 : ℝ) < 6 * v
  have hs : (((c.X ×ˢ c.X).filter support).card : ℝ) ≤ 225 * v ^ 2 * N :=
    pair_count_real c.X support (hr.trans hrv) (fun _ _ _ _ hz => hz.le)
  by_cases htop : j = c.J
  · have heq : e = r := by simp [e, r, htop]
    have hbound : (∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2) ≤
        ∑ z ∈ c.X ×ˢ c.X, if support z then C ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      split_ifs with hh
      · rw [htop, ← sq_abs (c.diff f c.J z.1 z.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (c.diff_bound_top hC hf _ _) _
      · rw [c.diff_support hv hzero hj hx hy (le_of_not_gt hh)]
        norm_num
    rw [weighted_count] at hbound
    refine hbound.trans ?_
    change _ ≤ 16000 * (c.L : ℝ) ^ 2 * C ^ 2 * N * v ^ 2 * (e / r) ^ 2
    rw [heq, div_self (by linarith : r ≠ 0), one_pow, mul_one]
    calc
      _ ≤ (225 * v ^ 2 * N) * C ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ ≤ _ := by
        have hL₂ : 1 ≤ (c.L : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hL₂)
          (show 0 ≤ C ^ 2 * N * v ^ 2 by positivity)]
  · let born (z : Site t w × Site t w) := ¬ c.apart (j + 1) z.1 z.2
    have hcount := pairCardLEOfDist c.X c.X born (14 * c.L ^ (j + 1))
      (fun x hx y hy h => c.not_apart_dist hx hy h)
    have hb : (((c.X ×ˢ c.X).filter born).card : ℝ) ≤
        (29 * (c.L : ℝ) * e) ^ 2 * N := by
      have h : (((c.X ×ˢ c.X).filter born).card : ℝ) ≤
          (2 * (14 * (c.L ^ (j + 1) : ℕ) : ℕ) + 1) ^ 2 * N := by
        dsimp only [N]
        exact_mod_cast hcount
      refine h.trans ?_
      push_cast
      have hbase : 2 * (14 * (c.L : ℝ) * e) + 1 ≤ 29 * (c.L : ℝ) * e := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr he)]
      have eq : ((c.L ^ (j + 1) : ℕ) : ℝ) = (c.L : ℝ) * e := by
        dsimp only [e]
        push_cast
        rw [pow_succ, mul_comm]
      have eq' : (c.L : ℝ) ^ (j + 1) = (c.L : ℝ) * e := by exact_mod_cast eq
      rw [eq']
      rw [← mul_assoc 14]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 2) (by positivity)
    let D : ℝ := 8 * (C / r) * (c.L : ℝ) * e
    have hD : 0 ≤ D := by positivity
    have hbound : (∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2) ≤
        ∑ z ∈ c.X ×ˢ c.X, ((if born z then C ^ 2 else 0) +
          (if support z then D ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      by_cases hborn : born z
      · have hc := c.diff_bound_birth hC hf (lt_of_le_of_ne hj htop) hborn
        have hs' : 0 ≤ if support z then D ^ 2 else 0 := by split_ifs <;> positivity
        rw [ite_eq_left hborn, ← sq_abs (c.diff f j z.1 z.2)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans (le_add_of_nonneg_right hs')
      · rw [ite_eq_right hborn, zero_add]
        by_cases hsupp : support z
        · have hc := c.diff_bound_change (div_nonneg hC (by linarith : 0 ≤ r)) hlip
            (lt_of_le_of_ne hj htop) hx hy (not_not.mp hborn)
          rw [ite_eq_left hsupp, ← sq_abs (c.diff f j z.1 z.2)]
          apply pow_le_pow_left₀ (abs_nonneg _)
          convert hc using 1
          dsimp [D, e, r]
          push_cast
          rw [pow_succ]
          ring
        · rw [ite_eq_right hsupp, c.diff_support hv hzero hj hx hy (le_of_not_gt hsupp)]
          norm_num
    rw [Finset.sum_add_distrib, weighted_count, weighted_count] at hbound
    refine hbound.trans ((add_le_add (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _))).trans ?_)
    change _ ≤ 16000 * (c.L : ℝ) ^ 2 * C ^ 2 * N * v ^ 2 * (e / r) ^ 2
    dsimp only [D]
    have hrp : 0 < r := by linarith
    have hv₂ : r ^ 2 ≤ v ^ 2 := by gcongr
    have H : 0 ≤ (c.L : ℝ) ^ 2 * C ^ 2 * N * e ^ 2 := by positivity
    calc
      _ = (841 * r ^ 2 + 14400 * v ^ 2) * ((c.L : ℝ) ^ 2 * C ^ 2 * N * e ^ 2) /
          r ^ 2 := by
        field_simp [hrp.ne']
        ring
      _ ≤ (16000 * v ^ 2) * ((c.L : ℝ) ^ 2 * C ^ 2 * N * e ^ 2) / r ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg v]) H
      _ = _ := by ring

theorem tile_budget (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) :
    (∑ P ∈ c.separated j, c.tileCoeff f j P ^ 2 * P.1.card * P.2.card) ≤
      ∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2 := by
  classical
  have hs : c.separated j ⊆ c.tiles j ×ˢ c.tiles j := Finset.filter_subset _ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq ?_
  have hsum := c.sum_pairs hj (c.tileCoeff f j) (fun _ d => d ^ 2)
  calc
    _ = ∑ P ∈ c.tiles j ×ˢ c.tiles j, ∑ _z ∈ P.1 ×ˢ P.2, c.tileCoeff f j P ^ 2 := by
      apply Finset.sum_congr rfl
      intro P _
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ = ∑ z ∈ c.X ×ˢ c.X, c.tileCoeff f j (c.pairCell j z) ^ 2 := hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      exact congrArg (fun a : ℝ => a ^ 2) (c.tileCoeff_eq f hj hx hy)

end Chart

end

end SigmaModel.ScreenCommTwo

