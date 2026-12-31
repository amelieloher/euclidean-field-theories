module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.WeightedForm

/-!
# Geometry for the local cumulant estimate

Uniform sums and the separating set used in paper lines 1341 and 1343–1349.
-/

open Finset

namespace Phi44.Proofs.Split

public theorem dist_nonneg {M : ℕ} (u v : TorusSite M) : 0 ≤ torusDist u v :=
  coercive_dist_nonneg _ _

public theorem dist_self {M : ℕ} (u : TorusSite M) : torusDist u u = 0 :=
  coercive_dist_self _

public theorem dist_symm {M : ℕ} (u v : TorusSite M) : torusDist u v = torusDist v u :=
  coercive_dist_comm _ _

public theorem dist_triangle {M : ℕ} [NeZero M] (u v w : TorusSite M) :
    torusDist u w ≤ torusDist u v + torusDist v w :=
  coercive_dist_triangle _ _ _

/-- A coarse centre within four block widths in graph distance. -/
public theorem near_center {b M : ℕ} [NeZero b] [NeZero M] (u : TorusSite (b * M)) :
    ∃ y : TorusSite M, torusDist1 u (scaleSite b y) ≤ 4 * b := by
  let y : TorusSite M := fun k => ((u k).val / b : ℕ)
  refine ⟨y, ?_⟩
  have hc (k : Fin 4) : cdist (u k) (scaleSite b y k) ≤ b := by
    have hu := ZMod.val_lt (u k)
    have hdiv : (u k).val / b < M := (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr (by
      exact hu.trans_le (Nat.mul_comm b M).le)
    have hy : (y k).val = (u k).val / b := by
      exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hdiv)
    have he : u k - scaleSite b y k = (((u k).val % b : ℕ) : ZMod (b * M)) := by
      rw [scaleSite, hy]
      conv_lhs => lhs; rw [← ZMod.natCast_zmod_val (u k)]
      have hm := Nat.mod_add_div (u k).val b
      have hh := congrArg (fun n : ℕ => (n : ZMod (b * M))) hm
      push_cast at hh
      push_cast
      linear_combination hh.symm
    have hm := Nat.mod_lt (u k).val (NeZero.pos b)
    have hb : b ≤ b * M := Nat.le_mul_of_pos_right _ (NeZero.pos M)
    exact (min_le_left _ _).trans (by
      rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (hm.trans_le hb)]
      exact hm.le)
  calc
    _ ≤ ∑ _ : Fin 4, b := sum_le_sum fun k _ => hc k
    _ = _ := by simp

/-- Uniform sum of the coarse weights used to normalize Jensen at line 1341. -/
public theorem coarse_weight_upper {c : ℝ} (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∀ (b M : ℕ) [NeZero b] [NeZero M] (u : TorusSite (b * M)),
      ∑ y, Real.exp (-c * torusDist u (scaleSite b y) / b) ≤ A := by
  obtain ⟨K, hK, hrow⟩ := torusDist1_exp_row_le (show 0 < c / 2 by positivity)
  refine ⟨Real.exp (2 * c) * K, by positivity, ?_⟩
  intro b M _ _ u
  obtain ⟨y₀, hy₀⟩ := near_center u
  have hb : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  refine le_trans (sum_le_sum (g := fun y => Real.exp (2 * c) *
    Real.exp (-(c / 2) * (torusDist1 y₀ y : ℝ))) fun y _ => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_exp]
    have h := torusDist1_triangle (scaleSite b y₀) u (scaleSite b y)
    rw [torusDist1_scaleSite, torusDist1_symm (scaleSite b y₀) u] at h
    have h' : (b : ℝ) * (torusDist1 y₀ y : ℝ) ≤
        4 * (b : ℝ) + 2 * torusDist u (scaleSite b y) := calc
      _ ≤ (torusDist1 u (scaleSite b y₀) : ℝ) + (torusDist1 u (scaleSite b y) : ℝ) := by
        exact_mod_cast h
      _ ≤ _ := add_le_add (by exact_mod_cast hy₀) (torusDist1_le_two_dist _ _)
    apply (div_le_iff₀ hb).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h' hc.le]
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow M y₀) (Real.exp_pos _).le

/-- Fine exponential weights have uniformly bounded row sums. -/
public theorem fine_weight_upper {r : ℝ} (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∀ (M : ℕ) [NeZero M] (u : TorusSite M),
      ∑ v, Real.exp (-r * torusDist u v) ≤ A := by
  obtain ⟨K, hK, hrow⟩ := torusDist1_exp_row_le (show 0 < r / 2 by positivity)
  refine ⟨K, hK, fun M _ u => (sum_le_sum fun v _ => ?_).trans (hrow M u)⟩
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (torusDist1_le_two_dist u v) hr.le]

/-- The gap argument of line 1343, using the distance from the first site of
the specified pair. If all the half-open intervals before the second site
were occupied, the second site would give an extra index. -/
public theorem separating_set {M l : ℕ} [NeZero M] (hl : 2 ≤ l)
    (x : Fin l → TorusSite M) (i j : Fin l) :
    ∃ S : Finset (Fin l), S.Nonempty ∧ S ≠ univ ∧
      ∀ a ∈ S, ∀ b ∉ S, torusDist (x i) (x j) / l ≤ torusDist (x a) (x b) := by
  classical
  let d := torusDist (x i) (x j)
  let t := d / (l : ℝ)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hD : (l : ℝ) * t = d := by dsimp [t]; field_simp
  rcases (dist_nonneg (x i) (x j)).eq_or_lt with hz | hp
  · refine ⟨{i}, singleton_nonempty _, ?_, fun a _ b _ => ?_⟩
    · intro he
      have hh := congrArg card he
      simp at hh
      omega
    · rw [← hz, zero_div]
      exact dist_nonneg _ _
  have ht : 0 < t := div_pos hp hl'
  let a (k : Fin l) : ℝ := (k : ℕ) * t
  have gap : ∃ k : Fin l, ∀ u : Fin l,
      ¬ (a k ≤ torusDist (x i) (x u) ∧ torusDist (x i) (x u) < a k + t) := by
    by_contra! h
    choose f hf using h
    have fne (k : Fin l) : f k ≠ j := by
      intro he
      have hkl : ((k : ℕ) : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hh := (hf k).2
      rw [he] at hh
      dsimp [a] at hh
      nlinarith only [hh, hD, mul_le_mul_of_nonneg_right hkl ht.le]
    let F (k : Fin l) : ↥(univ.erase j) := ⟨f k, mem_erase.mpr ⟨fne k, mem_univ _⟩⟩
    have hfmono (k m : Fin l) (hkm : k < m) : f k ≠ f m := by
      intro he
      have hkm' : ((k : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hkm
      have h₁ := (hf k).2
      have h₂ := (hf m).1
      rw [he] at h₁
      dsimp [a] at h₁ h₂
      nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right hkm' ht.le]
    have hF : Function.Injective F := by
      intro k m hkm
      have he : f k = f m := congrArg Subtype.val hkm
      rcases lt_trichotomy k m with hlt | hEq | hgt
      · exact (hfmono k m hlt he).elim
      · exact hEq
      · exact (hfmono m k hgt he.symm).elim
    have hh := Fintype.card_le_of_injective F hF
    simp at hh
    omega
  obtain ⟨k, hk⟩ := gap
  let S := univ.filter fun u => torusDist (x i) (x u) < a k
  have hi : i ∈ S := by
    have hh := hk i
    rw [dist_self] at hh
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [dist_self]
    exact lt_of_not_ge fun h => hh ⟨h, by linarith only [ht, (show 0 ≤ a k by dsimp [a]; positivity)]⟩
  have hj : j ∉ S := by
    intro h
    have hh := (mem_filter.mp h).2
    have hk' : ((k : ℕ) : ℝ) ≤ l := by exact_mod_cast k.isLt.le
    dsimp [a] at hh
    nlinarith only [hh, hD, mul_le_mul_of_nonneg_right hk' ht.le]
  refine ⟨S, ⟨i, hi⟩, fun h => hj (h ▸ mem_univ j), ?_⟩
  intro u hu v hv
  have hu' := (mem_filter.mp hu).2
  have hv' : a k ≤ torusDist (x i) (x v) :=
    le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hv'' : a k + t ≤ torusDist (x i) (x v) :=
    le_of_not_gt fun h => hk v ⟨hv', h⟩
  have htri := dist_triangle (x i) (x u) (x v)
  linarith only [hu', hv'', htri]

end Phi44.Proofs.Split
