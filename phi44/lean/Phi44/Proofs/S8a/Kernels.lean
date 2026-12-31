module

public import Phi44.Proofs.S8a.Kernels.Lattice
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.S7.ReferenceChain
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S8b.Coef.ReverseStep
import Phi44.Proofs.S8b.Coef.QuarticExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The kernels of one Gaussian step (paper lines 1801–1810) -/

open Filter Topology Matrix BigOperators

namespace Phi44.Proofs

private abbrev graphDist {N : ℕ} (x y : TorusSite N) : ℝ := torusDist1 x y

private theorem graph_triangle {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    graphDist x z ≤ graphDist x y + graphDist y z := by
  exact_mod_cast torusDist1_triangle x y z

private theorem graph_symm {N : ℕ} (x y : TorusSite N) : graphDist x y = graphDist y x := by
  exact congrArg (fun d : ℕ => (d : ℝ)) (torusDist1_symm x y)

private theorem graph_scale {s N : ℕ} [NeZero s] [NeZero N] (u v : TorusSite N) :
    graphDist (scaleSite s u) (scaleSite s v) = (s : ℝ) * graphDist u v := by
  exact_mod_cast torusDist1_scaleSite u v

private theorem graph_cast {N M : ℕ} (h : N = M) (x y : TorusSite N) :
    graphDist (siteCast h x) (siteCast h y) = graphDist x y := by
  subst M
  rfl

private theorem torus_row {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N] (x : TorusSite (s * N)),
      ∑ u, Real.exp (-a * graphDist x (scaleSite s u) / (s : ℝ)) ≤ B := by
  let B := Real.exp (4 * a) * (2 * (1 - Real.exp (-a))⁻¹) ^ 4
  have he := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro s N _ _ x
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  obtain ⟨v, _, _, _, hv⟩ := profileOffset_exists x
  calc
    _ ≤ ∑ u : TorusSite N, Real.exp (4 * a) * Real.exp (-a * graphDist v u) := by
      apply Finset.sum_le_sum
      intro u _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := graph_triangle (scaleSite s v) x (scaleSite s u)
      rw [graph_scale, graph_symm (scaleSite s v) x] at hh
      apply (div_le_iff₀ hs).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hh ha.le, mul_le_mul_of_nonneg_left hv ha.le]
    _ ≤ B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (levels_sum_exp_dist1 a ha v) (Real.exp_nonneg _)

private theorem torus_sandwich {ι κ : Type*} [Fintype κ] {J : Matrix ι κ ℝ} {M : Matrix κ κ ℝ}
    {x y : ι} {A B D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    {f g : κ → ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u)
    (hfB : ∑ u, f u ≤ B) (hgB : ∑ u, g u ≤ B)
    (hle : ∀ u v, |J x u * M u v * J y v| ≤ (A * f u) * (A * g v) * D) :
    |(J * M * Jᵀ) x y| ≤ (A * B) ^ 2 * D := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hB := (Finset.sum_nonneg fun u _ => hf u).trans hfB
  have hv := Finset.abs_sum_le_sum_abs (fun v => ∑ u, J x u * M u v * J y v) Finset.univ
  calc
    _ ≤ ∑ v, ∑ u, |J x u * M u v * J y v| :=
      hv.trans (Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ v, ∑ u, (A * f u) * (A * g v) * D :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hle u v
    _ = (A * ∑ u, f u) * (A * ∑ v, g v) * D := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hfB hA) (mul_le_mul_of_nonneg_left hgB hA)
          (mul_nonneg hA (Finset.sum_nonneg fun u _ => hg u)) (mul_nonneg hA hB)) hD

private theorem profile_entry {c A : ℝ} (hA : 0 < A)
    {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}
    (h : ∀ (x : TorusSite (b ^ (m - 0) * N)) (u : TorusSite N),
        |condMean b 0 m N ν t x u| + |deriv (fun ν' => condMean b 0 m N ν' t x u) ν| +
          (b : ℝ) ^ (m - 0) * ∑ k, |condMean b 0 m N ν t (x + unitSite k) u -
            condMean b 0 m N ν t x u| ≤
          A * ((b : ℝ) ^ (m - 0))⁻¹ *
            Real.exp (-(2 * c) * torusDist x (scaleSite (b ^ (m - 0)) u) / (b : ℝ) ^ (m - 0)))
    (hc : 0 < c) (x : TorusSite (b ^ (m - 0) * N)) (u : TorusSite N) :
    |condMean b 0 m N ν t x u| ≤ A * ((b : ℝ) ^ m)⁻¹ *
      Real.exp (-c * graphDist x (scaleSite (b ^ (m - 0)) u) / (b : ℝ) ^ m) := by
  have H := h x u
  simp only [Nat.sub_zero] at H ⊢
  refine (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (H.trans ?_))
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x (scaleSite (b ^ m) u)) hc.le
  exact div_le_div_of_nonneg_right (by nlinarith only [hh]) (by positivity)

private theorem torus_cov_le {a A B : ℝ} (ha : 0 < a) (hA : 0 < A)
    {b j N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}
    (hrow : ∀ x : TorusSite (b ^ (j - 0) * N),
      ∑ u, Real.exp (-(a / 2) * graphDist x (scaleSite (b ^ (j - 0)) u) / (b : ℝ) ^ j) ≤ B)
    (hp : ∀ (x : TorusSite (b ^ (j - 0) * N)) (u : TorusSite N),
      |condMean b 0 j N ν t x u| ≤ A * ((b : ℝ) ^ j)⁻¹ *
        Real.exp (-a * graphDist x (scaleSite (b ^ (j - 0)) u) / (b : ℝ) ^ j))
    (hcov : ∀ u v, |refCov b j N ν t u v| ≤ A)
    (x y : TorusSite (b ^ (j - 0) * N)) :
    |levelZeroCov b j N ν t x y| ≤ ((A * B) ^ 2 * A) * (((b : ℝ) ^ j) ^ 2)⁻¹ := by
  let s := (b : ℝ) ^ j
  let e (x : TorusSite (b ^ (j - 0) * N)) (u : TorusSite N) :=
    Real.exp (-(a / 2) * graphDist x (scaleSite (b ^ (j - 0)) u) / s)
  have he (x u) : |condMean b 0 j N ν t x u| ≤ (A * s⁻¹) * e x u := by
    refine (hp x u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite (b ^ (j - 0)) u)))]
  calc
    _ ≤ ((A * s⁻¹) * B) ^ 2 * A := by
      apply torus_sandwich (f := e x) (g := e y) (by positivity) hA.le
        (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) (hrow x) (hrow y)
      intro u v
      rw [abs_mul, abs_mul]
      calc
        _ ≤ ((A * s⁻¹) * e x u) * A * ((A * s⁻¹) * e y v) :=
          mul_le_mul (mul_le_mul (he x u) (hcov u v) (abs_nonneg _) (by positivity))
            (he y v) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by dsimp only [s]; field_simp

private theorem torus_short_le {a A B : ℝ} (ha : 0 < a) (hA : 0 < A)
    {b m N : ℕ} [NeZero b] [NeZero N] (hb : (1 : ℝ) ≤ b) {ν t : ℝ}
    (hrow : ∀ x : TorusSite (b ^ (m - 0) * (b * N)),
      ∑ u, Real.exp (-(a / 2) * graphDist x (scaleSite (b ^ (m - 0)) u) / (b : ℝ) ^ m) ≤ B)
    (hp : ∀ (x : TorusSite (b ^ (m - 0) * (b * N))) (u : TorusSite (b * N)),
      |condMean b 0 m (b * N) ν t x u| ≤ A * ((b : ℝ) ^ m)⁻¹ *
        Real.exp (-a * graphDist x (scaleSite (b ^ (m - 0)) u) / (b : ℝ) ^ m))
    (hγ : ∀ u v, |refGamma b m N ν t u v| ≤ A * Real.exp (-a * graphDist u v / b))
    (h2 : ReferenceChain.Stmt) (h3 : ReferenceChain.compose.Stmt)
    (ho : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (x y : TorusSite (b ^ (m + 1 - 0) * N)) :
    |stepDecrease b m N ν t 1 x y| ≤ ((A * B) ^ 2 * A) * (((b : ℝ) ^ m) ^ 2)⁻¹ *
      Real.exp (-(a / 2) * graphDist x y / (b : ℝ) ^ (m + 1)) := by
  let e := (siteCast (levelZero_side_eq b m N)).symm
  let J := (condMean b 0 m (b * N) ν t).submatrix e id
  let s := (b : ℝ) ^ m
  let f (z : TorusSite (b ^ (m + 1 - 0) * N)) (u : TorusSite (b * N)) :=
    Real.exp (-(a / 2) * graphDist (e z) (scaleSite (b ^ (m - 0)) u) / s)
  let E := Real.exp (-(a / 2) * graphDist x y / (b : ℝ) ^ (m + 1))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb
  have hrate (u v : TorusSite (b * N)) :
      Real.exp (-a * graphDist (e x) (scaleSite (b ^ (m - 0)) u) / s) *
        Real.exp (-a * graphDist u v / b) *
        Real.exp (-a * graphDist (e y) (scaleSite (b ^ (m - 0)) v) / s) ≤ f x u * f y v * E := by
    let z := scaleSite (b ^ (m - 0)) (N := b * N)
    have hh := graph_triangle (e x) (z u) (e y)
    have hh' := graph_triangle (z u) (z v) (e y)
    have hscale : graphDist (z u) (z v) = s * graphDist u v := by
      rw [graph_scale]
      congr 1
      exact (Nat.cast_pow b (m - 0)).trans (by rfl)
    rw [hscale, graph_symm (z v) (e y)] at hh'
    have hxy : graphDist (e x) (e y) = graphDist x y :=
      graph_cast (levelZero_side_eq b m N).symm x y
    have htri : graphDist x y / s ≤ graphDist (e x) (z u) / s +
        (b : ℝ) * (graphDist u v / b) + graphDist (e y) (z v) / s := by
      rw [mul_div_cancel₀ _ hb₀.ne']
      apply (div_le_iff₀ hs).mpr
      have hmul (d : ℝ) : d / s * s = d := div_mul_cancel₀ _ hs.ne'
      rw [add_mul, add_mul, hmul, hmul]
      dsimp only [s]
      linarith only [hh, hh', hxy]
    have H := kernels_split_exp ha.le hb (div_nonneg (Nat.cast_nonneg _) hs.le)
      (div_nonneg (Nat.cast_nonneg _) hs.le) (div_nonneg (Nat.cast_nonneg _) hb₀.le) htri
    simpa only [f, E, z, s, mul_div_assoc, div_div, pow_succ] using H
  rw [coef_stepDecrease_one h2 h3 b ho N m ν t hν ht]
  change |(J * refGamma b m N ν t * Jᵀ) x y| ≤ _
  calc
    _ ≤ ((A * s⁻¹) * B) ^ 2 * (A * E) := by
      apply torus_sandwich (f := f x) (g := f y) (by positivity)
        (by dsimp only [E]; positivity) (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
        (hrow (e x)) (hrow (e y))
      intro u v
      rw [abs_mul, abs_mul]
      calc
        _ ≤ _ := mul_le_mul (mul_le_mul (hp (e x) u) (hγ u v) (abs_nonneg _) (by positivity))
          (hp (e y) v) (abs_nonneg _) (by positivity)
        _ = ((A * s⁻¹) ^ 2 * A) * (_ * _ * _) := by dsimp only [s]; ring
        _ ≤ ((A * s⁻¹) ^ 2 * A) * (f x u * f y v * E) :=
          mul_le_mul_of_nonneg_left (hrate u v) (by positivity)
        _ = _ := by ring
    _ = _ := by dsimp only [s, E]; field_simp

private theorem graph_self {N : ℕ} [NeZero N] (x : TorusSite N) : graphDist x x = 0 := by
  simp [graphDist, torusDist1, cdist]

private theorem envelope_point {s N n : ℕ} [NeZero s] [NeZero N]
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrn : r * n ≤ a / 4) (hr' : r ≤ a)
    (x y : TorusSite (s * N)) (xs : Fin n → TorusSite N)
    (f : Fin n → TorusSite (s * N)) (hf : ∀ i, f i = x ∨ f i = y) :
    Real.exp (-(a / 2) * graphDist x y / (s : ℝ)) *
      (∏ i, Real.exp (-a * graphDist (f i) (scaleSite s (xs i)) / (s : ℝ))) ≤
      Real.exp (16 * a) * Real.exp (-(a / 4) * graphDist x y / (s : ℝ)) *
        ∑ w : TorusSite N, Real.exp (-r * ∑ i, torusDist w (xs i)) *
          Real.exp (-(a / 4) * graphDist (scaleSite s w) x / (s : ℝ)) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  obtain ⟨w, _, _, _, hw⟩ := profileOffset_exists x
  let X := graphDist x y / (s : ℝ)
  let Y := graphDist (scaleSite s w) x / (s : ℝ)
  let Z (i : Fin n) := graphDist (f i) (scaleSite s (xs i)) / (s : ℝ)
  have hY : Y ≤ 4 := (div_le_iff₀ hs).mpr (by rw [graph_symm]; exact hw)
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) hs.le
  have hZ (i : Fin n) : 0 ≤ Z i := div_nonneg (Nat.cast_nonneg _) hs.le
  have hD (i : Fin n) : torusDist w (xs i) ≤ 4 + X + Z i := by
    have hh := graph_triangle (scaleSite s w) x (scaleSite s (xs i))
    rw [graph_scale] at hh
    have hh' : graphDist x (scaleSite s (xs i)) ≤ graphDist x y +
        graphDist (f i) (scaleSite s (xs i)) := by
      rcases hf i with hi | hi
      · rw [hi]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      · rw [hi]
        exact graph_triangle _ _ _
    have hbound : graphDist w (xs i) ≤ 4 + X + Z i := by
      apply le_of_mul_le_mul_right _ hs
      dsimp only [X, Z]
      rw [add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
      linarith only [hh, hh', hw, graph_symm (scaleSite s w) x]
    exact (torusDist_le_dist1 ..).trans hbound
  have hsum : ∑ i, torusDist w (xs i) ≤ n * (4 + X) + ∑ i, Z i := by
    simpa only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hD i)
  have hZsum : 0 ≤ ∑ i, Z i := Finset.sum_nonneg fun i _ => hZ i
  have hterm : r * (∑ i, torusDist w (xs i)) ≤ a + (a / 4) * X + a * ∑ i, Z i := by
    nlinarith only [mul_le_mul_of_nonneg_left hsum hr,
      mul_le_mul_of_nonneg_right hrn hX, mul_le_mul_of_nonneg_right hr' hZsum, hrn]
  have hsingle : Real.exp (-(a / 2) * X) * Real.exp (-a * ∑ i, Z i) ≤
      Real.exp (16 * a) * Real.exp (-(a / 4) * X) *
        (Real.exp (-r * ∑ i, torusDist w (xs i)) * Real.exp (-(a / 4) * Y)) := by
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hterm, mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ a / 4), ha]
  rw [← Real.exp_sum]
  simp only [mul_div_assoc, ← Finset.mul_sum]
  exact hsingle.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun w' _ => mul_nonneg (Real.exp_nonneg (-r * ∑ i, torusDist w' (xs i)))
      (Real.exp_nonneg (-(a / 4) * (graphDist (scaleSite s w') x / (s : ℝ))))) (Finset.mem_univ w))
    (by positivity))

private theorem envelope_mesh {s N : ℕ} [NeZero s] [NeZero N] {a : ℝ} (ha : 0 < a)
    (x : TorusSite (s * N)) :
    ∑ y, Real.exp (-(a / 4) * graphDist x y / (s : ℝ)) ≤
      (2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4 :=
  levels_sum_exp_dist1_mesh _ _ (by positivity) (by exact_mod_cast NeZero.pos s) x

private theorem env_as_sum {N n : ℕ} [NeZero N] (r : ℝ) (xs : Fin n → TorusSite N) :
    env r 1 xs = ∑ w, Real.exp (-r * ∑ i, torusDist w (xs i)) := by
  simp [env]

private theorem envelope_double {s N n : ℕ} [NeZero s] [NeZero N]
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrn : r * n ≤ a / 4) (hr' : r ≤ a)
    (xs : Fin n → TorusSite N) (f : TorusSite (s * N) → TorusSite (s * N) → Fin n → TorusSite (s * N))
    (hf : ∀ x y i, f x y i = x ∨ f x y i = y) :
    ∑ x, ∑ y, Real.exp (-(a / 2) * graphDist x y / (s : ℝ)) *
      (∏ i, Real.exp (-a * graphDist (f x y i) (scaleSite s (xs i)) / (s : ℝ))) ≤
      Real.exp (16 * a) * ((2 * (1 + (a / 4)⁻¹)) ^ 4) ^ 2 * (s : ℝ) ^ 8 * env r 1 xs := by
  let B := (2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4
  let F (w : TorusSite N) := Real.exp (-r * ∑ i, torusDist w (xs i))
  let G (x y : TorusSite (s * N)) := Real.exp (-(a / 4) * graphDist x y / (s : ℝ))
  have hinner (x : TorusSite (s * N)) : ∑ y, G x y ≤ B := envelope_mesh ha x
  calc
    _ ≤ ∑ x, ∑ y, Real.exp (16 * a) * G x y * ∑ w, F w * G (scaleSite s w) x :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        envelope_point ha hr hrn hr' x y xs (f x y) (hf x y)
    _ = Real.exp (16 * a) * ∑ x, (∑ w, F w * G (scaleSite s w) x) * ∑ y, G x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ Real.exp (16 * a) * ∑ x, (∑ w, F w * G (scaleSite s w) x) * B := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left (hinner x) (Finset.sum_nonneg fun _ _ => by dsimp only [F,G]; positivity)
    _ = Real.exp (16 * a) * B * ∑ w, F w * ∑ x, G (scaleSite s w) x := by
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    _ ≤ Real.exp (16 * a) * B * ∑ w, F w * B :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hinner _) (Real.exp_nonneg _))
        (by dsimp only [B]; positivity)
    _ = _ := by
      rw [env_as_sum, ← Finset.sum_mul]
      change _ = _ * (∑ w, F w)
      dsimp only [B]
      ring

private theorem envelope_single {s N n : ℕ} [NeZero s] [NeZero N]
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrn : r * n ≤ a / 4) (hr' : r ≤ a)
    (xs : Fin n → TorusSite N) :
    ∑ x : TorusSite (s * N), ∏ i, Real.exp (-a * graphDist x (scaleSite s (xs i)) / (s : ℝ)) ≤
      Real.exp (16 * a) * (2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4 * env r 1 xs := by
  let F (w : TorusSite N) := Real.exp (-r * ∑ i, torusDist w (xs i))
  let G (w : TorusSite N) (x : TorusSite (s * N)) :=
    Real.exp (-(a / 4) * graphDist (scaleSite s w) x / (s : ℝ))
  let B := (2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4
  calc
    _ ≤ ∑ x, Real.exp (16 * a) * ∑ w, F w * G w x := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [F, G, graph_self, mul_zero, zero_div, Real.exp_zero, mul_one, one_mul] using
        envelope_point ha hr hrn hr' x x xs (fun _ => x) (fun _ => Or.inl rfl)
    _ = Real.exp (16 * a) * ∑ w, F w * ∑ x, G w x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ Real.exp (16 * a) * ∑ w, F w * B :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (envelope_mesh ha _) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = _ := by
      rw [env_as_sum, ← Finset.sum_mul]
      change _ = _ * (∑ w, F w)
      dsimp only [B]
      ring

private theorem env_perm {N n : ℕ} [NeZero N] (r : ℝ) (xs : Fin n → TorusSite N)
    (σ : Equiv.Perm (Fin n)) : env r 1 (xs ∘ σ) = env r 1 xs := by
  simp only [env_as_sum, Function.comp_apply]
  exact Finset.sum_congr rfl (fun w _ => by rw [Equiv.sum_comp σ (fun i => torusDist w (xs i))])

private theorem env_nonneg' {N n : ℕ} [NeZero N] (r : ℝ) (xs : Fin n → TorusSite N) :
    0 ≤ env r 1 xs := by rw [env_as_sum]; exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

private theorem profile_prod_le {s N n : ℕ} [NeZero s] [NeZero N] {a P : ℝ}
    {J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ}
    (hJ : ∀ x u, |J x u| ≤ P * Real.exp (-a * graphDist x (scaleSite s u) / (s : ℝ)))
    (f : Fin n → TorusSite (s * N)) (xs : Fin n → TorusSite N) :
    |∏ i, J (f i) (xs i)| ≤ P ^ n *
      ∏ i, Real.exp (-a * graphDist (f i) (scaleSite s (xs i)) / (s : ℝ)) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i, P * Real.exp (-a * graphDist (f i) (scaleSite s (xs i)) / (s : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hJ _ _)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem paired_profile_le {s N n : ℕ} [NeZero s] [NeZero N]
    {a r P Q : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrn : r * n ≤ a / 4) (hr' : r ≤ a)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ}
    {D : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ}
    (hJ : ∀ x u, |J x u| ≤ P * Real.exp (-a * graphDist x (scaleSite s u) / (s : ℝ)))
    (hD : ∀ x y, |D x y| ≤ Q * Real.exp (-(a / 2) * graphDist x y / (s : ℝ)))
    (xs : Fin n → TorusSite N) (f : TorusSite (s * N) → TorusSite (s * N) → Fin n → TorusSite (s * N))
    (hf : ∀ x y i, f x y i = x ∨ f x y i = y) :
    ∑ x, ∑ y, |D x y * ∏ i, J (f x y i) (xs i)| ≤
      Q * P ^ n * (Real.exp (16 * a) * ((2 * (1 + (a / 4)⁻¹)) ^ 4) ^ 2 * (s : ℝ) ^ 8) * env r 1 xs := by
  calc
    _ ≤ ∑ x, ∑ y, (Q * P ^ n) * (Real.exp (-(a / 2) * graphDist x y / (s : ℝ)) *
        ∏ i, Real.exp (-a * graphDist (f x y i) (scaleSite s (xs i)) / (s : ℝ))) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      exact (mul_le_mul (hD x y) (profile_prod_le hJ (f x y) xs) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (envelope_double ha hr hrn hr' xs f hf)
        (show 0 ≤ Q * P ^ n by positivity)).trans_eq (by ring)

private theorem quartic_pairing_le {s N : ℕ} [NeZero s] [NeZero N]
    {a r P Q : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr₄ : r * 4 ≤ a / 4)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ}
    {D : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ}
    (hJ : ∀ x u, |J x u| ≤ P * Real.exp (-a * graphDist x (scaleSite s u) / (s : ℝ)))
    (hD : ∀ x y, |D x y| ≤ Q * Real.exp (-(a / 2) * graphDist x y / (s : ℝ)))
    (xs : Fin 4 → TorusSite N) :
    |∑ x, ∑ y, D x y * ∑ σ : Equiv.Perm (Fin 4),
        J x (xs (σ 0)) * J x (xs (σ 1)) * J y (xs (σ 2)) * J y (xs (σ 3))| ≤
      24 * (Q * P ^ 4 * (Real.exp (16 * a) * ((2 * (1 + (a / 4)⁻¹)) ^ 4) ^ 2 * (s : ℝ) ^ 8) * env r 1 xs) := by
  let f (x y : TorusSite (s * N)) : Fin 4 → TorusSite (s * N) := ![x, x, y, y]
  have hf (x y : TorusSite (s * N)) (i : Fin 4) : f x y i = x ∨ f x y i = y := by
    fin_cases i <;> simp [f]
  have ht (x y : TorusSite (s * N)) (σ : Equiv.Perm (Fin 4)) :
      J x (xs (σ 0)) * J x (xs (σ 1)) * J y (xs (σ 2)) * J y (xs (σ 3)) =
        ∏ i, J (f x y i) ((xs ∘ σ) i) := by simp [f, Fin.prod_univ_four]
  simp_rw [ht, Finset.mul_sum]
  have hab (x y : TorusSite (s * N)) :
      |∑ σ : Equiv.Perm (Fin 4), D x y * ∏ i, J (f x y i) ((xs ∘ σ) i)| ≤
        ∑ σ : Equiv.Perm (Fin 4), |D x y * ∏ i, J (f x y i) ((xs ∘ σ) i)| :=
    Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ x, ∑ y, ∑ σ : Equiv.Perm (Fin 4), |D x y * ∏ i, J (f x y i) ((xs ∘ σ) i)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hab x y))
    _ = ∑ σ : Equiv.Perm (Fin 4), ∑ x, ∑ y, |D x y * ∏ i, J (f x y i) ((xs ∘ σ) i)| := by
      let g (x y : TorusSite (s * N)) (σ : Equiv.Perm (Fin 4)) :=
        |D x y * ∏ i, J (f x y i) ((xs ∘ σ) i)|
      change (∑ x, ∑ y, ∑ σ, g x y σ) = ∑ σ, ∑ x, ∑ y, g x y σ
      calc
        _ = ∑ x, ∑ σ, ∑ y, g x y σ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      have h (σ : Equiv.Perm (Fin 4)) := paired_profile_le ha hr
        (by simpa using hr₄) (by linarith) hP hQ hJ hD (xs ∘ σ) f hf
      simp only [env_perm] at h
      have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
        rw [Fintype.card_perm, Fintype.card_fin]
        rfl
      simpa only [Finset.sum_const, Finset.card_univ, hcard, Nat.cast_ofNat, nsmul_eq_mul] using
        Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => h σ)

private theorem torus_fourth {b m N : ℕ} [NeZero b] [NeZero N] {ν t a r A L : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hr₄ : r * 4 ≤ a / 4) (hA : 0 < A) (hL : 0 < L)
    (hp : ∀ (x : TorusSite (b ^ (m + 1 - 0) * N)) (u : TorusSite N),
      |condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t) x u| ≤ A * ((b : ℝ) ^ (m + 1))⁻¹ *
        Real.exp (-a * graphDist x (scaleSite (b ^ (m + 1 - 0)) u) / (b : ℝ) ^ (m + 1)))
    (hdrop : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x y, |stepDecrease b m N ν t k x y| ≤
      L * (((b : ℝ) ^ m) ^ (2 * k))⁻¹ *
        Real.exp (-(a / 2) * graphDist x y / (b : ℝ) ^ (m + 1))) :
    let U := (2 * (1 + (a / 4)⁻¹)) ^ 4
    let W := Real.exp (16 * a)
    (∀ xs, |stepN b m N ν t xs| + |quarticProfile b (m + 1) N ν ((b : ℝ) ^ 2 * t) xs| ≤
      (54 * L * A ^ 4 * W * U ^ 2 * (b : ℝ) ^ 4 + A ^ 4 * W * U) * env r 1 xs) ∧
    ∀ x y, |stepS b m N ν t x y| ≤ (L * A ^ 2 * W * U ^ 2 * (b : ℝ) ^ 6) * env r 1 ![x, y] := by
  intro U W
  let s := b ^ (m + 1 - 0)
  let J := condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)
  let P := A * ((b : ℝ) ^ (m + 1))⁻¹
  have hs : (s : ℝ) = (b : ℝ) ^ (m + 1) := by simp [s]
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hJ (x u) : |J x u| ≤ P * Real.exp (-a * graphDist x (scaleSite s u) / (s : ℝ)) := by
    rw [hs]
    exact hp x u
  have hD (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (x y) :
      |stepDecrease b m N ν t k x y| ≤ L * (((b : ℝ) ^ m) ^ (2 * k))⁻¹ *
        Real.exp (-(a / 2) * graphDist x y / (s : ℝ)) := by
    rw [hs]
    exact hdrop k hk x y
  constructor
  · intro xs
    have hN : |stepN b m N ν t xs| ≤ (54 * L * A ^ 4 * W * U ^ 2 * (b : ℝ) ^ 4) * env r 1 xs := by
      rw [coef_stepN_entry, abs_mul, show |(-(9 / 4) : ℝ)| = 9 / 4 by norm_num]
      refine (mul_le_mul_of_nonneg_left (quartic_pairing_le ha hr hr₄ hP
        (show 0 ≤ L * (((b : ℝ) ^ m) ^ (2 * 2))⁻¹ by positivity)
        hJ (hD 2 (by simp)) xs) (by norm_num)).trans_eq ?_
      dsimp only [P, U, W]
      rw [hs, pow_succ]
      field_simp
      ring
    have hquart : |quarticProfile b (m + 1) N ν ((b : ℝ) ^ 2 * t) xs| ≤
        (A ^ 4 * W * U) * env r 1 xs := by
      calc
        _ ≤ ∑ x, |∏ i, J x (xs i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, P ^ 4 * ∏ i, Real.exp (-a * graphDist x (scaleSite s (xs i)) / (s : ℝ)) :=
          Finset.sum_le_sum fun x _ => profile_prod_le hJ (fun _ => x) xs
        _ ≤ P ^ 4 * (W * U * (s : ℝ) ^ 4 * env r 1 xs) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left (envelope_single ha hr (by simpa using hr₄) (by linarith) xs)
          positivity
        _ = _ := by dsimp only [P]; rw [hs]; field_simp
    rw [add_mul]
    exact add_le_add hN hquart
  · intro u v
    have h := paired_profile_le (n := 2) ha hr (by push_cast; linarith) (by linarith) hP
      (show 0 ≤ L * (((b : ℝ) ^ m) ^ (2 * 3))⁻¹ by positivity) hJ (hD 3 (by simp))
      ![u, v] (fun x y => ![x, y]) (fun x y i => by fin_cases i <;> simp)
    change |(Jᵀ * stepDecrease b m N ν t 3 * J) u v| ≤ _
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    calc
      _ ≤ ∑ x, ∑ y, |stepDecrease b m N ν t 3 x y * ∏ i : Fin 2, J (![x, y] i) (![u, v] i)| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro x _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro y _
        rw [Fin.prod_univ_two]
        change |J x u * (stepDecrease b m N ν t 3 x y * J y v)| ≤
          |stepDecrease b m N ν t 3 x y * (J x u * J y v)|
        rw [mul_left_comm]
      _ ≤ _ := h.trans_eq (by dsimp only [P, U, W]; rw [hs, pow_succ]; field_simp; ring)

/-- Uniform decrease and envelope bounds for the torus step. -/
public theorem stepKernels_of (h1 : GaussianReference.Stmt) (h2 : ReferenceChain.Stmt)
    (h3 : ReferenceChain.compose.Stmt) : StepKernels.Stmt := by
  obtain ⟨c, hc, A, hA, H⟩ := h1
  let a := c / 2
  have ha : 0 < a := half_pos hc
  have hc' : 2 * a = c := by dsimp only [a]; ring
  obtain ⟨B, hB, hrow⟩ := torus_row (half_pos ha)
  let K := (A * B) ^ 2 * A
  have hK : 0 < K := by dsimp only [K]; positivity
  let L := K * (1 + 2 * K + 3 * K ^ 2)
  have hKL : K ≤ L := by dsimp only [L]; nlinarith
  have hL := hK.trans_le hKL
  let U := (2 * (1 + (a / 4)⁻¹)) ^ 4
  let W := Real.exp (16 * a)
  have hU : 0 < U := by dsimp only [U]; positivity
  have hW : 0 < W := Real.exp_pos _
  filter_upwards [Ioc_mem_nhdsGT (show 0 < a / 32 by positivity)] with ρ hρ
  have hr : 0 ≤ 2 * ρ := by linarith only [hρ.1]
  have hr₄ : (2 * ρ) * 4 ≤ a / 4 := by linarith only [hρ.2]
  intro b _ hb ho
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  let C₄ := 54 * L * A ^ 4 * W * U ^ 2 * (b : ℝ) ^ 4 + A ^ 4 * W * U
  let C₂ := L * A ^ 2 * W * U ^ 2 * (b : ℝ) ^ 6
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  let C := L + C₄ + C₂
  have hLC : L ≤ C := by dsimp only [C]; linarith
  refine ⟨a / 2, half_pos ha, C, hL.trans_le hLC, ?_⟩
  intro N _ hN m ν hν t ht hir
  let t' := (b : ℝ) ^ 2 * t
  have ht₀ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have ht' : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos (sq_pos_of_pos hb₀) ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq (mul_inv_cancel₀ (pow_ne_zero _ hb₀.ne'))⟩
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hir' : 1 ≤ t' * (N : ℝ) ^ 2 := by
    calc
      _ ≤ t * ((b * N : ℕ) : ℝ) ^ 2 := hir
      _ = _ := by dsimp only [t']; push_cast; ring
  obtain ⟨H, Hγ⟩ := H b hb ho
  have hp (j M : ℕ) [NeZero M] (hM : Even M) {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
      (x : TorusSite (b ^ (j - 0) * M)) (u : TorusSite M) :
      |condMean b 0 j M ν τ x u| ≤ A * ((b : ℝ) ^ j)⁻¹ *
        Real.exp (-a * graphDist x (scaleSite (b ^ (j - 0)) u) / (b : ℝ) ^ j) :=
    profile_entry hA (by rw [hc']; exact (H M hM j ν hν τ hτ).2.2.2.2.2.2.1 0 (Nat.zero_le j)) ha x u
  have hrow' (j M : ℕ) [NeZero M] (x : TorusSite (b ^ (j - 0) * M)) :
      ∑ u, Real.exp (-(a / 2) * graphDist x (scaleSite (b ^ (j - 0)) u) / (b : ℝ) ^ j) ≤ B := by
    simpa only [Nat.cast_pow, Nat.sub_zero] using hrow (b ^ (j - 0)) M x
  have hcov (j M : ℕ) [NeZero M] (hM : Even M) {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
      (hIR : 1 ≤ τ * (M : ℝ) ^ 2) (x y : TorusSite (b ^ (j - 0) * M)) :
      |levelZeroCov b j M ν τ x y| ≤ K * (((b : ℝ) ^ j) ^ 2)⁻¹ :=
    torus_cov_le ha hA (hrow' j M) (hp j M hM hτ) (fun u v =>
      ((H M hM j ν hν τ hτ).2.2.2.2.2.2.2.1 hIR u v).trans
        (div_le_self hA.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))) x y
  have hNb : Even (b * N) := hN.mul_left b
  have hprev := hcov m (b * N) hNb ht₀ hir
  have hnext := hcov (m + 1) N hN ht' hir'
  have hγ (u v : TorusSite (b * N)) :
      |refGamma b m N ν t u v| ≤ A * Real.exp (-a * graphDist u v / b) := by
    refine (Hγ N hN m ν hν t ht₀ u v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
    rw [← hc']
    have hh := mul_le_mul_of_nonneg_left (torusDist1_le_two_dist u v) ha.le
    exact div_le_div_of_nonneg_right (by nlinarith only [hh]) hb₀.le
  have hshort := torus_short_le ha hA hb₁ (hrow' m (b * N)) (hp m (b * N) hNb ht₀)
    hγ h2 h3 ho hν₀ ht.1
  have hdrop (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (x y) :
      |stepDecrease b m N ν t k x y| ≤ L * (((b : ℝ) ^ m) ^ (2 * k))⁻¹ *
        Real.exp (-(a / 2) * graphDist x y / (b : ℝ) ^ (m + 1)) := by
    let e := (siteCast (levelZero_side_eq b m N)).symm
    have hh := hshort x y
    simp only [stepDecrease, Matrix.of_apply, pow_one] at hh
    have hnext' : |levelZeroCov b (m + 1) N ν t' x y| ≤ K * (((b : ℝ) ^ m) ^ 2)⁻¹ := by
      apply (hnext x y).trans
      gcongr
      exact Nat.le_succ m
    exact kernels_power_le (by positivity) hK hK (Real.exp_nonneg _) (hprev (e x) (e y)) hnext' hh hk
  obtain ⟨hNP, hS⟩ := torus_fourth ha hr hr₄ hA hL (hp (m + 1) N hN ht') hdrop
  have hKC := hKL.trans hLC
  refine ⟨(H (b * N) hNb m ν hν t ht₀).1, (H N hN (m + 1) ν hν t' ht').1,
    fun x y => (hprev x y).trans (by gcongr), fun x y => (hnext x y).trans (by gcongr),
    ?_, fun xs => (hNP xs).trans ?_, fun x y => (hS x y).trans ?_⟩
  · intro k hk x y
    apply (hdrop k hk x y).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right hLC (by positivity))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left (torusDist_le_dist1 x y) ha.le
    linarith only [hh]
  · exact mul_le_mul_of_nonneg_right (show C₄ ≤ C by dsimp only [C]; linarith) (env_nonneg' _ _)
  · exact mul_le_mul_of_nonneg_right (show C₂ ≤ C by dsimp only [C]; linarith) (env_nonneg' _ _)

end Phi44.Proofs
