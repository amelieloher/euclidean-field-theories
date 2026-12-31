module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `GluedIncrement`, the sums over the graph (P2:L2858–2870)

Exponential sums in a connected graph whose balls grow quadratically, the distance to a finite
set, and the closing double sum: near the set `B` the second derivative is small, elsewhere half
of the decay of the covariance is reserved.
-/

public section

namespace SigmaModel.GluedIncrement

/-- The sum of `exp (-a l)` against quadratic volume growth. -/
noncomputable def growthSum (a : ℝ) : ℝ := ∑' l : ℕ, (1 + (l : ℝ)) ^ 2 * Real.exp (-a * l)

theorem summable_growthSum {a : ℝ} (ha : 0 < a) :
    Summable fun l : ℕ => (1 + (l : ℝ)) ^ 2 * Real.exp (-a * l) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 ha)
  refine (h.mul_left (Real.exp a)).congr fun l => ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add, add_comm (l : ℝ) 1]
  congr 2
  ring

theorem growthSum_nonneg (a : ℝ) : 0 ≤ growthSum a :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C : ℕ} {a : ℝ}

/-- An exponential sum in the graph distance is bounded by the quadratic growth of balls. -/
theorem sum_exp_dist_le (hconn : G.Connected)
    (hgrowth : ∀ (l : ℕ) (z : V), Nat.card {y : V // G.edist z y ≤ l} ≤ C * (1 + l) ^ 2)
    (ha : 0 < a) (x : V) :
    ∑ y, Real.exp (-a * G.dist x y) ≤ C * growthSum a := by
  classical
  have hfib : ∀ l : ℕ, (Finset.univ.filter fun y => G.dist x y = l).card ≤ C * (1 + l) ^ 2 := by
    intro l
    refine le_trans ?_ (hgrowth l x)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← (hconn.preconnected x y).coe_dist_eq_edist, hy]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => G.dist x y)
    (t := Finset.univ.image fun y => G.dist x y)
    (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  calc ∑ l ∈ Finset.univ.image (fun y => G.dist x y),
        ∑ y ∈ Finset.univ.filter (fun y => G.dist x y = l), Real.exp (-a * G.dist x y)
      ≤ ∑ l ∈ Finset.univ.image (fun y => G.dist x y),
          (C : ℝ) * ((1 + (l : ℝ)) ^ 2 * Real.exp (-a * l)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-a * l))
          (fun y hy => by rw [(Finset.mem_filter.1 hy).2]), Finset.sum_const, nsmul_eq_mul,
          ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast hfib l
    _ ≤ C * growthSum a := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (summable_growthSum ha).sum_le_tsum _
          fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- The distance of a vertex to a nonempty finite set. -/
noncomputable def setDist (G : SimpleGraph V) (X : Finset V) (hX : X.Nonempty) (x : V) : ℕ :=
  X.inf' hX (G.dist x)

omit [Fintype V] in
theorem setDist_le {X : Finset V} (hX : X.Nonempty) (x : V) {y : V} (hy : y ∈ X) :
    setDist G X hX x ≤ G.dist x y :=
  Finset.inf'_le _ hy

omit [Fintype V] in
theorem exists_setDist {X : Finset V} (hX : X.Nonempty) (x : V) :
    ∃ y ∈ X, setDist G X hX x = G.dist x y :=
  Finset.exists_mem_eq_inf' hX (G.dist x)

theorem sum_exp_setDist_le (hconn : G.Connected)
    (hgrowth : ∀ (l : ℕ) (z : V), Nat.card {y : V // G.edist z y ≤ l} ≤ C * (1 + l) ^ 2)
    (ha : 0 < a) {X : Finset V} (hX : X.Nonempty) :
    ∑ x, Real.exp (-a * setDist G X hX x) ≤ X.card * (C * growthSum a) := by
  have h1 : ∀ x, Real.exp (-a * setDist G X hX x) ≤ ∑ w ∈ X, Real.exp (-a * G.dist w x) := by
    intro x
    obtain ⟨w, hw, h⟩ := exists_setDist (G := G) hX x
    rw [h, G.dist_comm]
    exact Finset.single_le_sum (f := fun w => Real.exp (-a * G.dist w x))
      (fun _ _ => (Real.exp_pos _).le) hw
  calc ∑ x, Real.exp (-a * setDist G X hX x)
      ≤ ∑ x, ∑ w ∈ X, Real.exp (-a * G.dist w x) := Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ w ∈ X, ∑ x, Real.exp (-a * G.dist w x) := Finset.sum_comm
    _ ≤ ∑ _w ∈ X, (C : ℝ) * growthSum a :=
        Finset.sum_le_sum fun w _ => sum_exp_dist_le hconn hgrowth ha w
    _ = X.card * (C * growthSum a) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- P2:L2864–2870. The covariance double sum. The first derivative `f` decays away from `X`, the
second one `h` is bounded, and small within `L s / 20` of `X`; the kernel has rate `κ ≥ 4 g`. -/
theorem sum_kernel_le (hconn : G.Connected)
    (hgrowth : ∀ (l : ℕ) (z : V), Nat.card {y : V // G.edist z y ≤ l} ≤ C * (1 + l) ^ 2)
    {X : Finset V} (hX : X.Nonempty) {L s : ℕ} (hL : 0 < L) {g κ P Q R : ℝ} (hg : 0 < g)
    (hκ : 4 * g ≤ κ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 1 ≤ R) (f h : V → ℝ)
    (hh0 : ∀ y, 0 ≤ h y)
    (hf : ∀ x (l : ℕ), (∀ y ∈ X, l ≤ G.dist x y) → f x ≤ P * Real.exp (-4 * g * l / L))
    (hh : ∀ y, h y ≤ Q * R)
    (hnear : ∀ y, (∃ w ∈ X, 20 * G.dist y w ≤ L * s) → h y ≤ Q * R * Real.exp (-2 * g * s)) :
    ∑ x, ∑ y, Real.exp (-κ * G.dist x y / L) * f x * h y ≤
      P * Q * R * Real.exp (-(g * s) / 10) * (X.card * (C * growthSum (2 * g / L)) ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 < 2 * g / L := by positivity
  set S : ℝ := C * growthSum (2 * g / L) with hS
  set M : ℝ := P * Q * R * Real.exp (-(g * s) / 10) with hM
  have hS0 : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (growthSum_nonneg _)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  have hterm : ∀ x y, Real.exp (-κ * G.dist x y / L) * f x * h y ≤
      M * Real.exp (-(2 * g / L) * setDist G X hX x) *
        Real.exp (-(2 * g / L) * G.dist x y) := by
    intro x y
    set δ := setDist G X hX x with hδ
    set D := G.dist x y with hD
    have hfx : f x ≤ P * Real.exp (-4 * g * δ / L) := hf x δ fun w hw => setDist_le hX x hw
    have hκD : 4 * g * (D : ℝ) ≤ κ * D := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)
    have hgD : 0 ≤ g * (D : ℝ) := by positivity
    have hgδ : 0 ≤ g * (δ : ℝ) := by positivity
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have key : ∀ σ : ℝ, h y ≤ Q * R * Real.exp σ →
        -κ * D / L + -4 * g * δ / L + σ ≤
          -(g * s) / 10 + -(2 * g / L) * δ + -(2 * g / L) * D →
        Real.exp (-κ * D / L) * f x * h y ≤
          M * Real.exp (-(2 * g / L) * δ) * Real.exp (-(2 * g / L) * D) := by
      intro σ hσ hexp
      calc Real.exp (-κ * D / L) * f x * h y
          ≤ Real.exp (-κ * D / L) * (P * Real.exp (-4 * g * δ / L)) * (Q * R * Real.exp σ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le) hσ (hh0 y)
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg hP (Real.exp_pos _).le))
        _ = P * Q * R * Real.exp (-κ * D / L + -4 * g * δ / L + σ) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ P * Q * R * Real.exp
              (-(g * s) / 10 + -(2 * g / L) * δ + -(2 * g / L) * D) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
        _ = M * Real.exp (-(2 * g / L) * δ) * Real.exp (-(2 * g / L) * D) := by
            rw [hM, Real.exp_add, Real.exp_add]; ring
    by_cases hn : ∃ w ∈ X, 20 * G.dist y w ≤ L * s
    · refine key (-2 * g * s) (hnear y hn) ?_
      have h1 : 0 ≤ (κ * D - 2 * g * D + 2 * g * δ) / L :=
        div_nonneg (by linarith) hL'.le
      have h2 : 0 ≤ g * (s : ℝ) := by positivity
      have e : -(g * s) / 10 + -(2 * g / L) * δ + -(2 * g / L) * D -
          (-κ * D / L + -4 * g * δ / L + -2 * g * s) =
          (κ * D - 2 * g * D + 2 * g * δ) / L + 19 * (g * s) / 10 := by ring
      linarith
    · refine key 0 (by rw [Real.exp_zero, mul_one]; exact hh y) ?_
      obtain ⟨w, hw, hwδ⟩ := exists_setDist (G := G) hX x
      have hfar : L * s < 20 * G.dist y w := not_le.1 fun hle => hn ⟨w, hw, hle⟩
      have htri : G.dist y w ≤ D + δ := by
        rw [hD, hδ, hwδ, G.dist_comm (u := x) (v := y)]
        exact hconn.dist_triangle
      have hfarR : (L : ℝ) * s ≤ 20 * ((D : ℝ) + δ) := by
        exact_mod_cast (hfar.trans_le (Nat.mul_le_mul_left 20 htri)).le
      have h1 : g * s / 10 ≤ (κ * D - 2 * g * D + 2 * g * δ) / L := by
        rw [le_div_iff₀ hL']
        have := mul_le_mul_of_nonneg_left hfarR hg.le
        linarith
      have e : -(g * s) / 10 + -(2 * g / L) * δ + -(2 * g / L) * D -
          (-κ * D / L + -4 * g * δ / L + 0) =
          (κ * D - 2 * g * D + 2 * g * δ) / L - g * s / 10 := by ring
      linarith
  calc ∑ x, ∑ y, Real.exp (-κ * G.dist x y / L) * f x * h y
      ≤ ∑ x, ∑ y, M * Real.exp (-(2 * g / L) * setDist G X hX x) *
          Real.exp (-(2 * g / L) * G.dist x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ ≤ ∑ x, M * Real.exp (-(2 * g / L) * setDist G X hX x) * S := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_dist_le hconn hgrowth ha x)
          (mul_nonneg hM0 (Real.exp_pos _).le)
    _ = M * S * ∑ x, Real.exp (-(2 * g / L) * setDist G X hX x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ M * S * (X.card * S) :=
        mul_le_mul_of_nonneg_left (sum_exp_setDist_le hconn hgrowth ha hX) (mul_nonneg hM0 hS0)
    _ = M * (X.card * S ^ 2) := by ring

end SigmaModel.GluedIncrement
