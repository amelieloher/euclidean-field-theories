module

public import Phi44.Defs.S7.Admissible
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Levels.Mesh
import Phi44.Proofs.S7.Ref.ProfileDistance
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lattice sums in the leading derivative term

The four fine-to-coarse edges in paper lines 3955–3962 consist of three
Gaussian links and the edge from the growth site. Summing the fine sites
at the ends of the envelope uses summable short kernels. The remaining
fine site at the center of the envelope contributes exactly the factor
b⁴ from reindexing into coarse cells.
-/

open Finset Real

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def decay (r : ℝ) {P : ℕ} [NeZero P] (x y : TorusSite P) :=
  exp (-r * torusDist x y)

private theorem decay_pos {r : ℝ} {P : ℕ} [NeZero P] (x y : TorusSite P) :
    0 < decay r x y := exp_pos _

private theorem metric_mesh_dist (p : TorusSite N) (v : Fin 4 → Fin b) :
    (torusDist1 (levelsMeshIndex (N := N) rfl (p, v)) (scaleSite b p) : ℝ) ≤ 4 * (b : ℝ) := by
  let x := levelsMeshIndex (N := N) rfl (p, v)
  have he (k : Fin 4) : x k - scaleSite b p k = ((v k).val : ZMod (b * N)) := by
    nth_rw 1 [← ZMod.natCast_zmod_val (x k)]
    rw [show (x k).val = (p k).val * b + (v k).val from levelsMeshIndex_val rfl p v k,
      Nat.cast_add]
    change _ + _ - (((p k).val * b : ℕ) : ZMod (b * N)) = _
    ring
  rw [torusDist1, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 4, (b : ℝ) := by
      refine sum_le_sum fun k _ => Nat.cast_le.mpr ?_
      unfold cdist
      rw [he k, ZMod.val_natCast_of_lt ((v k).isLt.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos N)))]
      exact (min_le_left _ _).trans (v k).isLt.le
    _ = _ := by simp

/-- Summing a fine exponential kernel against one coarse exponential kernel,
with a uniform loss at the rate of the fine kernel only. -/
private theorem metric_decay_convolve {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hb : s / (b : ℝ) ≤ r / 2) {k : ℝ} (hk : s ≤ k)
    (x : TorusSite (b * N)) (y : TorusSite N) :
    ∑ u, decay r x u * decay (k / b) u (scaleSite b y) ≤
      coerciveExpMass (r / 2) * decay (s / b) x (scaleSite b y) := by
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  calc
    _ ≤ ∑ u, decay (r / 2) x u * decay (s / b) x (scaleSite b y) := by
      refine sum_le_sum fun u _ => ?_
      unfold decay
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (coercive_dist_triangle x u (scaleSite b y))
        (div_nonneg hs hb₀.le)
      have h₁ := mul_le_mul_of_nonneg_right hb (coercive_dist_nonneg x u)
      have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hb₀.le)
        (coercive_dist_nonneg u (scaleSite b y))
      rw [mul_add] at h
      linarith only [h, h₁, h₂]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp _ (half_pos hr) x) (decay_pos ..).le

/-- The fine center and four coarse leaves in the Gaussian term of Step 3.
Here the fourth leaf is the coarse site carrying the field weight. -/
private theorem metric_coarse_stars {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (ys : Fin k → TorusSite N) (q : TorusSite N) :
    (∑ x : TorusSite (b * N), (∏ i, decay (2 * r / b) x (scaleSite b (ys i))) *
      decay (2 * r / b) x (scaleSite b q)) ≤
      (b : ℝ) ^ 4 * exp (4 * r * (k + 1)) *
        ∑ p : TorusSite N, (∏ i, decay r p (ys i)) * decay r p q := by
  let e := levelsMeshIndex (N := N) (b := b) rfl
  have hcell (p : TorusSite N) (v : Fin 4 → Fin b) (y : TorusSite N) :
      decay (2 * r / b) (e (p, v)) (scaleSite b y) ≤ exp (4 * r) * decay r p y := by
    unfold decay
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := profileDistance_ge (e (p, v)) p y (metric_mesh_dist p v)
    have h' := (torusDist_le_dist1 p y).trans h
    have hh := mul_le_mul_of_nonneg_left h' hr
    simp only [mul_add] at hh
    linarith only [hh, show r * (2 * (torusDist (e (p, v)) (scaleSite b y) / (b : ℝ))) =
      (2 * r / b) * torusDist (e (p, v)) (scaleSite b y) by ring]
  have hpt (p : TorusSite N) (v : Fin 4 → Fin b) :
      (∏ i, decay (2 * r / b) (e (p, v)) (scaleSite b (ys i))) *
        decay (2 * r / b) (e (p, v)) (scaleSite b q) ≤
      exp (4 * r * (k + 1)) * ((∏ i, decay r p (ys i)) * decay r p q) := by
    calc
      _ ≤ (∏ i, exp (4 * r) * decay r p (ys i)) * (exp (4 * r) * decay r p q) :=
        mul_le_mul (prod_le_prod₀ (fun i _ => (decay_pos (e (p, v)) (scaleSite b (ys i))).le)
          (fun i _ => hcell p v (ys i))) (hcell p v q)
          (decay_pos (e (p, v)) (scaleSite b q)).le
          (prod_nonneg fun i _ => mul_nonneg (exp_pos _).le (decay_pos p (ys i)).le)
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul,
          show 4 * r * (↑k + 1) = (k : ℝ) * (4 * r) + 4 * r by ring, exp_add]
        ring
  calc
    _ = ∑ p : TorusSite N, ∑ v : Fin 4 → Fin b,
        (∏ i, decay (2 * r / b) (e (p, v)) (scaleSite b (ys i))) *
          decay (2 * r / b) (e (p, v)) (scaleSite b q) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    _ ≤ ∑ p : TorusSite N, ∑ _ : Fin 4 → Fin b,
        exp (4 * r * (k + 1)) * ((∏ i, decay r p (ys i)) * decay r p q) :=
      sum_le_sum fun p _ => sum_le_sum fun v _ => hpt p v
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, nsmul_eq_mul, Nat.cast_pow]
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring

/-- The deterministic sum behind paper lines 3957–3962. A coarse-site spectral
profile of strength C/b on each of the three legs leaves C³/b after
multiplication by the normalisation b⁻². -/
public theorem metric_gaussian_derivative_sum {r c : ℝ} (hr : 0 < r) (hc : 2 * r ≤ c)
    (hb : 4 ≤ (b : ℝ)) (ys : Fin 3 → TorusSite N) (w : TorusField N) (hw : ∀ y, 0 ≤ w y) :
    (∑ xs : Fin 3 → TorusSite (b * N),
      (∏ i, exp (-c * torusDist (xs i) (scaleSite b (ys i)) / b)) *
        ∑ x : TorusSite (b * N), exp (-r * ∑ i, torusDist x (xs i)) *
          ∑ u : TorusSite (b * N), exp (-r * torusDist x u) *
            ∑ q : TorusSite N, exp (-c * torusDist u (scaleSite b q) / b) * w q) ≤
      (b : ℝ) ^ 4 * (coerciveExpMass (r / 2) ^ 4 * exp (16 * r)) *
        ∑ p : TorusSite N, exp (-r * ∑ i, torusDist p (ys i)) *
          ∑ q : TorusSite N, exp (-r * torusDist p q) * w q := by
  let M := coerciveExpMass (r / 2)
  have hM : 0 ≤ M := (coerciveExpMass_pos (half_pos hr)).le
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hbr : 2 * r / (b : ℝ) ≤ r / 2 := (div_le_iff₀ hb₀).mpr (by nlinarith only [hb, hr])
  let D := fun (x : TorusSite (b * N)) (y : TorusSite N) =>
    ∑ u : TorusSite (b * N), decay r x u * decay (c / b) u (scaleSite b y)
  let d := fun (x : TorusSite (b * N)) (y : TorusSite N) => decay (2 * r / b) x (scaleSite b y)
  have hD (x y) : D x y ≤ M * d x y := metric_decay_convolve hr (by positivity) hbr hc x y
  have hD₀ (x y) : 0 ≤ D x y := sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (decay_pos ..).le
  have he₁ (x : TorusSite (b * N)) (xs : Fin 3 → TorusSite (b * N)) :
      exp (-r * ∑ i, torusDist x (xs i)) = ∏ i, decay r x (xs i) := by
    simp only [decay, ← exp_sum, mul_sum]
  have he₂ (u : TorusSite (b * N)) (y : TorusSite N) :
      exp (-c * torusDist u (scaleSite b y) / b) = decay (c / b) u (scaleSite b y) := by
    unfold decay
    congr 1
    ring
  let E := fun x : TorusSite (b * N) => ∑ u, decay r x u * ∑ q, decay (c / b) u (scaleSite b q) * w q
  have hE (x) : E x = ∑ q, D x q * w q := by
    unfold E D
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun u _ => by ring
  simp only [he₁, he₂]
  change (∑ xs : Fin 3 → TorusSite (b * N), (∏ i, decay (c / b) (xs i) (scaleSite b (ys i))) *
      ∑ x, (∏ i, decay r x (xs i)) * E x) ≤ _
  calc
    _ = ∑ x, (∏ i, D x (ys i)) * ∑ q, D x q * w q := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = (∑ xs : Fin 3 → TorusSite (b * N), ∏ i, decay r x (xs i) *
            decay (c / b) (xs i) (scaleSite b (ys i))) * E x := by
          rw [sum_mul]
          exact sum_congr rfl fun xs _ => by rw [prod_mul_distrib]; ring
        _ = _ := by
          have hp := Fintype.prod_sum (fun (i : Fin 3) (u : TorusSite (b * N)) =>
            decay r x u * decay (c / b) u (scaleSite b (ys i)))
          change (∏ i, D x (ys i)) = _ at hp
          rw [← hp, hE, mul_sum]
    _ ≤ M ^ 4 * ∑ q, (∑ x, (∏ i, d x (ys i)) * d x q) * w q := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun q _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hp := prod_le_prod₀ (s := (univ : Finset (Fin 3))) (fun i _ => hD₀ x (ys i)) (fun i _ => hD x (ys i))
      have hMp : 0 ≤ ∏ i, M * d x (ys i) :=
        prod_nonneg fun i _ => mul_nonneg hM (decay_pos x (scaleSite b (ys i))).le
      have ht := mul_le_mul hp (hD x q) (hD₀ x q) hMp
      have h := mul_le_mul_of_nonneg_right ht (hw q)
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
      calc
        _ = ((∏ i, D x (ys i)) * D x q) * w q := by ring
        _ ≤ ((M ^ 3 * ∏ i, d x (ys i)) * (M * d x q)) * w q := h
        _ = _ := by ring
    _ ≤ _ := by
      have h := sum_le_sum (s := (univ : Finset (TorusSite N))) fun q _ =>
        mul_le_mul_of_nonneg_right (metric_coarse_stars (b := b) hr.le ys q) (hw q)
      have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hM 4)
      refine h'.trans_eq ?_
      dsimp only [M, d]
      have hEq (p : TorusSite N) : (∏ i, decay r p (ys i)) = exp (-r * ∑ i, torusDist p (ys i)) := by
        simp only [decay, ← exp_sum, mul_sum]
      simp only [hEq, Nat.cast_ofNat, show (4 : ℝ) * r * (3 + 1) = 16 * r by ring]
      unfold decay
      have hh (q : TorusSite N) :
          ((b : ℝ) ^ 4 * exp (16 * r) *
            ∑ p : TorusSite N, exp (-r * ∑ i, torusDist p (ys i)) * exp (-r * torusDist p q)) * w q =
          ((b : ℝ) ^ 4 * exp (16 * r)) *
            ((∑ p : TorusSite N, exp (-r * ∑ i, torusDist p (ys i)) * exp (-r * torusDist p q)) * w q) := by
        ring
      simp only [hh, ← mul_sum]
      rw [show (∑ q : TorusSite N,
        (∑ p : TorusSite N, exp (-r * ∑ i, torusDist p (ys i)) * exp (-r * torusDist p q)) * w q) =
          ∑ p : TorusSite N, exp (-r * ∑ i, torusDist p (ys i)) *
            ∑ q : TorusSite N, exp (-r * torusDist p q) * w q by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring]
      ring

open MeasureTheory Filter

private theorem metric_integrable_envelope {P : ℕ} [NeZero P] {μ : Measure (TorusField P)}
    (r : ℝ) {k : ℕ} (xs : Fin k → TorusSite P)
    (hi : ∀ u : TorusSite P, Integrable (fun φ => exp (|φ u| / 2)) μ) :
    Integrable (fun φ : TorusField P => envGrowth r 1 xs (fun u => φ u / 2)) μ := by
  simp only [envGrowth, Pi.one_apply, one_mul, exp_add, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact integrable_finsetSum _ fun x _ => (integrable_finsetSum _ fun u _ =>
    (hi u).const_mul _).const_mul _

/-- The leading Gaussian term in paper line 3958, with the factor b⁻¹
after including the normalisation and the three link prefactors. -/
public theorem metric_gaussian_old_derivative {r c K L B : ℝ}
    (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 4 ≤ (b : ℝ))
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (J : TorusSite (b * N) → TorusSite N → ℝ)
    (hJ : ∀ u y, |J u y| ≤ (K / b) * exp (-c * torusDist u (scaleSite b y) / b))
    (μ : Measure (TorusField (b * N))) (φ' : TorusField N)
    (hm : ∀ u : TorusSite (b * N), Integrable (fun φ => exp (|φ u| / 2)) μ ∧
      ∫ φ, exp (|φ u| / 2) ∂μ ≤ L * ∑ q, exp (-c * torusDist u (scaleSite b q) / b + |φ' q| / 4))
    (F : (Fin 3 → TorusSite (b * N)) → TorusField (b * N) → ℝ)
    (hFm : ∀ xs, AEStronglyMeasurable (F xs) μ)
    (hF : ∀ xs φ, |F xs φ| ≤ B * envGrowth r 1 xs (fun u => φ u / 2))
    (ys : Fin 3 → TorusSite N) :
    let G := fun φ => ∑ xs, (∏ i, J (xs i) (ys i)) * F xs φ
    Integrable G μ ∧
    ((b : ℝ) ^ 2)⁻¹ * |∫ φ, G φ ∂μ| ≤
      (K ^ 3 * L * coerciveExpMass (r / 2) ^ 4 * exp (16 * r)) / b *
        B * envGrowth r 1 ys (fun y => φ' y / 4) := by
  let G := fun φ => ∑ xs, (∏ i, J (xs i) (ys i)) * F xs φ
  let W := fun q => exp (|φ' q| / 4)
  let C := coerciveExpMass (r / 2) ^ 4 * exp (16 * r)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hEnv (xs : Fin 3 → TorusSite (b * N)) := metric_integrable_envelope r xs (fun u => (hm u).1)
  have hFi (xs) : Integrable (F xs) μ :=
    ((hEnv xs).const_mul B).mono' (hFm xs) (Eventually.of_forall fun φ => by
      simpa only [Real.norm_eq_abs] using hF xs φ)
  refine ⟨integrable_finsetSum _ fun xs _ => (hFi xs).const_mul _, ?_⟩
  let E := fun (xs : Fin 3 → TorusSite (b * N)) =>
    ∑ x : TorusSite (b * N), exp (-r * ∑ i, torusDist x (xs i)) *
      ∑ u : TorusSite (b * N), exp (-r * torusDist x u) *
        ∑ q : TorusSite N, exp (-c * torusDist u (scaleSite b q) / b) * W q
  have hInt (xs) : |∫ φ, F xs φ ∂μ| ≤ B * L * E xs := by
    have hh := integral_mono (hFi xs).abs ((hEnv xs).const_mul B) (hF xs)
    calc
      _ ≤ ∫ φ, |F xs φ| ∂μ := abs_integral_le_integral_abs
      _ ≤ _ := hh
      _ = B * ∫ φ, envGrowth r 1 xs (fun u => φ u / 2) ∂μ := integral_const_mul _ _
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hB
        simp only [envGrowth, Pi.one_apply, one_mul, exp_add, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hI (x : TorusSite (b * N)) :
            (∫ φ, ∑ u, exp (-r * torusDist x u) * exp (|φ u| / 2) ∂μ) =
              ∑ u, exp (-r * torusDist x u) * ∫ φ, exp (|φ u| / 2) ∂μ := by
          rw [integral_finsetSum _ (fun u _ => (hm u).1.const_mul _)]
          exact sum_congr rfl fun u _ => integral_const_mul _ _
        rw [integral_finsetSum _ (fun x _ => (integrable_finsetSum _ fun u _ =>
          ((hm u).1.const_mul _)).const_mul _)]
        have hh (x : TorusSite (b * N)) :
            (∫ φ, exp (-r * ∑ i, torusDist x (xs i)) *
              ∑ u, exp (-r * torusDist x u) * exp (|φ u| / 2) ∂μ) ≤
            L * (exp (-r * ∑ i, torusDist x (xs i)) *
              ∑ u, exp (-r * torusDist x u) *
                ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * W q) := by
          rw [integral_const_mul, hI, mul_left_comm L]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          rw [mul_sum]
          refine sum_le_sum fun u _ => ?_
          rw [mul_left_comm L]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          simpa only [exp_add, W] using (hm u).2
        dsimp only [E]
        rw [mul_sum]
        exact sum_le_sum fun x _ => hh x
  have hJp (xs : Fin 3 → TorusSite (b * N)) : (∏ i, |J (xs i) (ys i)|) ≤
      (K / b) ^ 3 * ∏ i, exp (-c * torusDist (xs i) (scaleSite b (ys i)) / b) := by
    have h := prod_le_prod₀ (s := (univ : Finset (Fin 3)))
      (fun i _ => abs_nonneg (J (xs i) (ys i))) (fun i _ => hJ (xs i) (ys i))
    rwa [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  have hgeom := metric_gaussian_derivative_sum hr hc hb ys W (fun q => (exp_pos _).le)
  have hn : (0 : ℝ) ≤ (K / b) ^ 3 * (B * L) := by positivity
  change ((b : ℝ) ^ 2)⁻¹ * |∫ φ, G φ ∂μ| ≤ _
  rw [show (K ^ 3 * L * coerciveExpMass (r / 2) ^ 4 * exp (16 * r)) =
    K ^ 3 * L * C by dsimp [C]; ring]
  have hEstimate : |∫ φ, G φ ∂μ| ≤ (K / b) ^ 3 * (B * L) *
      ((b : ℝ) ^ 4 * C * envGrowth r 1 ys (fun y => φ' y / 4)) := by
    calc
      |∫ φ, G φ ∂μ| ≤ ∑ xs, (∏ i, |J (xs i) (ys i)|) * |∫ φ, F xs φ ∂μ| := by
        dsimp only [G]
        rw [integral_finsetSum _ (fun xs _ => (hFi xs).const_mul _)]
        simp only [integral_const_mul, ← abs_prod, ← abs_mul]
        exact abs_sum_le_sum_abs _ _
      _ ≤ (K / b) ^ 3 * (B * L) * ∑ xs : Fin 3 → TorusSite (b * N),
            (∏ i, exp (-c * torusDist (xs i) (scaleSite b (ys i)) / b)) * E xs := by
        rw [mul_sum]
        refine sum_le_sum fun xs _ => ?_
        have h := mul_le_mul (hJp xs) (hInt xs) (abs_nonneg _)
          (mul_nonneg (by positivity) (prod_nonneg fun _ _ => (exp_pos _).le))
        exact h.trans_eq (by ring)
      _ ≤ (K / b) ^ 3 * (B * L) * ((b : ℝ) ^ 4 * C * envGrowth r 1 ys (fun y => φ' y / 4)) := by
        apply mul_le_mul_of_nonneg_left _ hn
        simpa only [E, envGrowth, Pi.one_apply, one_mul, exp_add, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), C, W] using hgeom
  refine (mul_le_mul_of_nonneg_left hEstimate (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
  field_simp [hb₀.ne']

end Phi44.Proofs
