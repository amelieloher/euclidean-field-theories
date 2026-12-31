module

public import Phi44.Defs.S8a.Tensor
public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S9.Flow.LiftedSums
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Limits of the fitted kernel sums

The exponential entry bounds control both the total and the
second moment on the expanding tori. For the fourth derivative the
anchored envelope is dominated by a product of three exponential
weights (paper line 2952).
-/

open Filter Set
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem reduce_lift {N : ℕ} [NeZero N] (x : TorusSite N) :
    refZ4Reduce N (torusLift x) = x := funext fun _ => ZMod.coe_valMinAbs _

private theorem norm_lift {N : ℕ} [NeZero N] (x : TorusSite N) :
    siteNorm (torusLift x) = torusDist x 0 := by
  unfold siteNorm torusDist
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cdist_eq_valMinAbs, Pi.zero_apply, sub_zero]
  change ((x i).valMinAbs : ℝ) ^ 2 = ((x i).valMinAbs.natAbs : ℝ) ^ 2
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem weighted_square_bound {a : ℝ} (ha : 0 < a) (x : Site) :
    (x 0 : ℝ) ^ 2 * Real.exp (-a * siteNorm x) ≤
      (2 / (a / 2) ^ 2) * Real.exp (-(a / 2) * siteNorm x) := by
  let d := siteNorm x
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx : (x 0 : ℝ) ^ 2 ≤ d ^ 2 := by
    have hh := refZ4_abs_le_siteNorm x 0
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / 2 * d by positivity)
  have he : d ^ 2 ≤ (2 / (a / 2) ^ 2) * Real.exp (a / 2 * d) := by
    have hpos : 0 < (a / 2) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith only [hp, sq_nonneg (a / 2 * d), show 0 ≤ a / 2 * d by positivity]
  change (x 0 : ℝ) ^ 2 * Real.exp (-a * d) ≤ _
  calc
    _ ≤ (2 / (a / 2) ^ 2) * Real.exp (a / 2 * d) * Real.exp (-a * d) :=
      mul_le_mul_of_nonneg_right (hx.trans he) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [d]
      ring

/-- Entrywise convergence with an exponential bound gives convergence
of the anchored total and of the second moment. -/
public theorem criticalFlow_matrixTotals_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (F : ∀ n, Matrix (TorusSite (N n)) (TorusSite (N n)) ℝ)
    (hF : ∀ n y, |F n 0 y| ≤ C * Real.exp (-α * torusDist y 0))
    (hLocal : ∀ y : Site, ∃ l : ℝ, Tendsto (fun n => F n 0 (refZ4Reduce (N n) y)) atTop (𝓝 l)) :
    (∃ l : ℝ, Tendsto (fun n => matrixTotal (F n)) atTop (𝓝 l)) ∧
      ∃ l : ℝ, Tendsto (fun n => secondMoment (F n)) atTop (𝓝 l) := by
  choose f hf using hLocal
  let L (n : ℕ) (x : TorusSite (N n)) := torusLift x
  let R (n : ℕ) := refZ4Reduce (N n)
  have hL (n : ℕ) : Function.LeftInverse (R n) (L n) := reduce_lift
  have hR (x : Site) : ∀ᶠ n in atTop, L n (R n x) = x :=
    (refZ4_eventually_coord x hN).mono fun _ hn => refZ4_torusLift_reduce x hn
  let W (a : ℝ) (x : Site) := Real.exp (-a * siteNorm x)
  have hW {a : ℝ} (ha : 0 < a) : Summable (W a) := by
    simpa only [W, sub_zero] using refZ4_exp_summable ha 0
  have hD (n : ℕ) (y : TorusSite (N n)) : ‖F n 0 y‖ ≤ C * W α (L n y) := by
    simpa only [W, L, norm_lift, Real.norm_eq_abs] using hF n y
  have h₁ := criticalFlow_sum_over_lifts L R hL hR hf ((hW hα).mul_left C)
    (fun _ => mul_nonneg hC (Real.exp_pos _).le) (.of_forall hD)
  refine ⟨⟨_, h₁.2⟩, ?_⟩
  let B (y : Site) := (C * (2 / (α / 2) ^ 2)) * W (α / 2) y
  have hB : Summable B := (hW (by positivity)).mul_left _
  have hB₀ (y : Site) : 0 ≤ B y := by unfold B W; positivity
  have hweight (n : ℕ) (y : TorusSite (N n)) :
      firstCoordSq y = ((L n y) 0 : ℝ) ^ 2 := rfl
  have hF' (y : Site) : Tendsto (fun n => firstCoordSq (R n y) * F n 0 (R n y)) atTop
      (𝓝 ((y 0 : ℝ) ^ 2 * f y)) := by
    refine ((hf y).const_mul ((y 0 : ℝ) ^ 2)).congr' ?_
    filter_upwards [hR y] with n hn
    rw [hweight, hn]
  have hD' (n : ℕ) (y : TorusSite (N n)) : ‖firstCoordSq y * F n 0 y‖ ≤ B (L n y) := by
    rw [norm_mul, hweight, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hD n y) (sq_nonneg _)).trans ?_
    dsimp only [B, W]
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_square_bound hα _) hC
  exact ⟨_, (criticalFlow_sum_over_lifts L R hL hR hF' hB hB₀ (.of_forall hD')).2⟩

private theorem anchored_envelope {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a)
    (y : Fin 3 → TorusSite N) :
    env a 1 (Fin.cons 0 y) ≤ convexExpMass (a / 2) *
      Real.exp (-(a / 6) * ∑ i, torusDist (y i) 0) := by
  unfold env
  simp only [Pi.one_apply, one_mul, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ]
  let W := Real.exp (-(a / 6) * ∑ i, torusDist (y i) 0)
  have he : (∑ x : TorusSite N, Real.exp (-(a / 2) * torusDist x 0) * W) ≤
      convexExpMass (a / 2) * W := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [torusDist_comm 0 _] using convex_sum_exp (a / 2) (by positivity) (0 : TorusSite N))
      (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun x _ => ?_).trans he
  dsimp only [W]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh : ∑ i, torusDist (y i) 0 ≤ 3 * torusDist x 0 + ∑ i, torusDist x (y i) := by
    calc
      _ ≤ ∑ i : Fin 3, (torusDist x 0 + torusDist x (y i)) := Finset.sum_le_sum fun i _ => by
        have h := convex_dist_triangle (y i) x 0
        rw [torusDist_comm (y i) x] at h
        linarith
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hh' : 0 ≤ ∑ i, torusDist x (y i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left hh ha.le, mul_nonneg ha.le hh']

private theorem sum_exp_three {a : ℝ} (ha : 0 < a) :
    Summable (fun y : Fin 3 → Site => Real.exp (-a * ∑ i, siteNorm (y i))) := by
  let f (z : Site) := Real.exp (-a * siteNorm z)
  have hf : Summable f := by simpa only [sub_zero] using refZ4_exp_summable ha 0
  have hf₀ (z : Site) : 0 ≤ f z := (Real.exp_pos _).le
  have h₁ := hf.mul_of_nonneg hf hf₀ hf₀
  have h₂ := hf.mul_of_nonneg h₁ hf₀ (fun z => mul_nonneg (hf₀ z.1) (hf₀ z.2))
  have hi : Function.Injective (fun y : Fin 3 → Site => (y 0, y 1, y 2)) := by
    intro x y h
    funext j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  refine (h₂.comp_injective hi).congr fun y => ?_
  simp only [Function.comp_apply, f, Fin.sum_univ_three, ← Real.exp_add]
  congr 1
  ring

/-- A fourth tensor bounded by the anchored envelope has a convergent
total if its anchored entries converge. -/
public theorem criticalFlow_tensorTotal_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (F : ∀ n, (Fin 4 → TorusSite (N n)) → ℝ)
    (hF : ∀ n y, |F n (Fin.cons 0 y)| ≤ C * env α 1 (Fin.cons 0 y))
    (hLocal : ∀ y : Fin 3 → Site, ∃ l : ℝ, Tendsto (fun n =>
      F n (Fin.cons 0 (fun i => refZ4Reduce (N n) (y i)))) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n => tensorTotal (k := 3) (F n)) atTop (𝓝 l) := by
  choose f hf using hLocal
  let L (n : ℕ) (x : Fin 3 → TorusSite (N n)) (i : Fin 3) := torusLift (x i)
  let R (n : ℕ) (x : Fin 3 → Site) (i : Fin 3) := refZ4Reduce (N n) (x i)
  have hL (n : ℕ) : Function.LeftInverse (R n) (L n) := fun _ => funext fun _ => reduce_lift _
  have hR (x : Fin 3 → Site) : ∀ᶠ n in atTop, L n (R n x) = x := by
    have he (i : Fin 3) : ∀ᶠ n in atTop, torusLift (refZ4Reduce (N n) (x i)) = x i :=
      (refZ4_eventually_coord (x i) hN).mono fun _ hn => refZ4_torusLift_reduce (x i) hn
    exact (eventually_all.mpr he).mono fun _ hn => funext hn
  let B (y : Fin 3 → Site) := (C * convexExpMass (α / 2)) *
    Real.exp (-(α / 6) * ∑ i, siteNorm (y i))
  have hB : Summable B := (sum_exp_three (by positivity : 0 < α / 6)).mul_left _
  have hB₀ (y : Fin 3 → Site) : 0 ≤ B y :=
    mul_nonneg (mul_nonneg hC (convexExpMass_pos (by positivity)).le) (Real.exp_pos _).le
  have hD (n : ℕ) (y : Fin 3 → TorusSite (N n)) : ‖F n (Fin.cons 0 y)‖ ≤ B (L n y) := by
    rw [Real.norm_eq_abs, show B (L n y) = (C * convexExpMass (α / 2)) *
      Real.exp (-(α / 6) * ∑ i, torusDist (y i) 0) by simp only [B, L, norm_lift], mul_assoc]
    exact (hF n y).trans (mul_le_mul_of_nonneg_left (anchored_envelope hα y) hC)
  exact ⟨_, (criticalFlow_sum_over_lifts L R hL hR hf hB hB₀ (.of_forall hD)).2⟩

end Phi44.Proofs
