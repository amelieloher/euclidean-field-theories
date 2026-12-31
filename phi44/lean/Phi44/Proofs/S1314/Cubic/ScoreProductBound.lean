module

public import Phi44.Proofs.S1314.Cubic.ScoreProductCalculus
public import Phi44.Proofs.S1314.Cubic.JoinedEnvelopes

/-!
# Contracting the nonlinear score and the reference gradient

The seven surviving third-derivative terms join their localization
brackets at the summed site. The envelope at doubled field is the
one requested by Lemma 8.20 in line 4813.
-/

open Matrix Finset Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {φ : TorusField N} {r : ℝ}

private theorem env_nonneg {n : ℕ} (a : Fin n → TorusSite N) (v : ℝ) :
    0 ≤ envGrowth v 1 a φ := by
  unfold envGrowth
  exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by simp) (exp_nonneg _))
    (sum_nonneg fun _ _ => exp_nonneg _)

private theorem join_term {m n : ℕ} (hm : m ≤ 3) (hn : n ≤ 3)
    (a : Fin m → TorusSite N) (b : Fin n → TorusSite N) (p : Fin 3 → TorusSite N)
    (hidx : ∀ x : TorusSite N, (∑ i, torusDist x (a i)) + ∑ j, torusDist x (b j) = ∑ k, torusDist x (p k))
    (hr : 0 < r) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (U V : TorusSite N → ℝ)
    (hU : ∀ v, |U v| ≤ A * envGrowth (8 * r) 1 (Fin.cons v a) φ)
    (hV : ∀ v, |V v| ≤ B * envGrowth (8 * r) 1 (Fin.cons v b) φ) :
    (∑ v, |U v * V v|) ≤ A * B * (2 * coerciveExpMass r ^ 3 * envGrowth r 1 p ((2 : ℝ) • φ)) := by
  have hp : envGrowth r 1 (Fin.append a b) ((2 : ℝ) • φ) = envGrowth r 1 p ((2 : ℝ) • φ) := by
    unfold envGrowth
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hidx]
  have h (v : TorusSite N) :
      |U v * V v| ≤ A * B * (envGrowth (8 * r) 1 (Fin.cons v a) φ *
        envGrowth (8 * r) 1 (Fin.cons v b) φ) := by
    rw [abs_mul]
    exact (mul_le_mul (hU v) (hV v) (abs_nonneg _) (mul_nonneg hA (env_nonneg (φ := φ) _ _))).trans_eq (by ring)
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [← mul_sum, ← hp]
  exact mul_le_mul_of_nonneg_left (cubic_joined_envGrowth hm hn hr a b φ) (mul_nonneg hA hB)

/-- Abstract Leibniz estimate with the individual coordinate
brackets as assumptions. The third derivative of the second factor
vanishes, so the first factor needs only positive-order derivatives. -/
public theorem cubic_scoreProduct_third_bound
    (U V : TorusSite N → TorusField N → ℝ) (hU : ∀ v, ContDiff ℝ ∞ (U v)) (hV : ∀ v, ContDiff ℝ ∞ (V v))
    (hr : 0 < r) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU₁ : ∀ v i, |sitePartial i (U v) φ| ≤ A * envGrowth (8 * r) 1 (Fin.cons v ![i]) φ)
    (hU₂ : ∀ v i j, |sitePartial j (sitePartial i (U v)) φ| ≤ A * envGrowth (8 * r) 1 (Fin.cons v ![i, j]) φ)
    (hU₃ : ∀ v i j k, |sitePartial k (sitePartial j (sitePartial i (U v))) φ| ≤
      A * envGrowth (8 * r) 1 (Fin.cons v ![i, j, k]) φ)
    (hV₀ : ∀ v, |V v φ| ≤ B * envGrowth (8 * r) 1 (Fin.cons v Fin.elim0) φ)
    (hV₁ : ∀ v i, |sitePartial i (V v) φ| ≤ B * envGrowth (8 * r) 1 (Fin.cons v ![i]) φ)
    (hV₂ : ∀ v i j, |sitePartial j (sitePartial i (V v)) φ| ≤ B * envGrowth (8 * r) 1 (Fin.cons v ![i, j]) φ)
    (hV₃ : ∀ v i j k, sitePartial k (sitePartial j (sitePartial i (V v))) φ = 0)
    (i j k : TorusSite N) :
    let S (ψ : TorusField N) := ∑ v, U v ψ * V v ψ
    |sitePartial k (sitePartial j (sitePartial i S)) φ| ≤
      7 * (A * B * (2 * coerciveExpMass r ^ 3 * envGrowth r 1 ![i, j, k] ((2 : ℝ) • φ))) := by
  intro S
  let T := A * B * (2 * coerciveExpMass r ^ 3 * envGrowth r 1 ![i, j, k] ((2 : ℝ) • φ))
  have hs₁ : sitePartial i S = fun ψ => ∑ v, sitePartial i (U v * V v) ψ :=
    cubic_sitePartial_sum univ (fun v => U v * V v) (fun v _ => (hU v).mul (hV v)) i
  have hs₂ : sitePartial j (sitePartial i S) = fun ψ => ∑ v, sitePartial j (sitePartial i (U v * V v)) ψ := by
    rw [hs₁]
    exact cubic_sitePartial_sum univ _ (fun v _ => cubic_sitePartial_smooth ((hU v).mul (hV v)) i) j
  have hs₃ : sitePartial k (sitePartial j (sitePartial i S)) =
      fun ψ => ∑ v, sitePartial k (sitePartial j (sitePartial i (U v * V v))) ψ := by
    rw [hs₂]
    exact cubic_sitePartial_sum univ _
      (fun v _ => cubic_sitePartial_smooth (cubic_sitePartial_smooth ((hU v).mul (hV v)) i) j) k
  let U₁ (x v : TorusSite N) := sitePartial x (U v) φ
  let U₂ (x y v : TorusSite N) := sitePartial y (sitePartial x (U v)) φ
  let U₃ (v : TorusSite N) := sitePartial k (sitePartial j (sitePartial i (U v))) φ
  let V₁ (x v : TorusSite N) := sitePartial x (V v) φ
  let V₂ (x y v : TorusSite N) := sitePartial y (sitePartial x (V v)) φ
  have he (v : TorusSite N) :
      sitePartial k (sitePartial j (sitePartial i (U v * V v))) φ =
        U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v + U₁ i v * V₂ j k v +
          U₂ j k v * V₁ i v + U₁ j v * V₂ i k v + U₁ k v * V₂ i j v := by
    have hh := congrFun (cubic_sitePartial_product_three (hU v) (hV v) i j k) φ
    simp only [Pi.mul_apply, Pi.add_apply, hV₃, mul_zero, add_zero] at hh
    dsimp [U₁, U₂, U₃, V₁, V₂]
    rw [hh]
    ring
  have h₀ : ∑ v, |U₃ v * V v φ| ≤ T :=
    join_term (by decide) (by decide) ![i, j, k] Fin.elim0 ![i, j, k]
      (by intro; rw [Fin.sum_univ_zero, add_zero]) hr hA hB U₃ (fun v => V v φ)
      (fun v => hU₃ v i j k) hV₀
  have h₁ : ∑ v, |U₂ i j v * V₁ k v| ≤ T :=
    join_term (by decide) (by decide) ![i, j] ![k] ![i, j, k]
      (by intro x; rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]; rfl) hr hA hB
      (U₂ i j) (V₁ k) (fun v => hU₂ v i j) (fun v => hV₁ v k)
  have h₂ : ∑ v, |U₂ i k v * V₁ j v| ≤ T :=
    join_term (by decide) (by decide) ![i, k] ![j] ![i, j, k]
      (by
        intro x
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
        change torusDist x i + torusDist x k + torusDist x j =
          torusDist x i + torusDist x j + torusDist x k
        abel) hr hA hB (U₂ i k) (V₁ j) (fun v => hU₂ v i k) (fun v => hV₁ v j)
  have h₃ : ∑ v, |U₁ i v * V₂ j k v| ≤ T :=
    join_term (by decide) (by decide) ![i] ![j, k] ![i, j, k]
      (by
        intro x
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
        change torusDist x i + (torusDist x j + torusDist x k) =
          torusDist x i + torusDist x j + torusDist x k
        abel) hr hA hB (U₁ i) (V₂ j k) (fun v => hU₁ v i) (fun v => hV₂ v j k)
  have h₄ : ∑ v, |U₂ j k v * V₁ i v| ≤ T :=
    join_term (by decide) (by decide) ![j, k] ![i] ![i, j, k]
      (by
        intro x
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
        change torusDist x j + torusDist x k + torusDist x i =
          torusDist x i + torusDist x j + torusDist x k
        abel) hr hA hB (U₂ j k) (V₁ i) (fun v => hU₂ v j k) (fun v => hV₁ v i)
  have h₅ : ∑ v, |U₁ j v * V₂ i k v| ≤ T :=
    join_term (by decide) (by decide) ![j] ![i, k] ![i, j, k]
      (by
        intro x
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
        change torusDist x j + (torusDist x i + torusDist x k) =
          torusDist x i + torusDist x j + torusDist x k
        abel) hr hA hB (U₁ j) (V₂ i k) (fun v => hU₁ v j) (fun v => hV₂ v i k)
  have h₆ : ∑ v, |U₁ k v * V₂ i j v| ≤ T :=
    join_term (by decide) (by decide) ![k] ![i, j] ![i, j, k]
      (by
        intro x
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
        change torusDist x k + (torusDist x i + torusDist x j) =
          torusDist x i + torusDist x j + torusDist x k
        abel) hr hA hB (U₁ k) (V₂ i j) (fun v => hU₁ v k) (fun v => hV₂ v i j)
  rw [hs₃]
  simp_rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum (v : TorusSite N) :
      |U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v + U₁ i v * V₂ j k v +
          U₂ j k v * V₁ i v + U₁ j v * V₂ i k v + U₁ k v * V₂ i j v| ≤
        |U₃ v * V v φ| + |U₂ i j v * V₁ k v| + |U₂ i k v * V₁ j v| + |U₁ i v * V₂ j k v| +
          |U₂ j k v * V₁ i v| + |U₁ j v * V₂ i k v| + |U₁ k v * V₂ i j v| := by
    have h₁' := abs_add_le (U₃ v * V v φ) (U₂ i j v * V₁ k v)
    have h₂' := abs_add_le (U₃ v * V v φ + U₂ i j v * V₁ k v) (U₂ i k v * V₁ j v)
    have h₃' := abs_add_le (U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v) (U₁ i v * V₂ j k v)
    have h₄' := abs_add_le (U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v +
      U₁ i v * V₂ j k v) (U₂ j k v * V₁ i v)
    have h₅' := abs_add_le (U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v +
      U₁ i v * V₂ j k v + U₂ j k v * V₁ i v) (U₁ j v * V₂ i k v)
    have h₆' := abs_add_le (U₃ v * V v φ + U₂ i j v * V₁ k v + U₂ i k v * V₁ j v +
      U₁ i v * V₂ j k v + U₂ j k v * V₁ i v + U₁ j v * V₂ i k v) (U₁ k v * V₂ i j v)
    linarith only [h₁', h₂', h₃', h₄', h₅', h₆']
  refine (sum_le_sum fun v _ => hsum v).trans ?_
  simp only [sum_add_distrib]
  change _ ≤ 7 * T
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

end Phi44.Proofs
