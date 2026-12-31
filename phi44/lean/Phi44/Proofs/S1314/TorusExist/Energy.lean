module

public import Phi44.Defs.S1314.TorusDynamics

/-!
# The energy estimate for the torus drift (background for `torusLangevinExists`)

For `φ = u + w` the drift `F(φ) = Δφ − mφ − gφ³` of the torus Langevin equation, with `g > 0`, satisfies the one-sided bound
`⟨u, F(u + w)⟩ ≤ C (1 + ∑ₓ w(x)⁴)` for a constant `C = C(L, m, g)`: the cubic term absorbs the linear terms. This is the
a priori estimate that prevents explosion of `ψ' = F(ψ + √2 W)`.
-/

namespace Phi44.Proofs.TorusExist

open Finset
open scoped Matrix

variable {L : ℕ} [NeZero L]

/-- The drift as a field. -/
@[expose] public noncomputable def drift (L : ℕ) [NeZero L] (m g : ℝ) (φ : TorusField L) : TorusField L :=
  torusLangevinDrift L m g φ

private lemma poly_bound (K g : ℝ) (hg : 0 < g) (φ w : ℝ) :
    K * (3 * φ ^ 2 + 2 * w ^ 2) - g * φ ^ 4 + g * (w * φ ^ 3) ≤
      9 * K ^ 2 / g + K ^ 2 + (27 * g / 4 + 1) * w ^ 4 := by
  have h1 : 3 * K * φ ^ 2 ≤ g / 4 * φ ^ 4 + 9 * K ^ 2 / g := by
    have : 0 ≤ (g * φ ^ 2 / 2 - 3 * K) ^ 2 := sq_nonneg _
    have e : (g * φ ^ 2 / 2 - 3 * K) ^ 2 = g ^ 2 / 4 * φ ^ 4 - 3 * K * g * φ ^ 2 + 9 * K ^ 2 := by ring
    have h2 : 3 * K * φ ^ 2 * g ≤ g ^ 2 / 4 * φ ^ 4 + 9 * K ^ 2 := by nlinarith
    rw [← sub_nonneg]
    have : 0 ≤ (g ^ 2 / 4 * φ ^ 4 + 9 * K ^ 2 - 3 * K * φ ^ 2 * g) / g := div_nonneg (by linarith) hg.le
    calc (0:ℝ) ≤ (g ^ 2 / 4 * φ ^ 4 + 9 * K ^ 2 - 3 * K * φ ^ 2 * g) / g := this
      _ = _ := by field_simp
  have h3 : w * φ ^ 3 ≤ φ ^ 4 / 4 + 27 / 4 * w ^ 4 := by
    nlinarith [sq_nonneg (φ ^ 2 - 3 * φ * w), sq_nonneg (φ * w - 3 * w ^ 2), sq_nonneg (φ - 3 * w),
      sq_nonneg (φ ^ 2), sq_nonneg (w ^ 2), sq_nonneg (φ * w), sq_nonneg (φ ^ 2 - 2 * φ * w),
      mul_self_nonneg (φ ^ 2 - 3 * φ * w + 3 * w ^ 2)]
  have h4 : 2 * K * w ^ 2 ≤ w ^ 4 + K ^ 2 := by nlinarith [sq_nonneg (w ^ 2 - K)]
  have h5 : 0 ≤ g * φ ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hg.le]


private lemma linear_part (m : ℝ) (u φ : TorusField L) :
    ∑ x, u x * ((laplacian L *ᵥ φ) x - m * φ x) ≤
      ((∑ x, ∑ y, |laplacian L x y| + |m|) / 2) * (∑ x, u x ^ 2 + ∑ x, φ x ^ 2) := by
  set U := ∑ x, u x ^ 2
  set Φ := ∑ x, φ x ^ 2
  have hU : ∀ x, u x ^ 2 ≤ U := fun x => Finset.single_le_sum (f := fun x => u x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have hΦ : ∀ x, φ x ^ 2 ≤ Φ := fun x => Finset.single_le_sum (f := fun x => φ x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ a b : ℝ, a ^ 2 ≤ U → b ^ 2 ≤ Φ → |a * b| ≤ (U + Φ) / 2 := by
    intro a b ha hb
    rw [abs_mul]
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  have h1 : ∑ x, u x * (laplacian L *ᵥ φ) x ≤ (∑ x, ∑ y, |laplacian L x y|) / 2 * (U + Φ) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc ∑ x, ∑ y, u x * (laplacian L x y * φ y)
        ≤ ∑ x, ∑ y, |laplacian L x y| * ((U + Φ) / 2) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          calc u x * (laplacian L x y * φ y) = laplacian L x y * (u x * φ y) := by ring
            _ ≤ |laplacian L x y * (u x * φ y)| := le_abs_self _
            _ = |laplacian L x y| * |u x * φ y| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (key _ _ (hU x) (hΦ y)) (abs_nonneg _)
      _ = _ := by simp only [← Finset.sum_mul]; ring
  have h2 : -(∑ x, u x * (m * φ x)) ≤ |m| / 2 * (U + Φ) := by
    have : ∀ x, -(u x * (m * φ x)) ≤ |m| * ((u x ^ 2 + φ x ^ 2) / 2) := by
      intro x
      have h3 : -(u x * (m * φ x)) ≤ |m * (u x * φ x)| := by
        calc -(u x * (m * φ x)) = -(m * (u x * φ x)) := by ring
          _ ≤ |m * (u x * φ x)| := neg_le_abs _
      rw [abs_mul] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      nlinarith [sq_abs (u x), sq_abs (φ x), sq_nonneg (|u x| - |φ x|), abs_mul (u x) (φ x)]
    calc -(∑ x, u x * (m * φ x)) = ∑ x, -(u x * (m * φ x)) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ x, |m| * ((u x ^ 2 + φ x ^ 2) / 2) := Finset.sum_le_sum fun x _ => this x
      _ = |m| / 2 * (U + Φ) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]; ring
  have : ∑ x, u x * ((laplacian L *ᵥ φ) x - m * φ x) =
      ∑ x, u x * (laplacian L *ᵥ φ) x - ∑ x, u x * (m * φ x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  nlinarith

/-- The energy estimate: `⟨u, F(u + w)⟩ ≤ C (1 + ∑ w⁴)`. -/
public theorem energy_bound (m g : ℝ) (hg : 0 < g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u w : TorusField L,
      ∑ x, u x * drift L m g (u + w) x ≤ C * (1 + ∑ x, w x ^ 4) := by
  set K := ((∑ x, ∑ y, |laplacian L x y|) + |m|) / 2 with hKdef
  have hK : 0 ≤ K := by positivity
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = 9 * K ^ 2 / g + K ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = 27 * g / 4 + 1 := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by rw [hc₀def]; positivity
  have hc₁ : 0 ≤ c₁ := by rw [hc₁def]; positivity
  refine ⟨max (Fintype.card (TorusSite L) * c₀) c₁, le_max_of_le_right hc₁, fun u w => ?_⟩
  set φ := u + w with hφ
  have hu : ∀ x, u x = φ x - w x := fun x => by simp [hφ]
  have hlin := linear_part (L := L) m u φ
  have hUle : ∑ x, u x ^ 2 ≤ ∑ x, (2 * φ x ^ 2 + 2 * w x ^ 2) :=
    Finset.sum_le_sum fun x _ => by rw [hu]; nlinarith [sq_nonneg (φ x + w x)]
  have hdr : ∀ x, u x * drift L m g φ x =
      u x * ((laplacian L *ᵥ φ) x - m * φ x) - g * φ x ^ 4 + g * (w x * φ x ^ 3) := by
    intro x
    have : drift L m g φ x = (laplacian L *ᵥ φ) x - m * φ x - g * φ x ^ 3 := rfl
    rw [this]
    have h3 : u x = φ x - w x := hu x
    rw [h3]; ring
  have hsum : ∑ x, u x * drift L m g φ x ≤ ∑ x, (c₀ + c₁ * w x ^ 4) := by
    have step : ∑ x, u x * drift L m g φ x =
        ∑ x, u x * ((laplacian L *ᵥ φ) x - m * φ x) +
          ∑ x, (- g * φ x ^ 4 + g * (w x * φ x ^ 3)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hdr]; ring
    rw [step]
    have hK' : K = ((∑ x, ∑ y, |laplacian L x y|) + |m|) / 2 := hKdef
    have e1 : ((∑ x, ∑ y, |laplacian L x y|) + |m|) / 2 * (∑ x, u x ^ 2 + ∑ x, φ x ^ 2) ≤
        K * ∑ x, (3 * φ x ^ 2 + 2 * w x ^ 2) := by
      rw [← hK']
      apply mul_le_mul_of_nonneg_left _ hK
      calc ∑ x, u x ^ 2 + ∑ x, φ x ^ 2 ≤ ∑ x, (2 * φ x ^ 2 + 2 * w x ^ 2) + ∑ x, φ x ^ 2 := by linarith
        _ = ∑ x, (3 * φ x ^ 2 + 2 * w x ^ 2) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : K * ∑ x, (3 * φ x ^ 2 + 2 * w x ^ 2) + ∑ x, (- g * φ x ^ 4 + g * (w x * φ x ^ 3)) ≤
        ∑ x, (c₀ + c₁ * w x ^ 4) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := poly_bound K g hg (φ x) (w x)
      rw [hc₀def, hc₁def]
      linarith
    linarith
  calc ∑ x, u x * drift L m g φ x ≤ ∑ x, (c₀ + c₁ * w x ^ 4) := hsum
    _ = Fintype.card (TorusSite L) * c₀ + c₁ * ∑ x, w x ^ 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ max (Fintype.card (TorusSite L) * c₀) c₁ * (1 + ∑ x, w x ^ 4) := by
        have h1 := le_max_left (Fintype.card (TorusSite L) * c₀) c₁
        have h2 := le_max_right (Fintype.card (TorusSite L) * c₀) c₁
        have h3 : 0 ≤ ∑ x, w x ^ 4 := Finset.sum_nonneg fun x _ => by positivity
        nlinarith [mul_le_mul_of_nonneg_right h2 h3]

end Phi44.Proofs.TorusExist
