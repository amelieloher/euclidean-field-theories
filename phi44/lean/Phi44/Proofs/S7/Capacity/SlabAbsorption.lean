module

public import Phi44.Proofs.S7.Capacity.BlockGeometry
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining dense-cell and sparse-block bounds

Paper lines 1151–1153. The minimum of the two oscillation errors
is paid by the Sobolev lower bound on capacity. A weighted
difference of the correction field is paid by its Dirichlet form.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The smaller error is controlled by either branch of the Sobolev
lower bound on the capacity. -/
public theorem capacity_minimum_cost_le {c C ε η γ b₂ p W : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε)
    (hη : 0 < η) (hγ : 0 < γ) (hb₂ : 0 ≤ b₂) (hp : 0 ≤ p)
    (hεC : ε * C ≤ c ^ 2 * η ^ 2 / 4) (hbig : 2 * C ≤ c * η * γ * b₂)
    (hW : c * min (γ * b₂ * p) (Real.sqrt p) ≤ W) :
    min ε (C * p) ≤ η / 2 * W := by
  have hM₀ : 0 ≤ min ε (C * p) := le_min hε.le (by positivity)
  have hW₀ : 0 ≤ W := le_trans (by positivity) hW
  rcases le_total (Real.sqrt p) (γ * b₂ * p) with hcase | hcase
  · rw [min_eq_right hcase] at hW
    have h₂ : c ^ 2 * p ≤ W ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity) hW 2
      rwa [mul_pow, Real.sq_sqrt hp] at hh
    have h₃ : min ε (C * p) ^ 2 ≤ ε * (C * p) :=
      calc
        _ = min ε (C * p) * min ε (C * p) := sq _
        _ ≤ _ := mul_le_mul (min_le_left _ _) (min_le_right _ _) hM₀ hε.le
    have h₄ : min ε (C * p) ^ 2 ≤ (η / 2 * W) ^ 2 := by
      refine h₃.trans ?_
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
      calc
        _ = (ε * C) * (c ^ 2 * p) := by ring
        _ ≤ (c ^ 2 * η ^ 2 / 4) * W ^ 2 := mul_le_mul hεC h₂ (by positivity) (by positivity)
        _ = _ := by ring
    exact le_of_sq_le_sq h₄ (by positivity)
  · rw [min_eq_left hcase] at hW
    calc
      min ε (C * p) ≤ C * p := min_le_right _ _
      _ ≤ (c * η * γ * b₂ / 2) * p := mul_le_mul_of_nonneg_right (by linarith only [hbig]) hp
      _ = η / 2 * (c * (γ * b₂ * p)) := by ring
      _ ≤ η / 2 * W := mul_le_mul_of_nonneg_left hW (half_pos hη).le

/-- Contribution to the weighted difference cost anchored in one block. -/
@[expose] public noncomputable def capacityBlockP {b N : ℕ} [NeZero b] [NeZero N]
    (ϱ : ℝ) (w f : TorusField (b * N)) (y : TorusSite N) : ℝ :=
  ∑ x ∈ univ.filter (inBlock b y), ∑ z, w x * Real.exp (-ϱ * torusDist x z) * (f x - f z) ^ 2

/-- The global weighted difference cost is the sum of its block costs. -/
public theorem capacity_P_block_sum_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (ϱ : ℝ) (w f : TorusField (b * N)) :
    capacityP ϱ w f = ∑ y : TorusSite N, capacityBlockP ϱ w f y :=
  (capacity_sum_by_block_of hT hb _).symm

/-- Sum the slab estimate, using the sparse-block bound to replace the
absolute oscillation error by the capacity weight. -/
public theorem capacity_absosc_sum_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (_hb : Odd b)
      (w u f : TorusField (b * N)) (W O : TorusField N), IsWeight w →
      ∀ κ L C ε c γ : ℝ, 0 ≤ κ → 0 ≤ L → 0 < C → 0 < ε → 0 < c → 0 < γ →
      ε * C ≤ c ^ 2 * (1 / 8) ^ 2 / 4 →
      2 * C ≤ c * (1 / 8) * γ * (b : ℝ) ^ 2 →
      let z := u - f
      let p (y : TorusSite N) := ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x
      (∀ y, c * min (γ * (b : ℝ) ^ 2 * p y) (Real.sqrt (p y)) ≤ W y) →
      (∀ y, capacityBlockP ϱ w f y ≤ C * p y * O y ^ 2) →
      (∀ y, capacityBlockP ϱ w f y ≤ κ / 4 * (∑ x ∈ univ.filter (inBlock b y), w x * u x ^ 2) +
        L * (∑ x ∈ univ.filter (inBlock b y), ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2) +
        ε * O y ^ 2) →
      capacityP ϱ w u ≤ κ / 2 * (∑ x, w x * u x ^ 2) +
        (2 * L + B) * coerciveEnergy b z + (1 / 8) * ∑ y, W y * O y ^ 2 := by
  obtain ⟨B, hB, hlap⟩ := hΔ ϱ hϱ
  refine ⟨2 * B, by positivity, ?_⟩
  intro b N _ _ hb w u f W O hw κ L C ε c γ hκ hL hC hε hc hγ hsmall hbig z p hW hsp hde
  have hpoint (y : TorusSite N) : capacityBlockP ϱ w f y ≤
      κ / 4 * (∑ x ∈ univ.filter (inBlock b y), w x * u x ^ 2) +
      L * (∑ x ∈ univ.filter (inBlock b y), ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2) +
      (1 / 16) * W y * O y ^ 2 := by
    have hp : 0 ≤ p y :=
      mul_nonneg (by positivity) (sum_nonneg fun x _ => (hw x).1)
    have hmin := capacity_minimum_cost_le hc hC hε (by norm_num : (0 : ℝ) < 1 / 8) hγ
      (sq_nonneg (b : ℝ)) hp hsmall hbig (hW y)
    have h₁ : 0 ≤ κ / 4 * (∑ x ∈ univ.filter (inBlock b y), w x * u x ^ 2) :=
      mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))
    have h₂ : 0 ≤ L * (∑ x ∈ univ.filter (inBlock b y), ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2) :=
      mul_nonneg hL (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hmin (sq_nonneg (O y))
    rw [min_mul_of_nonneg _ _ (sq_nonneg (O y))] at hh
    rcases min_choice (ε * O y ^ 2) ((C * p y) * O y ^ 2) with he | he <;>
      rw [he] at hh
    · linarith only [hde y, hh]
    · linarith only [hsp y, h₁, h₂, hh]
  have hgrad : ∑ x, ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2 =
      z ⬝ᵥ (-laplacian (b * N) *ᵥ z) := by
    rw [convex_laplacian_energy, sum_comm]
  have hcost : capacityP ϱ w f ≤ κ / 4 * (∑ x, w x * u x ^ 2) +
      L * (z ⬝ᵥ (-laplacian (b * N) *ᵥ z)) + (1 / 16) * ∑ y, W y * O y ^ 2 := by
    rw [capacity_P_block_sum_of hT hb]
    refine (sum_le_sum fun y _ => hpoint y).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, mul_assoc (1 / 16 : ℝ)]
    rw [capacity_sum_by_block_of hT hb (fun x => w x * u x ^ 2),
      capacity_sum_by_block_of hT hb (fun x => ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2), hgrad]
  have hu : capacityP ϱ w u ≤ 2 * capacityP ϱ w f + 2 * capacityP ϱ w z := by
    simp only [capacityP, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have he : (u x - u y) ^ 2 ≤ 2 * (f x - f y) ^ 2 + 2 * (z x - z y) ^ 2 := by
      change _ ≤ 2 * (f x - f y) ^ 2 + 2 * ((u x - f x) - (u y - f y)) ^ 2
      nlinarith only [sq_nonneg ((f x - f y) - ((u x - f x) - (u y - f y)))]
    have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (hw x).1 (Real.exp_pos (-ϱ * torusDist x y)).le)
    linarith only [hh]
  have hz : capacityP ϱ w z ≤ B * (z ⬝ᵥ (-laplacian (b * N) *ᵥ z)) := by
    rw [capacity_P_eq]
    simpa only [neg_mulVec, dotProduct_neg] using hlap (b * N) w z hw
  have hmass := coercive_mass_nonneg b z
  have hh : z ⬝ᵥ (-laplacian (b * N) *ᵥ z) ≤ coerciveEnergy b z := by
    rw [coercive_energy_eq]
    exact le_add_of_nonneg_right hmass
  linarith only [hu, hcost, hz, mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * L + 2 * B by positivity)]

end Phi44.Proofs
