module

public import Phi44.Proofs.S12.Metric.FinalForm
public import Phi44.Defs.S7.Torus
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# Terminal comparison with shifted curvature

Step 7 of Lemma 12.2, paper lines 4017–4025, combines the
zero-field form bound with the shift estimate and (S1).
-/

open Matrix Real Finset
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Terminal comparison at the same field in both the Hessian and
transported form. The outer constant also suffices inside the root. -/
public theorem metric_terminal_comparison
    {c t L U R S A B g gm : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : 0 ≤ g) (hg' : g ≤ 1) (hgm : gm ≤ R * g)
    (H Q Qzero : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hfloor : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
      (L * gm) • 1) H) (hupper : FormLE H (U • 1))
    (hzero : FormLE Qzero ((1 + A * g) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) +
      B • (-laplacian N)))
    (hshift : ∀ v : TorusField N, v ⬝ᵥ ((Q - Qzero) *ᵥ v) ≤
      S * √(∑ x, v x ^ 2) * √(v ⬝ᵥ (H *ᵥ v) + S * gm * ∑ x, v x ^ 2))
    (v : TorusField N) :
    let a := max (L * R + 1) (S * R)
    let C := max a (S + A + B * c⁻¹ * √(U + a))
    let n := ∑ x, v x ^ 2
    let q := v ⬝ᵥ (H *ᵥ v) + C * g * n
    0 ≤ q ∧ v ⬝ᵥ (Q *ᵥ v) ≤ n + C * √n * √q := by
  intro a C n q
  let ℓ := v ⬝ᵥ (-laplacian N *ᵥ v)
  let q₀ := v ⬝ᵥ (H *ᵥ v) + a * g * n
  have hn : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : v ⬝ᵥ v = n := by simp only [n, dotProduct, sq]
  have hℓ : 0 ≤ ℓ := by
    change 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v)
    rw [convex_laplacian_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := (mul_nonneg hS hR).trans (le_max_right ..)
  have hl := hfloor v
  have hu := hupper v
  have hz := hzero v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hn'] at hl hu hz
  change c * (ℓ + t * n) - L * gm * n ≤ v ⬝ᵥ (H *ᵥ v) at hl
  have hl₀ : (L * gm) * n ≤ (L * R * g) * n := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgm hL) hn
  have hl₁ : (L * R + 1) * g * n ≤ a * g * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hg) hn
  have hq₀ : c * ℓ + g * n ≤ q₀ := by
    dsimp only [q₀]
    linarith only [hl, hl₀, hl₁, mul_nonneg (mul_nonneg hc.le ht) hn]
  have hgn : g * n ≤ q₀ :=
    (le_add_of_nonneg_left (mul_nonneg hc.le hℓ)).trans hq₀
  have hLap : ℓ ≤ c⁻¹ * q₀ := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by
      rw [mul_comm]
      exact (le_add_of_nonneg_right (mul_nonneg hg hn)).trans hq₀)
  have hTop : q₀ ≤ (U + a) * n := by
    dsimp only [q₀]
    linarith only [hu, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' ha) hn]
  have hSmallShift : S * gm * n ≤ a * g * n := by
    refine mul_le_mul_of_nonneg_right ?_ hn
    exact (mul_le_mul_of_nonneg_left hgm hS).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hg)
  have hs := hshift v
  rw [Matrix.sub_mulVec, dotProduct_sub] at hs
  have hs' : v ⬝ᵥ (Q *ᵥ v) - v ⬝ᵥ (Qzero *ᵥ v) ≤ S * √n * √q₀ := by
    exact hs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right hSmallShift _))
      (mul_nonneg hS (sqrt_nonneg _)))
  have hh := metric_finish_nonnegative_level hn hg hg' hgn hA hB (add_nonneg hU ha)
    (inv_nonneg.mpr hc.le) hTop hLap (show v ⬝ᵥ (Qzero *ᵥ v) ≤ n + A * (g * n) + B * ℓ by
      linarith only [hz]) hs'
  have hq : q₀ ≤ q := by
    dsimp only [q₀, q]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hg) hn) _
  have hC : 0 ≤ C := ha.trans (le_max_left ..)
  refine ⟨(mul_nonneg hg hn).trans (hgn.trans hq), hh.trans ?_⟩
  apply add_le_add_right
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _))
    (sqrt_le_sqrt hq) (sqrt_nonneg _) (mul_nonneg hC (sqrt_nonneg _))

end Phi44.Proofs
