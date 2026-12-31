module

public import SigmaModel.Proofs.Bg.Lattice.Green.Inverse

/-!
# Square identities for the torus Green function

Proves `TorusGreenSquares` by the discrete product rule and symmetry of the
Laplacian, as used at L2553–L2558.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SigmaModel.Bg

open TorusGreenLemmas

private theorem green_product_rule {t w : ℕ} [NeZero t] [NeZero w]
    (g : Site t w → ℝ) (x : Site t w) :
    laplacian (fun y => g y ^ 2) x =
      2 * g x * laplacian g x - greenEnergy (reduceSite t w) g x := by
  simp only [laplacian, greenEnergy, Fintype.sum_prod_type, Fintype.sum_bool, reduce_signed,
    ite_true, Bool.false_eq_true, ite_false, ← sub_eq_add_neg, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem laplacian_pairing {t w : ℕ} [NeZero t] [NeZero w]
    (f h : Site t w → ℝ) :
    (∑ x, f x * laplacian h x) = ∑ x, h x * laplacian f x := by
  let D := siteGradient t w
  let A := Dᵀ * D
  have hA : Aᵀ = A := by simp [A, transpose_mul]
  simp_rw [← laplacian_apply]
  change f ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ (A *ᵥ f)
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private theorem sum_delta_mul {T : Type*} [Fintype T] [DecidableEq T] [Zero T]
    (g : T → ℝ) (a : ℝ) :
    (∑ x, ((if x = 0 then 1 else 0) - a) * g x) = g 0 - a * ∑ x, g x := by
  simp [sub_mul, sum_sub_distrib, ite_mul, ← mul_sum]

private theorem pairing_energy {t w : ℕ} [NeZero t] [NeZero w] (g : Site t w → ℝ) (a : ℝ)
    (hg : ∀ x, laplacian g x = (if x = 0 then 1 else 0) - a) :
    (∑ x, g x * greenEnergy (reduceSite t w) g x) =
      g 0 ^ 2 - a * ∑ x, g x ^ 2 := by
  have hpair := laplacian_pairing g (fun x => g x ^ 2)
  have hterm (x : Site t w) :
      g x * laplacian (fun x => g x ^ 2) x =
        2 * (g x ^ 2 * laplacian g x) - g x * greenEnergy (reduceSite t w) g x := by
    rw [green_product_rule]
    ring
  simp only [hterm, sum_sub_distrib, ← mul_sum] at hpair
  have heq : (∑ x, g x * greenEnergy (reduceSite t w) g x) =
      ∑ x, g x ^ 2 * laplacian g x := by linarith only [hpair]
  rw [heq]
  simp_rw [hg, mul_comm (g _ ^ 2)]
  exact sum_delta_mul _ _

private theorem sum_square_delta {T : Type*} [Fintype T] [DecidableEq T] [Zero T]
    (g : T → ℝ) (a : ℝ) :
    (∑ x, (g x * ((if x = 0 then 1 else 0) - a)) ^ 2) =
      (1 - 2 * a) * g 0 ^ 2 + a ^ 2 * ∑ x, g x ^ 2 := by
  have ht (x : T) : (g x * ((if x = 0 then 1 else 0) - a)) ^ 2 =
      (if x = 0 then (1 - 2 * a) * g x ^ 2 else 0) + a ^ 2 * g x ^ 2 := by
    split <;> ring
  simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]

theorem TorusGreenSquares.proof : TorusGreenSquares.Stmt := by
  intro s _ _
  dsimp only
  let g : Site s s → ℝ := torusGreen
  let a : ℝ := ((s : ℝ) ^ 2)⁻¹
  let r : ℝ := (1 - a) / 2
  let E := greenEnergy (reduceSite s s) g
  let δ (x : Site s s) : ℝ := if x = 0 then 1 else 0
  have hstep (u : Fin 2 × Bool) : g (reduceSite s s (signedStep u)) = g 0 - r / 2 := by
    obtain ⟨i, b⟩ := u
    change torusGreen (reduceSite s s (signedStep (i, b))) = _
    rw [reduce_signed]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, green_even] <;>
      simpa only [g, r, a, pow_two, div_div, show (2 : ℝ) * 2 = 4 by norm_num]
        using square_step_value i
  have h0 : E 0 = r ^ 2 := by
    change (∑ u : Fin 2 × Bool, (g (0 + reduceSite s s (signedStep u)) - g 0) ^ 2) = _
    simp only [zero_add, hstep, sub_sub_cancel_left, neg_sq, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hg (x : Site s s) : laplacian g x = δ x - a := by
    simpa only [g, δ, a, pow_two] using laplacian_green x
  have hp (x : Site s s) :
      laplacian (fun y => g y ^ 2) x = 2 * g x * (δ x - a) - E x := by
    rw [green_product_rule, hg]
  have hsum : (∑ x, g x * E x) = g 0 ^ 2 - a * ∑ x, g x ^ 2 := pairing_energy g a hg
  refine ⟨h0, hsum, fun x => ?_, ?_⟩
  · rw [laplacian_apply]
    exact hp x
  change (∑ x : Site s s, (((siteGradient s s)ᵀ * siteGradient s s) *ᵥ
    (fun y => g y ^ 2)) x ^ 2) = _
  simp_rw [laplacian_apply, hp]
  have hsquare (x : Site s s) : (2 * g x * (δ x - a) - E x) ^ 2 =
      4 * (g x * (δ x - a)) ^ 2 - 4 * ((δ x - a) * (g x * E x)) + E x ^ 2 := by ring
  simp only [hsquare, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [show (∑ x, (g x * (δ x - a)) ^ 2) = _ from sum_square_delta g a,
    show (∑ x, (δ x - a) * (g x * E x)) = _ from sum_delta_mul (fun x => g x * E x) a,
    hsum, h0]
  change _ = 4 * (1 - a) * g 0 ^ 2 - 4 * g 0 * r ^ 2 + ∑ x, E x ^ 2
  ring

end SigmaModel.Bg
