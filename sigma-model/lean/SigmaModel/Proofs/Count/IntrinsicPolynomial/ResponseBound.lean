module

public import SigmaModel.Proofs.Drift.FiniteSide.PolyResponse

/-!
# Intrinsic polynomial response bound (L2664–L2666, L6826–L6842, L6944)

Adapted from sigma-model, SigmaModel/Proofs/Drift/FiniteSide/PolyBound.lean.
The averaging set may be
any nonempty subset of the square symmetry codes, including quarter turns.
-/

public section

namespace SigmaModel.CountIntrinsicPolynomial

open Classical DriftFiniteSide

private theorem exp_le_polyWeight {a σ : ℝ} (haσ : a ≤ σ) (r : Site 0 0) :
    Real.exp (a * euclNorm (toLattice r)) ≤ polyWeight σ r := by
  have hn : 0 ≤ euclNorm (toLattice r) := Real.sqrt_nonneg _
  change Real.exp (a * euclNorm (toLattice r)) ≤
    (1 + euclNorm (toLattice r)) ^ 3 * Real.exp (σ * euclNorm (toLattice r))
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haσ hn)).trans
    (le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (by linarith)))

private theorem poly_weighted_tsum {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C γ : ℝ}
    (hcoef : CoefBound a σ C) (k : ℕ) (hk : (k, 1) ∈ polyOrders) (hγ : γ ≤ σ k 1) :
    let f := fun r : Fin 1 → Site 0 0 × Site 0 0 => |a k 1 r| *
      Real.exp (γ * (euclNorm (toLattice (r 0).1) + euclNorm (toLattice (r 0).2)))
    Summable f ∧ ∑' r, f r ≤ C := by
  intro f
  have hnon (r : Fin 1 → Site 0 0 × Site 0 0) : 0 ≤ f r := by dsimp [f]; positivity
  have hb (S : Finset (Fin 1 → Site 0 0 × Site 0 0)) : ∑ r ∈ S, f r ≤ C := by
    refine (Finset.sum_le_sum ?_).trans ((hcoef (k, 1) hk).2 S)
    intro r _
    dsimp [f]
    simp only [Fin.prod_univ_one, Fin.sum_univ_one]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [mul_add, Real.exp_add]
    exact (mul_le_mul (exp_le_polyWeight hγ (r 0).1) (exp_le_polyWeight hγ (r 0).2)
      (Real.exp_nonneg _) (by unfold polyWeight; positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  have hs := summable_of_sum_le hnon hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

private theorem foldedAnchor_response_high {w : ℕ} [NeZero w] (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hm : 1 < p.2)
    (T : Periods (Site w w)) (sym : Finset (Bool × Bool × Bool)) (o : Site w w) :
    angleResponse sqNorm (foldedAnchor T sym a p o) = 0 := by
  rw [foldedAnchor_response T sym sqNorm ha p hp o]
  simp only [foldedMonomial_response_high sqNorm hm, affineSubtraction,
    ite_eq_right (Nat.ne_of_gt hm), mul_zero, tsum_zero, Finset.sum_const_zero, zero_mul, sub_zero]

private theorem foldedAnchor_response_bound {w : ℕ} [NeZero w] (hw : 3 ≤ w)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C γ : ℝ} (hcoef : CoefBound a σ C)
    (hγ : 0 < γ) (k : ℕ) (hk : (k, 1) ∈ polyOrders) (hγσ : γ ≤ σ k 1)
    (sym : Finset (Bool × Bool × Bool)) (hsym : sym.Nonempty) (o : Site w w) :
    |angleResponse sqNorm (foldedAnchor (Periods.square w w) sym a (k, 1) o)| ≤
      (3 / (γ / 2) ^ 2) * C * Real.exp (-(γ * w / 4)) / Fintype.card (Site w w) := by
  let T := Periods.square w w
  let Q : ℝ := Fintype.card (Site w w)
  let E := (3 / (γ / 2) ^ 2) * Real.exp (-(γ * w / 4)) / Q
  let W (r : Fin 1 → Site 0 0 × Site 0 0) := Real.exp
    (γ * (euclNorm (toLattice (r 0).1) + euclNorm (toLattice (r 0).2)))
  let d (r : Fin 1 → Site 0 0 × Site 0 0) := dispInner (r 0).1 (r 0).2
  let q (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :=
    centeredPairing (foldLetters T g r 0).1 (foldLetters T g r 0).2
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast Fintype.card_pos
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨hs, hb⟩ := poly_weighted_tsum hcoef k hk hγσ
  obtain ⟨_, hds⟩ := poly_coef_summable hcoef (k, 1) hk
  simp only [affineSubtraction, ite_true, Fin.sum_univ_one] at hds
  change Summable (fun r => |a k 1 r * d r|) at hds
  have hd (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :
      |(q g r - d r) / Q| ≤ E * W r := by
    have hh := centeredPairing_error (w := w) hγ
      (toLattice (sqMap g (r 0).1)) (toLattice (sqMap g (r 0).2))
    rw [sqMap_preserves_pairing, sqMap_preserves_norm, sqMap_preserves_norm] at hh
    change |q g r - d r| ≤ _ at hh
    rw [abs_div, abs_of_pos hQ]
    refine (div_le_div_of_nonneg_right hh hQ.le).trans_eq ?_
    dsimp [E, W]
    ring
  let f (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :=
    a k 1 r * ((q g r - d r) / Q)
  have hmajor (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :
      |f g r| ≤ (|a k 1 r| * W r) * E := by
    dsimp only [f]
    rw [abs_mul, mul_assoc, mul_comm (W r) E]
    exact mul_le_mul_of_nonneg_left (hd g r) (abs_nonneg _)
  have hf (g : Bool × Bool × Bool) : Summable (fun r => |f g r|) :=
    (hs.mul_right E).of_nonneg_of_le (fun _ => abs_nonneg _) (hmajor g)
  have hsum (g : Bool × Bool × Bool) : |∑' r, f g r| ≤ E * C := by
    have hmono := (hf g).tsum_le_tsum (hmajor g) (hs.mul_right E)
    rw [tsum_mul_right] at hmono
    have habs : |∑' r, f g r| ≤ ∑' r, |f g r| := by
      have hg : Summable (fun r => ‖f g r‖) := by simpa only [Real.norm_eq_abs] using hf g
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg
    exact habs.trans (hmono.trans (by
      rw [mul_comm E C]
      exact mul_le_mul_of_nonneg_right hb hE))
  have hf' (g : Bool × Bool × Bool) :
      (∑' r, f g r) = (∑' r, a k 1 r * (q g r / Q)) - (∑' r, a k 1 r * d r) / Q := by
    have hsplit (r : Fin 1 → Site 0 0 × Site 0 0) :
        a k 1 r * (q g r / Q) = f g r + (a k 1 r * d r) / Q := by dsimp [f]; ring
    simp_rw [hsplit, ((hf g).of_abs).tsum_add (hds.of_abs.div_const Q), tsum_div_const]
    ring
  have hc : (sym.card : ℝ) ≠ 0 := by exact_mod_cast hsym.card_ne_zero
  have he : angleResponse sqNorm (foldedAnchor T sym a (k, 1) o) =
      (1 / (sym.card : ℝ)) * ∑ g ∈ sym, ∑' r, f g r := by
    rw [foldedAnchor_response T sym sqNorm hcoef (k, 1) hk o, foldedUnit_response hw]
    simp only [foldedMonomial_response_one, affineSubtraction, ite_true, Fin.sum_univ_one]
    change (1 / (sym.card : ℝ)) * (∑ g ∈ sym, ∑' r, a k 1 r * (q g r / Q)) -
      (∑' r, a k 1 r * d r) * (1 / Q) = _
    simp_rw [hf', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  change |angleResponse sqNorm (foldedAnchor T sym a (k, 1) o)| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (sym.card : ℝ))]
  calc
    _ ≤ (1 / (sym.card : ℝ)) * ∑ g ∈ sym, E * C :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun g _ => hsum g)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp only [E, Q]
      field_simp

/-- The averaged polynomial Hessian decays exponentially on growing square tori. -/
theorem barePoly_response_bound {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (sym : Finset (Bool × Bool × Bool)) (hsym : sym.Nonempty) (b : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ (n : ℕ)
      (e v : Amb n) (h : IsFrame e v),
      |angleResponse sqNorm (fun θ =>
        barePoly (Periods.square w w) sym a b (fun x => tilt h (θ x)))| ≤
        B * Real.exp (-c * w) := by
  have h1 : (1, 1) ∈ polyOrders := by decide
  have h2 : (2, 1) ∈ polyOrders := by decide
  let γ := min (σ 1 1) (σ 2 1)
  have hγ : 0 < γ := lt_min ((ha (1, 1) h1).1) ((ha (2, 1) h2).1)
  refine ⟨γ / 4, (1 + |b⁻¹|) * ((3 / (γ / 2) ^ 2) * C), by positivity, ?_⟩
  intro w _ hw n e v h
  let T := Periods.square w w
  let S (p : ℕ × ℕ) (θ : Site w w → ℝ) := ∑ o, foldedAnchor T sym a p o θ
  let J (p : ℕ × ℕ) := angleResponse sqNorm (S p)
  have hS (p : ℕ × ℕ) (hp : p ∈ polyOrders) : ContDiffAt ℝ 2 (S p) 0 :=
    ContDiffAt.sum fun o _ => foldedAnchor_smooth T sym ha p hp o
  have hJ (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      J p = ∑ o, angleResponse sqNorm (foldedAnchor T sym a p o) :=
    angleResponse_sum sqNorm Finset.univ fun o _ => foldedAnchor_smooth T sym ha p hp o
  have hz (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hm : 1 < p.2) : J p = 0 := by
    rw [hJ p hp]
    simp only [foldedAnchor_response_high a ha p hp hm, Finset.sum_const_zero]
  let B := (3 / (γ / 2) ^ 2) * C * Real.exp (-(γ * w / 4))
  have hJb (k : ℕ) (hk : (k, 1) ∈ polyOrders) (hkγ : γ ≤ σ k 1) : |J (k, 1)| ≤ B := by
    rw [hJ (k, 1) hk]
    have hQ : (Fintype.card (Site w w) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ =>
      foldedAnchor_response_bound hw ha hγ k hk hkγ sym hsym o).trans_eq (by
        change (∑ _ : Site w w, B / Fintype.card (Site w w)) = B
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp))
  have he : (fun θ : Site w w → ℝ =>
      barePoly T sym a b (fun x => tilt h (θ x))) =
      fun θ => ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * S p θ := by
    funext θ
    simp only [barePoly, S, foldedAnchor, polyTermOn_eq_folded]
  change |angleResponse sqNorm (fun θ =>
    barePoly T sym a b (fun x => tilt h (θ x)))| ≤ _
  rw [he, angleResponse_sum sqNorm polyOrders (fun p hp => contDiffAt_const.mul (hS p hp))]
  have hlin (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      angleResponse sqNorm (fun θ => b ^ ((p.2 : ℤ) - p.1) * S p θ) =
        b ^ ((p.2 : ℤ) - p.1) * J p := angleResponse_scale sqNorm (hS p hp) _
  rw [Finset.sum_congr rfl hlin]
  norm_num [polyOrders, hz (1, 2) (by decide), hz (2, 3) (by decide), hz (2, 2) (by decide)]
  calc
    _ ≤ B + |b⁻¹| * B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (hJb 1 h1 (min_le_left _ _))
        (mul_le_mul_of_nonneg_left (hJb 2 h2 (min_le_right _ _)) (abs_nonneg _))
    _ = _ := by
      dsimp only [B]
      have hexp : -(γ * (w : ℝ) / 4) = -(γ / 4 * (w : ℝ)) := by ring
      rw [hexp, abs_inv]
      ring

end SigmaModel.CountIntrinsicPolynomial
