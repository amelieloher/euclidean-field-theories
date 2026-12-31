module

public import Phi44.Proofs.S7.Capacity.DenseBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice of the cell diameter and slope threshold

Paper lines 1151–1152. Fix the slab width using the curvature ratio,
then choose the cell size and finally the fine block size.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Exponential decay controls the tail in the choice of cell size. -/
private theorem capacity_exp_neg_le_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))

/-- The dense-block bound with any desired coefficient of the
oscillation error, at a uniform threshold on the block side. -/
public theorem capacity_dense_parameters_of (hP : NeumannPoincare.box.Stmt) {r : ℝ} (hr : 0 < r)
    {F G κ ε : ℝ} (hF : 0 < F) (hG : 0 < G) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ (L : ℝ) (R bmin : ℕ), 0 < L ∧ 0 < R ∧ 10 * R ≤ bmin ∧
    ∀ {b N : ℕ} [NeZero b] [NeZero N] (_hb : Odd b) (_hbig : bmin ≤ b)
      (y : TorusSite N) (w u f : TorusField (b * N)) (_hw : IsWeight w)
      (O : ℝ) (_hO : 0 ≤ O)
      (_hpair : ∀ x, inBlock b y x → ∀ x',
        |f x' - f x| ≤ torusDist x x' * Real.exp ((r / 8) * torusDist x x') * (G / (b : ℝ) ^ 2 * O))
      (_haff : ∀ p : Fin 4 → ℕ, (∀ i, p i < b) → ∀ v : Site,
        capacityOffsetSize v ≤ 10 * (R : ℝ) → ∀ k : Fin 4,
        let H (z : Site) := f (capacityOffsetSite b y (capacityChartOffset b p + z))
        |H (v + Pi.single k 1) - H v - (H (Pi.single k 1) - H 0)| ≤
          (F * O / ((b : ℝ) ^ 2 * Real.sqrt b)) * Real.sqrt (capacityOffsetSize v)),
      let z := u - f
      capacityBlockP r w f y ≤
        κ / 4 * (∑ x ∈ univ.filter (inBlock b y), w x * u x ^ 2) +
        L * (∑ x ∈ univ.filter (inBlock b y), ∑ k : Fin 4, (z (x + unitSite k) - z x) ^ 2) +
        ε * O ^ 2 := by
  obtain ⟨B, hB, D, hD, hdense⟩ := capacity_dense_block_of hP hr
  let d := Real.sqrt (12 * B / κ)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hdq : 3 * B / d ^ 2 = κ / 4 := by
    rw [show d ^ 2 = 12 * B / κ from Real.sq_sqrt (by positivity)]
    field_simp [hB.ne', hκ.ne']; ring
  let H := (D * (4 * d + 1) + B * (r / 4)⁻¹) * G ^ 2
  have hH : 0 < H := by dsimp only [H]; positivity
  obtain ⟨R, hR⟩ := exists_nat_ge (2 * H / ε)
  have hR₀ : 0 < R := Nat.cast_pos.mp ((show 0 < 2 * H / ε by positivity).trans_le hR)
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR₀
  let J := (κ / 4 + B) * F ^ 2 * (10 * (R : ℝ)) ^ 3
  have hJ : 0 < J := by dsimp only [J]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * J / ε)
  refine ⟨κ / 4 * (2 * (R : ℝ) ^ 2), R, max (10 * R) n,
    by positivity, hR₀, le_max_left _ _, ?_⟩
  intro b N _ _ hb hbig y w u f hw O hO hpair haff z
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hRb : R ≤ b := by
    have := (le_max_left (10 * R) n).trans hbig
    omega
  have hbn := hn.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hbig))
  let A := F * O / ((b : ℝ) ^ 2 * Real.sqrt b)
  let g := G / (b : ℝ) ^ 2 * O
  let E := A * (10 * (R : ℝ)) * Real.sqrt (10 * (R : ℝ))
  have hh := hdense hb hR₀ hRb y w u f hw hd (show 0 ≤ A by dsimp only [A]; positivity) hpair haff
  rw [hdq] at hh
  refine hh.trans (add_le_add_right ?_ _)
  change ((κ / 4 + B) * E ^ 2 + (D * (4 * d + 1) / R +
    B * Real.exp (-(r / 4) * R)) * g ^ 2) * (b : ℝ) ^ 4 ≤ ε * O ^ 2
  have hE : (κ / 4 + B) * E ^ 2 * (b : ℝ) ^ 4 = J / b * O ^ 2 := by
    dsimp only [E, A, J]
    rw [mul_pow, mul_pow, div_pow, mul_pow ((b : ℝ) ^ 2), Real.sq_sqrt hb₀.le,
      Real.sq_sqrt (by positivity : 0 ≤ 10 * (R : ℝ))]
    field_simp [hb₀.ne']
  have hg : g ^ 2 * (b : ℝ) ^ 4 = G ^ 2 * O ^ 2 := by
    dsimp only [g]
    field_simp [hb₀.ne']
  have htail := capacity_exp_neg_le_inv (show 0 < r / 4 * (R : ℝ) by positivity)
  rw [← neg_mul, mul_inv] at htail
  have hH' : (D * (4 * d + 1) / R + B * Real.exp (-(r / 4) * R)) * G ^ 2 ≤ H / R := by
    refine (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left htail hB.le) _) (sq_nonneg _)).trans_eq ?_
    dsimp only [H]
    ring
  have hRlim : H / R ≤ ε / 2 := by
    have := (div_le_iff₀ hε).mp hR
    apply (div_le_iff₀ hR').mpr
    linarith only [this]
  have hblim : J / b ≤ ε / 2 := by
    have := (div_le_iff₀ hε).mp hbn
    apply (div_le_iff₀ hb₀).mpr
    linarith only [this]
  rw [add_mul, mul_assoc (D * (4 * d + 1) / R + _), hE, hg, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hblim, hH'.trans hRlim]) (sq_nonneg _)

end Phi44.Proofs
