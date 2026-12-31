module

public import Phi44.Defs.S7.Admissible
import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.Ref.BlockGeometry

/-!
# Exponential kernels on the fine and coarse tori

The centered block sum in Lemma 8.9, lines 1969–1971 of the paper.
-/

open Finset

namespace Phi44.Proofs.JContract

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Every fine site has one centered block coordinate and one offset. -/
public noncomputable def blockChart (b N : ℕ) [NeZero b] [NeZero N] :
    (TorusSite N × (Fin 4 → Fin b)) ≃ TorusSite (b * N) :=
  Equiv.ofBijective
    (fun p k => (((p.1 k).val * b + (p.2 k).val : ℕ) : ZMod (b * N)) -
      ((b / 2 : ℕ) : ZMod (b * N))) <| by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro p q h
      have hval (a : ZMod N) (j : Fin b) : a.val * b + j.val < b * N := calc
        _ < (a.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        _ ≤ b * N := by rw [Nat.mul_comm b N]; exact Nat.mul_le_mul_right _ a.val_lt
      have hcode (k : Fin 4) :
          (p.1 k).val * b + (p.2 k).val = (q.1 k).val * b + (q.2 k).val := by
        have hv := congrArg ZMod.val (sub_left_injective (congrFun h k))
        rwa [ZMod.val_cast_of_lt (hval (p.1 k) (p.2 k)),
          ZMod.val_cast_of_lt (hval (q.1 k) (q.2 k))] at hv
      apply Prod.ext
      · funext k
        apply ZMod.val_injective
        simpa [Nat.mul_comm _ b, Nat.mul_add_div (NeZero.pos b),
          Nat.div_eq_of_lt (p.2 k).isLt, Nat.div_eq_of_lt (q.2 k).isLt] using
          congrArg (· / b) (hcode k)
      · funext k
        apply Fin.ext
        simpa [Nat.mul_comm _ b, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (p.2 k).isLt, Nat.mod_eq_of_lt (q.2 k).isLt] using
          congrArg (· % b) (hcode k)
    · simp [TorusSite, mul_pow, mul_comm]

omit [NeZero N] in
public theorem distSelf (x : TorusSite N) : torusDist x x = 0 := by
  simp [torusDist, cdist]

public theorem distScaleLower (u v : TorusSite N) :
    (b : ℝ) / 2 * torusDist u v ≤ torusDist (scaleSite b u) (scaleSite b v) := by
  have h := mul_le_mul_of_nonneg_left (torusDist_le_dist1 u v) (Nat.cast_nonneg b)
  rw [← Nat.cast_mul, ← torusDist1_scaleSite] at h
  linarith only [h, torusDist1_le_two_dist (scaleSite b u) (scaleSite b v)]

public theorem distChart (p : TorusSite N × (Fin 4 → Fin b)) :
    torusDist (blockChart b N p) (scaleSite b p.1) ≤ 2 * (b : ℝ) := by
  have hcoord (k : Fin 4) :
      cdist (blockChart b N p k) (scaleSite b p.1 k) ≤ b / 2 := by
    have he : blockChart b N p k - scaleSite b p.1 k =
        ((((p.2 k).val : ℤ) - (b / 2 : ℕ) : ℤ) : ZMod (b * N)) := by
      change ((↑((p.1 k).val * b + (p.2 k).val) : ZMod (b * N)) -
        ↑(b / 2)) - ↑((p.1 k).val * b) = _
      simp only [Int.cast_sub, Int.cast_natCast, Nat.cast_add]
      abel
    rw [cdist_eq_valMinAbs, he]
    refine (ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)).trans ?_
    have hj := (p.2 k).isLt
    omega
  have hs : torusDist1 (blockChart b N p) (scaleSite b p.1) ≤ 4 * (b / 2) := by
    unfold torusDist1
    exact (sum_le_sum (fun k _ => hcoord k)).trans_eq (by simp [mul_comm])
  have hs' : (torusDist1 (blockChart b N p) (scaleSite b p.1) : ℝ) ≤
      4 * ((b / 2 : ℕ) : ℝ) := by exact_mod_cast hs
  have hd : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ b := by
    exact_mod_cast (show 2 * (b / 2) ≤ b by omega)
  linarith only [hs', hd, torusDist_le_dist1 (blockChart b N p) (scaleSite b p.1)]

/-- Transfer a pointwise kernel estimate from a fine center to its coarse block. -/
public theorem chartKernel (p : TorusSite N × (Fin 4 → Fin b)) (y : TorusSite N)
    {s q : ℝ} (hs : 0 ≤ s) (hq : q ≤ s * (b : ℝ) / 2) :
    Real.exp (-s * torusDist (blockChart b N p) (scaleSite b y)) ≤
      Real.exp (2 * s * b) * Real.exp (-q * torusDist p.1 y) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := distScaleLower (b := b) p.1 y
  have h₂ := capacity_dist_triangle (scaleSite b p.1) (blockChart b N p) (scaleSite b y)
  rw [torusDist_comm (scaleSite b p.1) (blockChart b N p)] at h₂
  have h := mul_le_mul_of_nonneg_left
    (h₁.trans (h₂.trans (add_le_add (distChart p) le_rfl))) hs
  have hd : 0 ≤ torusDist p.1 y := Real.sqrt_nonneg _
  have h' := mul_le_mul_of_nonneg_right hq hd
  nlinarith only [h, h']

/-- Exponential row sums for a kernel evaluated at block centers. -/
public theorem coarseMass {c : ℝ} (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (x : TorusSite (b * N)),
      ∑ y : TorusSite N, Real.exp (-(c / b) * torusDist x (scaleSite b y)) ≤ K := by
  obtain ⟨K, hK, hmass⟩ := capacity_exp_mass (show 0 < c / 2 by positivity)
  refine ⟨Real.exp (2 * c) * K, by positivity, ?_⟩
  intro b N _ _ x
  let p := (blockChart b N).symm x
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he : c / (b : ℝ) * b = c := div_mul_cancel₀ _ hb.ne'
  calc
    _ ≤ ∑ y : TorusSite N, Real.exp (2 * c) * Real.exp (-(c / 2) * torusDist p.1 y) := by
      apply sum_le_sum
      intro y _
      have h := chartKernel p y (show 0 ≤ c / (b : ℝ) by positivity)
        (q := c / 2) (by rw [he])
      rwa [Equiv.apply_symm_apply, show 2 * (c / b) * b = 2 * c by rw [mul_assoc, he]] at h
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hmass N p.1) (Real.exp_pos _).le

/-- Exponential column sums at inverse block scale. -/
public theorem fineMass {c : ℝ} (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (y : TorusSite N),
      ∑ x : TorusSite (b * N), Real.exp (-(c / b) * torusDist x (scaleSite b y)) ≤
        K * (b : ℝ) ^ 4 := by
  obtain ⟨K, hK, hmass⟩ := capacity_exp_mass (show 0 < c / 2 by positivity)
  refine ⟨Real.exp (2 * c) * K, by positivity, ?_⟩
  intro b N _ _ y
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he : c / (b : ℝ) * b = c := div_mul_cancel₀ _ hb.ne'
  rw [← (blockChart b N).sum_comp]
  calc
    _ ≤ ∑ p : TorusSite N × (Fin 4 → Fin b), Real.exp (2 * c) *
        Real.exp (-(c / 2) * torusDist p.1 y) := by
      apply sum_le_sum
      intro p _
      have h := chartKernel p y (show 0 ≤ c / (b : ℝ) by positivity)
        (q := c / 2) (by rw [he])
      rwa [show 2 * (c / b) * b = 2 * c by rw [mul_assoc, he]] at h
    _ = (Real.exp (2 * c) * ∑ z : TorusSite N, Real.exp (-(c / 2) * torusDist y z)) *
        (b : ℝ) ^ 4 := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, torusDist_comm _ y]
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by gcongr; exact hmass N y

end Phi44.Proofs.JContract
