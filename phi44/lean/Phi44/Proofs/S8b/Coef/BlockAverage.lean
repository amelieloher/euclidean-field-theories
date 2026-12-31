module

public import Phi44.Defs.S8a.StepObjectsZ4
public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.S8b.Coef.MomentSums
import Phi44.Proofs.S8b.Coef.Telescoping
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block averages of lattice kernels in Proposition 8.12

A block average may be taken over any integer multiple of a period. The level-zero
kernel at level `j` is jointly periodic with side `b^j`.
-/

namespace Phi44.Proofs

private def blockSite {L : ℕ} (a : Fin 4 → Fin L) : Site := fun i => (a i : ℕ)

private theorem coef_condMeanZ4_translate (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (x u z : Site) :
    condMeanZ4 b 0 m ν t (x + (↑(b ^ m) : ℤ) • z) (u + z) =
      condMeanZ4 b 0 m ν t x u := by
  unfold condMeanZ4
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  apply Finset.sum_congr rfl
  intro k hk
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Nat.sub_zero]
  ring

/-- Translating the two sites by a common multiple of the level's block side leaves
the level-zero covariance invariant. -/
public theorem coef_levelZeroCovZ4_translate (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (x y z : Site) :
    levelZeroCovZ4 b m ν t (x + (↑(b ^ m) : ℤ) • z) (y + (↑(b ^ m) : ℤ) • z) =
      levelZeroCovZ4 b m ν t x y := by
  unfold levelZeroCovZ4
  let e : Site × Site ≃ Site × Site := Equiv.prodCongr (Equiv.addRight z) (Equiv.addRight z)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro uv
  change condMeanZ4 b 0 m ν t (x + (↑(b ^ m) : ℤ) • z) (uv.1 + z) *
    refCovKernelZ4 b m ν t (uv.2 + z - (uv.1 + z)) *
    condMeanZ4 b 0 m ν t (y + (↑(b ^ m) : ℤ) • z) (uv.2 + z) = _
  rw [add_sub_add_right_eq_sub, coef_condMeanZ4_translate, coef_condMeanZ4_translate]

/-- Multiplying the side of a block by an integer factor preserves its average for a
periodic function. This justifies using a common period at paper line 2170. -/
public theorem coef_blockAverage_mul_period {L R : ℕ} (hL : 0 < L) (hR : 0 < R)
    (f : Site → ℝ) (hf : ∀ x z, f (x + (L : ℤ) • z) = f x) :
    (↑(R * L) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (R * L), f (fun i => (a i : ℕ))) =
      (L : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin L, f (fun i => (a i : ℕ))) := by
  let e : ((Fin 4 → Fin R) × (Fin 4 → Fin L)) ≃ (Fin 4 → Fin (R * L)) :=
    { toFun := fun p i => finProdFinEquiv (p.1 i, p.2 i)
      invFun := fun a => (fun i => (finProdFinEquiv.symm (a i)).1, fun i => (finProdFinEquiv.symm (a i)).2)
      left_inv := fun p => Prod.ext (funext fun i => by simp) (funext fun i => by simp)
      right_inv := fun a => funext fun i => by
        change finProdFinEquiv (finProdFinEquiv.symm (a i)) = a i
        exact finProdFinEquiv.apply_symm_apply _ }
  change (↑(R * L) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (R * L), f (blockSite a)) =
    (L : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin L, f (blockSite a))
  rw [← Fintype.sum_equiv e (fun p => f (blockSite (e p))) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hterm (u : Fin 4 → Fin R) (v : Fin 4 → Fin L) :
      blockSite (e (u, v)) = blockSite v + (L : ℤ) • blockSite u := by
    funext j
    simp [e, blockSite, finProdFinEquiv, mul_comm]
  simp only [hterm, hf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Nat.cast_pow, Nat.cast_mul]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  field_simp

private theorem coef_stepDecreaseZ4_translate (b : ℕ) [NeZero b] (m : ℕ) (ν : ℝ)
    (k : ℕ) (x y z : Site) :
    stepDecreaseZ4 b m ν 0 k (x + (↑(b ^ (m + 1)) : ℤ) • z) (y + (↑(b ^ (m + 1)) : ℤ) • z) =
      stepDecreaseZ4 b m ν 0 k x y := by
  simp only [stepDecreaseZ4, mul_zero, coef_levelZeroCovZ4_translate]
  rw [show (↑(b ^ (m + 1)) : ℤ) • z = (↑(b ^ m) : ℤ) • ((b : ℤ) • z) by
    rw [pow_succ b m, Nat.cast_mul, mul_smul], coef_levelZeroCovZ4_translate]

/-- At mass zero, the weighted row sum is periodic in the first site with the block
side of level `m + 1`. -/
public theorem coef_stepMoment_periodic (b : ℕ) [NeZero b] (m : ℕ) (ν : ℝ)
    (k p : ℕ) (x u : Site) :
    (∑' z : Site, (z 0 : ℝ) ^ p * stepDecreaseZ4 b m ν 0 k
      (x + (↑(b ^ (m + 1)) : ℤ) • u) (x + (↑(b ^ (m + 1)) : ℤ) • u + z)) =
      ∑' z : Site, (z 0 : ℝ) ^ p * stepDecreaseZ4 b m ν 0 k x (x + z) := by
  refine tsum_congr fun z => ?_
  rw [add_right_comm, coef_stepDecreaseZ4_translate]

/-- The sum of the step moments over levels equals the moment of the difference of
endpoint covariance powers. Both sides use a block of the final level. This is the
summation in paper line 2172, in the displacement variable. -/
public theorem coef_averaged_telescope (h : StepKernels.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    (m n : ℕ) (hmn : m ≤ n) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (p : ℕ) :
    (∑ j ∈ Finset.Ico m n,
      (↑(b ^ (j + 1)) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ (j + 1)),
        let x : Site := fun i => (a i : ℕ)
        ∑' z : Site, (z 0 : ℝ) ^ p * stepDecreaseZ4 b j ν 0 k x (x + z))) =
      (↑(b ^ n) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ n),
        let x : Site := fun i => (a i : ℕ)
        ∑' z : Site, (z 0 : ℝ) ^ p *
          (levelZeroCovZ4 b m ν 0 x (x + z) ^ k - levelZeroCovZ4 b n ν 0 x (x + z) ^ k)) := by
  let f (j : ℕ) (x : Site) (z : Site) := (z 0 : ℝ) ^ p * stepDecreaseZ4 b j ν 0 k x (x + z)
  have changeBlock (j : ℕ) (hj : j < n) :
      (↑(b ^ (j + 1)) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ (j + 1)), ∑' z, f j (blockSite a) z) =
        (↑(b ^ n) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ n), ∑' z, f j (blockSite a) z) := by
    have hpow : b ^ (n - (j + 1)) * b ^ (j + 1) = b ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have h' := coef_blockAverage_mul_period (pow_pos hb0 (j + 1)) (pow_pos hb0 (n - (j + 1)))
      (fun x => ∑' z, f j x z) (fun x u => coef_stepMoment_periodic b j ν k p x u)
    exact (hpow ▸ h').symm
  change (∑ j ∈ Finset.Ico m n,
    (↑(b ^ (j + 1)) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ (j + 1)), ∑' z, f j (blockSite a) z)) = _
  calc
    _ = ∑ j ∈ Finset.Ico m n,
        (↑(b ^ n) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ n), ∑' z, f j (blockSite a) z) :=
      Finset.sum_congr rfl fun j hj => changeBlock j (Finset.mem_Ico.1 hj).2
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Summable.tsum_finsetSum]
      · apply tsum_congr
        intro z
        dsimp only [f]
        rw [← Finset.mul_sum, coef_sum_stepDecreaseZ4 b ν m n k hmn]
        rfl
      · intro j hj
        exact coef_summable_stepDecreaseZ4 h b hb hodd j ν hν k hk (blockSite a) p

end Phi44.Proofs
