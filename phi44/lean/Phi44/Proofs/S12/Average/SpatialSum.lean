module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.OneLink.Tile
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Phi44.Proofs.S12.OneLink.Kernel
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A uniform spatial sum on the observation grid

The inverse eighth-power sum at the start of Step 7, paper line 4290,
is bounded by a product of four one-dimensional inverse-square sums.
-/

open Filter MeasureTheory Finset

namespace Phi44.Proofs.Average

private noncomputable def axisMass : ℝ := 2 * ∑' n : ℕ, (1 + (n : ℝ))⁻¹ ^ 2

private theorem sum_axis {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ y : ZMod N, (1 + (cdist x y : ℝ))⁻¹ ^ 2 ≤ axisMass := by
  let lift : ZMod N → ℕ × Bool := fun y =>
    ((x - y).valMinAbs.natAbs, decide (0 ≤ (x - y).valMinAbs))
  have hlift : Function.Injective lift := by
    intro y z h
    have habs : (x - y).valMinAbs.natAbs = (x - z).valMinAbs.natAbs := congrArg Prod.fst h
    have hsign : decide (0 ≤ (x - y).valMinAbs) = decide (0 ≤ (x - z).valMinAbs) := congrArg Prod.snd h
    have hval : (x - y).valMinAbs = (x - z).valMinAbs := by
      by_cases hy : 0 ≤ (x - y).valMinAbs
      · have hz : 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
      · have hz : ¬ 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
    exact sub_right_inj.mp (ZMod.injective_valMinAbs hval)
  let f (n : ℕ) := (1 + (n : ℝ))⁻¹ ^ 2
  have hf : Summable f := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
      (i := Nat.succ) Nat.succ_injective
    change Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) at h
    simpa only [f, Nat.cast_add, Nat.cast_one, one_div, inv_pow, add_comm] using h
  classical
  calc
    _ = ∑ z ∈ univ.image lift, f z.1 := by
      rw [sum_image (fun _ _ _ _ h => hlift h)]
      simp only [f, lift, cdist_eq_valMinAbs]
    _ ≤ ∑ z ∈ (univ.image lift).image Prod.fst ×ˢ univ, f z.1 :=
      sum_le_sum_of_subset_of_nonneg
        (fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩) (fun _ _ _ => sq_nonneg _)
    _ = 2 * ∑ n ∈ (univ.image lift).image Prod.fst, f n := by
      rw [sum_product]
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, ← mul_sum]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (by norm_num)

private theorem inverse_eighth_sum {N : ℕ} [NeZero N] (x : TorusSite N) :
    ∑ y : TorusSite N, (1 + torusDist x y)⁻¹ ^ 8 ≤ axisMass ^ 4 := by
  let f (i : Fin 4) (y : ZMod N) := (1 + (cdist (x i) y : ℝ))⁻¹ ^ 2
  have hpoint (y : TorusSite N) (i : Fin 4) : (cdist (x i) (y i) : ℝ) ≤ torusDist x y := by
    unfold torusDist
    apply (Real.le_sqrt (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
    exact single_le_sum (f := fun k : Fin 4 => ((cdist (x k) (y k) : ℕ) : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  have hpos (y : TorusSite N) : 0 < 1 + torusDist x y := by
    unfold torusDist
    positivity
  calc
    _ ≤ ∑ y : TorusSite N, ∏ i : Fin 4, f i (y i) := by
      refine sum_le_sum fun y _ => ?_
      rw [show (1 + torusDist x y)⁻¹ ^ 8 = ∏ _ : Fin 4, (1 + torusDist x y)⁻¹ ^ 2 by simp; ring]
      refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos y).le)
        (inv_anti₀ (by positivity) (add_le_add_right (hpoint y i) 1)) 2
    _ = ∏ i : Fin 4, ∑ y : ZMod N, f i y := by
      rw [← sum_prod_piFinset, Fintype.piFinset_univ]
    _ ≤ _ := by
      have hh := Finset.prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin 4))) =>
        sum_nonneg fun y _ => sq_nonneg ((1 + (cdist (x i) y : ℝ))⁻¹))
        (fun i _ => sum_axis (x i))
      simpa only [f, prod_const, card_univ, Fintype.card_fin] using hh

/-- The spatial sum over coarse sites is bounded independently of both
the size of the torus and the spacing of the observation grid. -/
public theorem coarse_inverse_eighth_sum :
    ∃ B > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N] (x : TorusSite (s * N)),
      ∑ u : TorusSite N, (1 + torusDist x (scaleSite s u) / s)⁻¹ ^ 8 ≤ B := by
  refine ⟨1 + 3 ^ 8 * axisMass ^ 4, by positivity, ?_⟩
  intro s N _ _ x
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  obtain ⟨x₀, hx⟩ := oneLink_exists_near x
  have hpoint (u : TorusSite N) :
      1 + torusDist x₀ u ≤ 3 * (1 + torusDist x (scaleSite s u) / s) := by
    have hh := coercive_dist_triangle (scaleSite s x₀) x (scaleSite s u)
    rw [oneLink_dist_scale, coercive_dist_comm (scaleSite s x₀) x] at hh
    have hb := (le_div_iff₀ hs).mpr (show torusDist x₀ u * s ≤
        2 * s + torusDist x (scaleSite s u) by nlinarith only [hh, hx])
    rw [add_div, mul_div_cancel_right₀ _ hs.ne'] at hb
    have hp : 0 ≤ torusDist x (scaleSite s u) / s := div_nonneg (Real.sqrt_nonneg _) hs.le
    linarith only [hb, hp]
  calc
    _ ≤ ∑ u : TorusSite N, 3 ^ 8 * (1 + torusDist x₀ u)⁻¹ ^ 8 := by
      refine sum_le_sum fun u _ => ?_
      rw [← mul_pow]
      have hp : 0 < 1 + torusDist x (scaleSite s u) / s :=
        lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) hs.le))
      refine pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ?_ 8
      have hq : 0 < 1 + torusDist x₀ u := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp hq]
      linarith only [hpoint u]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (inverse_eighth_sum x₀) (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)

end Phi44.Proofs.Average
