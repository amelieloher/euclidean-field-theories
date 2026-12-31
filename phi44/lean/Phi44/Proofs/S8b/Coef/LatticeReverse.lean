module

public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reversing the lattice covariance step

The two compositions in the covariance can be reordered because the
conditional means are absolutely summable and the covariance is bounded.
This gives the short-line expression in paper line 2130 on the lattice.
-/

namespace Phi44.Proofs

private theorem coef_compose_abs (F : Site → ℝ) (J : Site → Site → ℝ)
    (hF : Summable F) {A : ℝ}
    (hJ : ∀ u, Summable (fun p => |J u p|) ∧ ∑' p, |J u p| ≤ A) :
    Summable (fun up : Site × Site => |F up.1 * J up.1 up.2|) := by
  refine (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr ⟨?_, ?_⟩
  · intro u
    simpa only [abs_mul] using ((hJ u).1.mul_left |F u|)
  · simp_rw [abs_mul, tsum_mul_left]
    exact (hF.abs.mul_right A).of_nonneg_of_le
      (fun u => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
      (fun u => mul_le_mul_of_nonneg_left (hJ u).2 (abs_nonneg _))

private theorem coef_lattice_reverse_fubini (F G F' G' : Site → ℝ)
    (J C A : Site → Site → ℝ) (hF : Summable F) (hG : Summable G)
    {B D : ℝ}
    (hJ : ∀ u, Summable (fun p => |J u p|) ∧ ∑' p, |J u p| ≤ B)
    (hC : ∀ p q, |C p q| ≤ D)
    (hF' : ∀ p, HasSum (fun u => F u * J u p) (F' p))
    (hG' : ∀ q, HasSum (fun v => G v * J v q) (G' q))
    (hA : ∀ u v, HasSum (fun pq : Site × Site => J u pq.1 * C pq.1 pq.2 * J v pq.2) (A u v)) :
    HasSum (fun uv : Site × Site => F uv.1 * A uv.1 uv.2 * G uv.2)
      (∑' pq : Site × Site, F' pq.1 * C pq.1 pq.2 * G' pq.2) := by
  let f (z : (Site × Site) × (Site × Site)) :=
    (F z.1.1 * J z.1.1 z.2.1) * C z.2.1 z.2.2 * (G z.1.2 * J z.1.2 z.2.2)
  let e : (Site × Site) × (Site × Site) ≃ (Site × Site) × (Site × Site) :=
    Equiv.prodProdProdComm _ _ _ _
  have hsF := coef_compose_abs F J hF hJ
  have hsG := coef_compose_abs G J hG hJ
  have hs : Summable (f ∘ e) := by
    have H := (hsF.mul_of_nonneg hsG (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left D
    refine H.of_norm_bounded fun z => ?_
    change ‖(F z.1.1 * J z.1.1 z.1.2) * C z.1.2 z.2.2 * (G z.2.1 * J z.2.1 z.2.2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  have hf := e.summable_iff.mp hs
  have hleft (uv : Site × Site) :
      ∑' pq : Site × Site, f (uv, pq) = F uv.1 * A uv.1 uv.2 * G uv.2 := by
    have H := ((hA uv.1 uv.2).mul_left (F uv.1)).mul_right (G uv.2)
    refine (H.congr_fun (fun pq => ?_)).tsum_eq
    dsimp only [f]
    ring
  let e' : (Site × Site) × (Site × Site) ≃ (Site × Site) × (Site × Site) := Equiv.prodComm _ _
  have hf' : Summable (f ∘ e') := e'.summable_iff.mpr hf
  have hright (pq : Site × Site) :
      ∑' uv : Site × Site, f (uv, pq) = F' pq.1 * C pq.1 pq.2 * G' pq.2 := by
    have hh := (hF' pq.1).mul (hG' pq.2)
      (((hF' pq.1).summable.abs.mul_of_nonneg (hG' pq.2).summable.abs
        (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded
        fun uv => by rw [Real.norm_eq_abs, abs_mul])
    have H := (hh.mul_left (C pq.1 pq.2)).congr_fun (g := fun uv => f (uv, pq)) fun uv => by
      dsimp only [f]
      ring
    exact H.tsum_eq.trans (by ring)
  have hleftS : Summable (fun uv : Site × Site => F uv.1 * A uv.1 uv.2 * G uv.2) :=
    hf.prod.congr hleft
  refine hleftS.hasSum_iff.mpr ?_
  simp_rw [← hleft, ← hright]
  change (∑' uv : Site × Site, ∑' pq : Site × Site, f (uv, pq)) =
    ∑' pq : Site × Site, ∑' uv : Site × Site, (f ∘ e') (pq, uv)
  rw [← hf.tsum_prod, ← hf'.tsum_prod]
  exact (e'.tsum_eq f).symm

private theorem coef_covKernelZ4_neg (b m : ℕ) [NeZero b] (ν t : ℝ) (x : Site) :
    refCovKernelZ4 b m ν t (-x) = refCovKernelZ4 b m ν t x := by
  unfold refCovKernelZ4
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Real.cos_neg]

/-- The level-zero lattice covariance is symmetric in its fine arguments. -/
public theorem coef_levelZeroCovZ4_symm (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x y : Site) :
    levelZeroCovZ4 b m ν t x y = levelZeroCovZ4 b m ν t y x := by
  unfold levelZeroCovZ4
  conv_rhs => rw [← (Equiv.prodComm Site Site).tsum_eq]
  apply tsum_congr
  intro uv
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  conv_rhs => rw [← neg_sub uv.2 uv.1, coef_covKernelZ4_neg]
  ring

/-- Symmetry of every lattice covariance decrease. -/
public theorem coef_stepDecreaseZ4_symm (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (k : ℕ) (x y : Site) :
    stepDecreaseZ4 b m ν t k x y = stepDecreaseZ4 b m ν t k y x := by
  unfold stepDecreaseZ4
  rw [coef_levelZeroCovZ4_symm b m ν t x y,
    coef_levelZeroCovZ4_symm b (m + 1) ν ((b : ℝ) ^ 2 * t) x y]

/-- At every mass in the step domain, the covariance decrease on the
lattice is obtained by sandwiching the conditioned covariance. -/
public theorem coef_stepDecreaseZ4_one
    (hr : ReferenceChain.onZ4.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) (ν : ℝ)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (t : ℝ) (ht : t ∈ Set.Icc 0 ((b : ℝ) ^ 2)⁻¹)
    (x y : Site) :
    HasSum (fun uv : Site × Site => condMeanZ4 b 0 m ν t x uv.1 *
      refGammaZ4 b m ν t uv.1 uv.2 * condMeanZ4 b 0 m ν t y uv.2)
      (stepDecreaseZ4 b m ν t 1 x y) := by
  obtain ⟨_, _, B, hB, hg⟩ := hg
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht₀ : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  let t' := (b : ℝ) ^ 2 * t
  have ht' : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (sq_nonneg _) ht.1, by
    dsimp only [t']
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq
      (mul_inv_cancel₀ (pow_ne_zero _ hb₀.ne'))⟩
  let F := condMeanZ4 b 0 m ν t x
  let G := condMeanZ4 b 0 m ν t y
  let F' := condMeanZ4 b 0 (m + 1) ν t' x
  let G' := condMeanZ4 b 0 (m + 1) ν t' y
  let J := refJZ4 b m ν t
  let C (u v : Site) := refCovKernelZ4 b (m + 1) ν t' (v - u)
  let A (u v : Site) := refCovKernelZ4 b m ν t (v - u)
  let Γ := refGammaZ4 b m ν t
  have hF : Summable F := ((hg b hb ho m ν hν t ht₀).2.2.2.2.2.2.2.2.1 x).summable
  have hG : Summable G := ((hg b hb ho m ν hν t ht₀).2.2.2.2.2.2.2.2.1 y).summable
  have hJ (u : Site) : Summable (fun p => |J u p|) ∧ ∑' p, |J u p| ≤ B / b := by
    have hh := (hg b hb ho (m + 1) ν hν t' ht').2.2.2.2.2.2.2.2.2.2 (by omega) u
    have htE : t' / (b : ℝ) ^ 2 = t := by dsimp only [t']; rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hb₀.ne')]
    simpa only [Nat.add_sub_cancel, htE, J] using hh
  have hC (u v : Site) : |C u v| ≤ B :=
    ((hg b hb ho (m + 1) ν hν t' ht').2.2.2.2.2.2.2.1 (v - u)).trans
      (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  have hA (u v : Site) : |A u v| ≤ B :=
    ((hg b hb ho m ν hν t ht₀).2.2.2.2.2.2.2.1 (v - u)).trans
      (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  have hrev := hr b hb ho m ν hν t ht
  have hlink (u v : Site) : HasSum (fun pq : Site × Site => J u pq.1 * C pq.1 pq.2 * J v pq.2)
      (A u v - Γ u v) := by
    have hneg (p q : Site) : refCovKernelZ4 b (m + 1) ν t' (p - q) =
        refCovKernelZ4 b (m + 1) ν t' (q - p) := by rw [← neg_sub q p, coef_covKernelZ4_neg]
    have hneg' : refCovKernelZ4 b m ν t (u - v) = refCovKernelZ4 b m ν t (v - u) := by
      rw [← neg_sub v u, coef_covKernelZ4_neg]
    simpa only [hneg, hneg', C, A, Γ, J] using hrev.2.2.2 u v
  have hnext := coef_lattice_reverse_fubini F G F' G' J C (fun u v => A u v - Γ u v)
    hF hG hJ hC
    (hrev.2.2.1 0 (Nat.zero_le _) x) (hrev.2.2.1 0 (Nat.zero_le _) y) hlink
  let f (uv : Site × Site) := F uv.1 * A uv.1 uv.2 * G uv.2
  have hf : Summable f := by
    have H := (hF.abs.mul_of_nonneg hG.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left B
    refine H.of_norm_bounded fun uv => ?_
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA _ _) (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  have h := (hf.hasSum.sub hnext).congr_fun
    (g := fun uv => F uv.1 * Γ uv.1 uv.2 * G uv.2) fun uv => by
    dsimp only [f]
    ring
  simpa only [stepDecreaseZ4, pow_one, levelZeroCovZ4, f, F, G, F', G', A, C, Γ, t'] using h

end Phi44.Proofs
