module

public import SigmaModel.Defs.Spin.Action
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Kernel truncation for `SpinRoughAction`

L3267 and L3271. The restored diagonal accounts for exactly one copy of the omitted mass.
-/

public section

namespace SigmaModel.SpinRough

theorem mem_actionSites {σ : ℝ} {z : Lattice} :
    z ∈ spinActionSites σ ↔ euclNorm z ≤ σ ^ 5 := by
  refine Finset.mem_filter.trans ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
    zero_add]
  intro j
  have h := (ObsTorus.coord_abs_le z j).trans
    (hz.trans (Nat.le_ceil (σ ^ 5)))
  exact_mod_cast abs_le.mp h

private theorem form_mass {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    (∑' z, κ z) = 0 := by
  have h := hκ.elliptic (fun _ => 0) (by simp [Real.pi_nonneg])
  have h' : 0 ≤ (∑' z, κ z) ∧ (∑' z, κ z) ≤ 0 := by
    simpa [latticeSymbol, formSymbol] using h
  exact h'.2.antisymm h'.1

theorem form_weight {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Summable (fun z => Real.exp (F.rate * euclNorm z) * |κ z|) ∧
      (∑' z, Real.exp (F.rate * euclNorm z) * |κ z|) ≤ F.upper := by
  have hn z : 0 ≤ Real.exp (F.rate * euclNorm z) * |κ z| := by positivity
  have hs := summable_of_sum_le hn hκ.decay
  exact ⟨hs, hs.tsum_le_of_sum_le hκ.decay⟩

theorem truncated_kernel_tail {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun z => |κ z - spinActionKernel σ κ z|) ∧
    (∑' z, |κ z - spinActionKernel σ κ z|) ≤
      2 * F.upper * Real.exp (-F.rate * σ ^ 5) := by
  classical
  let S := spinActionSites σ
  obtain ⟨hs, hsum⟩ := form_weight hκ
  let W := fun z => Real.exp (F.rate * euclNorm z) * |κ z|
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ
  have hS : (0 : Lattice) ∈ S := mem_actionSites.mpr (by simpa [euclNorm] using pow_nonneg hσ₀ 5)
  have hκabs : Summable (fun z => |κ z|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z =>
      le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))) hs
  let tail := fun z => if z ∈ S then 0 else κ z
  have htail : Summable tail := by
    apply Summable.of_norm_bounded hκabs
    intro z
    dsimp [tail]
    split <;> simp [abs_nonneg]
  have htail_abs : Summable (fun z => |tail z|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) hκabs
    dsimp [tail]
    split <;> simp [abs_nonneg]
  have hsplit : κ = (fun z => if z ∈ S then κ z else 0) + tail := by
    funext z
    by_cases hz : z ∈ S <;> simp [tail, hz]
  have hfin : Summable (fun z => if z ∈ S then κ z else 0) :=
    summable_of_ne_finset_zero (s := S) (fun z hz => by simp [hz])
  have hztsum : -(∑ z ∈ S, κ z) = ∑' z, tail z := by
    have h := form_mass hκ
    nth_rw 1 [hsplit] at h
    simp only [Pi.add_apply] at h
    rw [hfin.tsum_add htail, tsum_eq_sum (s := S) (fun z hz => by simp [hz]),
      Finset.sum_congr rfl (fun z hz => ite_eq_left hz)] at h
    linarith
  have hd : ∀ z, κ z - spinActionKernel σ κ z =
      (if z = 0 then -(∑' v, tail v) else tail z) := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [spinActionKernel, ite_true, sub_neg_eq_add]
      rw [← hztsum, neg_neg, ← Finset.sum_erase_add _ _ hS]
      ring
    · have hS' : spinActionSites σ = S := rfl
      by_cases hsz : z ∈ S <;> simp [spinActionKernel, hz, tail, hS', hsz]
  have he : (fun z => |κ z - spinActionKernel σ κ z|) =
      (fun z => if z = 0 then |∑' v, tail v| else 0) + (fun z => |tail z|) := by
    funext z
    by_cases hz : z = 0
    · subst z
      simp [hd, tail, hS]
    · simp [hd, hz]
  have hsingle : Summable (fun z : Lattice => if z = 0 then |∑' v, tail v| else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun _ hz =>
      ite_eq_right (fun h => hz (Finset.mem_singleton.mpr h)))
  rw [he]
  refine ⟨hsingle.add htail_abs, ?_⟩
  change (tsum fun z : Lattice => (if z = 0 then |∑' v, tail v| else 0) + |tail z|) ≤ _
  rw [hsingle.tsum_add htail_abs, tsum_eq_single 0 (fun z hz => ite_eq_right hz), ite_eq_left rfl]
  have hbound : ∀ z, |tail z| ≤ Real.exp (-F.rate * σ ^ 5) * W z := by
    intro z
    by_cases hz : z ∈ S
    · simp only [tail, hz, ite_true, abs_zero]
      dsimp [W]
      positivity
    · have hr : σ ^ 5 ≤ euclNorm z := le_of_lt (lt_of_not_ge (fun h =>
        hz (mem_actionSites.mpr h)))
      simp only [tail, hz, ite_false, W, ← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (abs_nonneg _)
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hr F.rate_pos.le])
  have hts := htail_abs.tsum_le_tsum hbound (hs.mul_left _)
  rw [tsum_mul_left] at hts
  have htail_sum := hts.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
  have hnorm : |∑' z, tail z| ≤ ∑' z, |tail z| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := tail)
      (by simpa only [Real.norm_eq_abs] using htail_abs)
  linarith only [hnorm, htail_sum]

end SigmaModel.SpinRough



