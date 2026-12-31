module

public import Phi44.Proofs.S8b.Coef.ScheduledMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the quartic flow coefficient

The exact quartic identity of paper line 2148 turns the uniform bound on
the normalized quadratic drop into the comparison in paper line 2168.
-/

open Filter Finset
open scoped Topology

namespace Phi44.Proofs

private theorem coef_sum_reindex_difference {α : Type*} [Fintype α] [AddGroup α]
    (D : α → α → ℝ) :
    (∑ x : α, ∑ y : α, D x y) = ∑ x : α, ∑ z : α, D (x + z) x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact (Fintype.sum_equiv (Equiv.addLeft x) (fun z : α => D (x + z) x)
    (fun z : α => D z x) (fun _ => rfl)).symm

/-- The scheduled torus quartic flow coefficient is within the scale ratio
of its massless lattice moment. -/
public theorem coef_scheduled_beta_mass
    (hw : GaussianStepTerms.Stmt) (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
        ∀ (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      |betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) -
        9 * ν ^ 2 * coef_stepMoment b m ν 0| ≤ C * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  filter_upwards [coef_scheduled_fine_moment hs hv hg hgt hd hr hl hc hk hkl 0 (by omega)] with ρ hM
  intro b _ hb ho
  obtain ⟨C, hC, hM⟩ := hM b hb ho
  refine ⟨36 * C, by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν
  let N := levelSide Q b M (m + 1)
  let S := b ^ (m + 1 - 0) * N
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht' : s.sched (m + 1) ≤ 1 :=
    (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)
  have hpos : 0 < (b : ℝ) ^ 2 := by positivity
  have ht : s.sched m ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    refine ⟨s.sched_pos m, ?_⟩
    rw [s.sched_succ (NeZero.ne b), mul_comm] at ht'
    simpa only [one_div] using (le_div_iff₀ hpos).mpr ht'
  have hsize : 1 ≤ s.sched m * ((b * N : ℕ) : ℝ) ^ 2 := by
    rw [coef_levelSide_succ (hm.trans_le s.n_le)]
    exact s.one_le_sched_mul_sq hQ ((hm.trans_le s.n_le).le)
  have hN : Even N := hQ.2.2.1.mul_right _
  have hbeta := (hw b hb ho N hN m ν hν (s.sched m) ht hsize 0 0).2.2.2.2.2.2.2.2.2.2
  let D := stepDecrease b m N ν (s.sched m) 2
  have hD := coef_sum_reindex_difference (α := TorusSite S) (fun x y => D x y)
  have H := hM Q M hQ hθ s m hm ν hν
  simp only [pow_zero, one_mul, Nat.zero_add] at H
  change |(S : ℝ)⁻¹ ^ 4 * (∑ x, ∑ z, D (x + z) x) - coef_stepMoment b m ν 0| ≤ _ at H
  rw [← hD] at H
  rw [show betaCoef b m N ν (s.sched m) =
      9 * ν ^ 2 * ((S : ℝ)⁻¹ ^ 4 * ∑ x, ∑ y, D x y) by
        simpa only [Nat.sub_zero, inv_pow, mul_assoc, S, D] using hbeta]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hν₂ : ν ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (show 0 ≤ ν by linarith [hν.1]) hν.2 2).trans_eq (by norm_num)
  exact (mul_le_mul (show 9 * ν ^ 2 ≤ 36 by linarith only [hν₂]) H (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Phi44.Proofs
