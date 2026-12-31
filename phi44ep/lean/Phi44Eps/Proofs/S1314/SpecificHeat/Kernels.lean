module

public import Phi44Eps.Proofs.S1314.SpecificHeat.Energy
public import Phi44Eps.Defs.S16.Sizes
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S18A.HeatBath.Weighted
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.Green.Inverse
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases

/-!
# The kernels in the derivative of the energy

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 3 (lines 5362–5400). The kernel of the energy has a first moment, since `|A(x)| ≤ C|x|^{-3-α}` with `α > 1` (`summable_slopeKernel_mul`; the first lemmas repeat private lemmas of
`S18A/HeatBath/TorusBonds.lean`). The kernel `w_R` of `K_R^{1/2}` decays exponentially, uniformly for bounded lengths (`exists_heat_decay`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open PressureSecond FrozenLimit

private noncomputable def lineWeight (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(7 / 6) : ℝ)

private theorem lineWeight_nonneg (n : ℤ) : 0 ≤ lineWeight n := by unfold lineWeight; positivity

private theorem summable_lineWeight : Summable lineWeight := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => |(n : ℝ)| ^ (-(7 / 6) : ℝ)) (Real.summable_abs_int_rpow (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (lineWeight_nonneg n)]
  exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)

private theorem summable_majorant : Summable fun x : Site => (1 + siteNorm x) ^ (-(7 / 2) : ℝ) := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg)
    lineWeight_nonneg fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective
      (i := fun m : Site => (m 0, m 1, m 2)) (by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2)
  have h0 (x : Site) := DynWeight.siteNorm_nonneg x
  refine Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (by linarith [h0 x]) _) (fun x => ?_) h
  have hpos : 0 < 1 + siteNorm x := by linarith [h0 x]
  have hk (k : Fin 3) : (1 + siteNorm x) ^ (-(7 / 6) : ℝ) ≤ lineWeight (x k) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [KernelBounds.abs_coord_le_siteNorm x k]) (by norm_num)
  have h1 : 0 ≤ (1 + siteNorm x) ^ (-(7 / 6) : ℝ) := by positivity
  calc (1 + siteNorm x) ^ (-(7 / 2) : ℝ)
      = (1 + siteNorm x) ^ (-(7 / 6) : ℝ) * ((1 + siteNorm x) ^ (-(7 / 6) : ℝ) * (1 + siteNorm x) ^ (-(7 / 6) : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        norm_num
    _ ≤ lineWeight (x 0) * (lineWeight (x 1) * lineWeight (x 2)) :=
        mul_le_mul (hk 0) (mul_le_mul (hk 1) (hk 2) h1 (lineWeight_nonneg _)) (mul_nonneg h1 h1) (lineWeight_nonneg _)

variable {ε : ℝ}

/-- `∑ₓ (1+|x|) |A(x)| < ∞`, since `α > 1`. -/
private theorem summable_weighted (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : Summable fun x : Site => (1 + siteNorm x) * |kineticKernel ε x| := by
  obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
  refine Summable.of_norm_bounded_eventually (g := fun x : Site => |C| * 2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(7 / 2) : ℝ)) (summable_majorant.mul_left _) ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with x hx
  obtain ⟨hlow, hup, -⟩ := (hC ε hε).1 x hx
  have h1 : 1 ≤ siteNorm x := DynWeight.one_le_siteNorm hx
  have hp : 0 < siteNorm x := by linarith
  have hA : |kineticKernel ε x| ≤ |C| * siteNorm x ^ (-(9 / 2) : ℝ) := by
    rw [abs_of_nonpos (by linarith [mul_nonneg hc.le (Real.rpow_nonneg hp.le (-3 - alphaExp ε))])]
    exact hup.trans (mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le h1 (by unfold alphaExp; linarith [hε.1])) (Real.rpow_nonneg hp.le _) (abs_nonneg C))
  have h2 : siteNorm x ^ (-(9 / 2) : ℝ) ≤ 2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ) := by
    have h3 : (2 * siteNorm x) ^ (-(9 / 2) : ℝ) ≤ (1 + siteNorm x) ^ (-(9 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have h4 : (2 : ℝ) ^ (9 / 2 : ℝ) * 2 ^ (-(9 / 2) : ℝ) = 1 := by rw [← Real.rpow_add two_pos]; norm_num
    rw [Real.mul_rpow two_pos.le hp.le] at h3
    calc siteNorm x ^ (-(9 / 2) : ℝ) = 2 ^ (9 / 2 : ℝ) * (2 ^ (-(9 / 2) : ℝ) * siteNorm x ^ (-(9 / 2) : ℝ)) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (1 + siteNorm x) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ) = (1 + siteNorm x) ^ (-(7 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' (by linarith) (by norm_num)]
    norm_num
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
  calc (1 + siteNorm x) * |kineticKernel ε x| ≤ (1 + siteNorm x) * (|C| * (2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))) (by linarith)
    _ = |C| * 2 ^ (9 / 2 : ℝ) * ((1 + siteNorm x) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ)) := by ring
    _ = _ := by rw [h5]

/-- The kernel of the energy has a first moment. -/
theorem summable_slopeKernel_mul (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) : Summable fun x : Site => |slopeKernel ε g x| * (1 + siteNorm x) := by
  by_cases hg : g = ⊤
  · refine (summable_weighted hε).congr fun x => ?_
    simp [slopeKernel, hg, cutInteraction, interactionKernel, cutKernelTop, mul_comm]
  · refine summable_of_ne_finset_zero (s := {0}) fun x hx => ?_
    have hx' : x ≠ 0 := fun h => hx (by simp [h])
    simp [slopeKernel, hg, hx']

/-- `w_R`, the kernel of `K_R^{1/2}` on `ℤ³`. -/
@[expose] noncomputable def halfKernel (R : ℝ) (x : Site) : ℝ := heatKernel (R ^ 2 / 2) x

theorem halfKernel_nonneg (R : ℝ) (x : Site) : 0 ≤ halfKernel R x := Kernels.heatKernel_nonneg (by positivity) x

theorem folds_halfKernel (N : ℕ) [NeZero N] (R : ℝ) : Folds N (halfKernel R) (halfSmoothKernel N R) := fun x => Kernels.hasSum_torusHeatKernel N (by positivity) x

/-- For lengths in a bounded set the kernels `w_R` have a common exponential decay. -/
theorem exists_heat_decay (R₁ : ℝ) : ∃ c > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → R ≤ R₁ → ∀ x : Site, halfKernel R x ≤ C * Real.exp (-(c * siteNorm x)) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  refine ⟨(|R₁| + 1)⁻¹, by positivity, |C|, abs_nonneg C, fun R hR hR₁ x => ?_⟩
  have h2 : 1 ≤ R ^ 2 / 2 := by nlinarith
  have h1 := hC (R ^ 2 / 2) h2 x [] rfl
  have hx := DynWeight.siteNorm_nonneg x
  refine (le_abs_self _).trans (h1.trans ?_)
  have h3 : C * (R ^ 2 / 2) ^ (-((3 + (0 : ℕ) : ℝ) / 2)) ≤ |C| := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg C) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
  refine mul_le_mul h3 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (abs_nonneg C)
  have h4 : 0 < √(R ^ 2 / 2) := Real.sqrt_pos.2 (by linarith)
  have h5 : √(R ^ 2 / 2) ≤ |R₁| + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := le_abs_self R₁
    nlinarith [abs_nonneg R₁]
  rw [one_mul, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h4 h5) hx

end Phi44Eps.Proofs.SpecificHeat
