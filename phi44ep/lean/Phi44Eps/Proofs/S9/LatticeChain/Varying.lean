module

public import Phi44Eps.Defs.Core.FreeState
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions

/-!
# Convergence of integrals if the function and the law vary

Let the laws `μ_n` converge locally to `ν`, and let `f_n → f` at every field, where the `f_n` have values in `[0,1]` and are Lipschitz functions of the same finitely many spins with the same
constants. Then `∫ f_n dμ_n → ∫ f dν`. For the proof put `k_j = sup_{n ≥ j} |f_n - f|`. This function is Lipschitz, and it decreases to zero; so the limit superior of `∫ |f_n - f| dμ_n`
is at most `∫ k_j dν`, which tends to zero.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

theorem tendsto_integral_varying {μ : ℕ → Measure Field} {ν : Measure Field} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] (hμ : ConvergesLocally μ atTop ν)
    {f : ℕ → Field → ℝ} {F : Field → ℝ} {s : Finset Site} {l : Field} (h0 : ∀ n φ, 0 ≤ f n φ) (h1 : ∀ n φ, f n φ ≤ 1)
    (hl : ∀ n φ φ', |f n φ - f n φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) (hF : ∀ φ, Tendsto (fun n => f n φ) atTop (𝓝 (F φ))) :
    Tendsto (fun n => ∫ φ, f n φ ∂μ n) atTop (𝓝 (∫ φ, F φ ∂ν)) := by
  have hF0 (φ : Field) : 0 ≤ F φ := ge_of_tendsto' (hF φ) fun n => h0 n φ
  have hF1 (φ : Field) : F φ ≤ 1 := le_of_tendsto' (hF φ) fun n => h1 n φ
  have hFl (φ φ' : Field) : |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x| := le_of_tendsto' ((hF φ).sub (hF φ')).abs fun n => hl n φ φ'
  have hd (n : ℕ) (φ : Field) : |f n φ - F φ| ≤ 1 := abs_le.2 ⟨by linarith [h0 n φ, hF1 φ], by linarith [h1 n φ, hF0 φ]⟩
  let k : ℕ → Field → ℝ := fun j φ => ⨆ n : ℕ, |f (j + n) φ - F φ|
  have hb (j : ℕ) (φ : Field) : BddAbove (Set.range fun n : ℕ => |f (j + n) φ - F φ|) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hd _ φ⟩
  have hk0 (j : ℕ) (φ : Field) : 0 ≤ k j φ := (abs_nonneg _).trans (le_ciSup (hb j φ) 0)
  have hk1 (j : ℕ) (φ : Field) : k j φ ≤ 1 := ciSup_le fun n => hd _ φ
  have hle (j : ℕ) (φ φ' : Field) : k j φ ≤ k j φ' + ∑ x ∈ s, 2 * l x * |φ x - φ' x| := by
    refine ciSup_le fun n => ?_
    have h2 := le_ciSup (hb j φ') n
    have h3 : ∑ x ∈ s, 2 * l x * |φ x - φ' x| = ∑ x ∈ s, l x * |φ x - φ' x| + ∑ x ∈ s, l x * |φ x - φ' x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h4 : |f (j + n) φ - F φ| ≤ |f (j + n) φ - f (j + n) φ'| + |f (j + n) φ' - F φ'| + |F φ - F φ'| := by
      rw [abs_sub_comm (F φ)]
      exact (congrArg _ (by ring)).trans_le (abs_add_three (f (j + n) φ - f (j + n) φ') (f (j + n) φ' - F φ') (F φ' - F φ))
    rw [h3]
    exact h4.trans (by linarith [hl (j + n) φ φ', hFl φ φ', h2])
  have hkl (j : ℕ) (φ φ' : Field) : |k j φ - k j φ'| ≤ ∑ x ∈ s, 2 * l x * |φ x - φ' x| := by
    have h2 := hle j φ' φ
    simp only [abs_sub_comm (φ' _)] at h2
    exact abs_le.2 ⟨by linarith, by linarith [hle j φ φ']⟩
  have hkloc (j : ℕ) := GrowingSource.isLocal_of_lipschitz (hkl j)
  have hkt (φ : Field) : Tendsto (fun j => k j φ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (hF φ) (η / 2) (half_pos hη)
    refine ⟨m, fun j hj => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hk0 j φ)]
    refine (ciSup_le fun n => ?_).trans_lt (half_lt_self hη)
    exact (hm (j + n) (by omega)).le
  have hI {ρ : Measure Field} [IsProbabilityMeasure ρ] {u : Field → ℝ} (hu : Measurable u) (hu1 : ∀ φ, |u φ| ≤ 1) : Integrable u ρ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (.of_forall hu1)
  have hkabs (j : ℕ) (φ : Field) : |k j φ| ≤ 1 := by
    rw [abs_of_nonneg (hk0 j φ)]
    exact hk1 j φ
  have hkm (j : ℕ) : Measurable (k j) := (hkloc j).continuous.measurable
  have hkint : Tendsto (fun j => ∫ φ, k j φ ∂ν) atTop (𝓝 0) := by
    have h2 := tendsto_integral_of_dominated_convergence (μ := ν) (F := k) (f := fun _ => 0) (fun _ => 1) (fun j => (hkm j).aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall (hkabs j)) (.of_forall hkt)
    simpa using h2
  have hfm (n : ℕ) : Measurable (f n) := (GrowingSource.isLocal_of_lipschitz (hl n)).continuous.measurable
  have hFloc := GrowingSource.isLocal_of_lipschitz hFl
  have hfI (n : ℕ) : Integrable (f n) (μ n) := hI (hfm n) fun φ => abs_le.2 ⟨by linarith [h0 n φ], h1 n φ⟩
  have hFI (n : ℕ) : Integrable F (μ n) := hI hFloc.continuous.measurable fun φ => abs_le.2 ⟨by linarith [hF0 φ], hF1 φ⟩
  have h2 : Tendsto (fun n => ∫ φ, f n φ ∂μ n - ∫ φ, F φ ∂μ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨j, hj⟩ := (hkint.eventually_lt_const hη).exists
    obtain ⟨m, hm⟩ := eventually_atTop.1 (((hkloc j).tendsto_integral hμ).eventually_lt_const hj)
    refine ⟨max j m, fun n hn => ?_⟩
    rw [Real.dist_0_eq_abs, ← integral_sub (hfI n) (hFI n)]
    refine (abs_integral_le_integral_abs.trans ?_).trans_lt (hm n (le_of_max_le_right hn))
    refine integral_mono ((hfI n).sub (hFI n)).abs (hI (hkm j) (hkabs j)) fun φ => ?_
    have h3 := le_ciSup (hb j φ) (n - j)
    simp only [Nat.add_sub_cancel' (le_of_max_le_left hn)] at h3
    exact h3
  simpa using h2.add (hFloc.tendsto_integral hμ)

end Phi44Eps.Proofs.LatticeChain
