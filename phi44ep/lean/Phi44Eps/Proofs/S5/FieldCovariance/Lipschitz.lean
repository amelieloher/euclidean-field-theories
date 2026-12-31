module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic

/-!
# Covariances of Lipschitz functions in an arbitrary field

Paper `paper/phi44eps.tex`, lines 919 and 927, Lemma 5.5(iii). If `|F_i(φ) - F_i(φ')| ≤ ⟨ℓ_i, |φ - φ'|⟩`, then `⟨ℓ_i, φ⟩ ± F_i` are nondecreasing in every spin. So the
covariances of `⟨ℓ₁,φ⟩ + F₁` and `⟨ℓ₂,φ⟩ ± F₂` and of `⟨ℓ₁,φ⟩ - F₁` and `⟨ℓ₂,φ⟩ ∓ F₂` are nonnegative. Their sum is `2⟨ℓ₁, G(h)ℓ₂⟩ ± 2 cov_h(F₁,F₂)`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

variable {X : Type*} {s : Finset X} {F : (X → ℝ) → ℝ} {l : X → ℝ}

private theorem continuous_of_lipschitz (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun φ₀ => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun φ => hF φ φ₀) ?_
  have hc : Continuous fun φ : X → ℝ => ∑ x ∈ s, l x * |φ x - φ₀ x| := by fun_prop
  simpa using hc.tendsto φ₀

private theorem monotone_linearSum_add (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) : Monotone (linearSum s l + F) := by
  intro φ ψ h
  have h1 := (abs_le.mp (hF ψ φ)).1
  have h2 : ∑ x ∈ s, l x * |ψ x - φ x| = linearSum s l ψ - linearSum s l φ := by
    rw [linearSum, linearSum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [abs_of_nonneg (sub_nonneg.mpr (h x)), mul_sub]
  simp only [Pi.add_apply]
  linarith only [h1, h2]

private theorem lipschitz_neg (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) (φ φ' : X → ℝ) :
    |(-F) φ - (-F) φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x| := by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hF φ φ'

private theorem memLp_of_lipschitz {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] [Countable X] (hμ : ∀ x, MemLp (fun φ : X → ℝ => φ x) 2 μ)
    (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) : MemLp F 2 μ := by
  have h0 (x : X) : MemLp (fun φ : X → ℝ => l x * |φ x|) 2 μ := (hμ x).abs.const_mul (l x)
  have hs : MemLp (fun φ : X → ℝ => ∑ x ∈ s, l x * |φ x|) 2 μ := memLp_finsetSum s fun x _ => h0 x
  have hc : MemLp (fun _ : X → ℝ => |F 0|) 2 μ := memLp_const _
  have h1 : MemLp (fun φ : X → ℝ => |F 0| + ∑ x ∈ s, l x * |φ x|) 2 μ := hc.add hs
  refine h1.mono' (continuous_of_lipschitz hF).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  have h2 := hF φ 0
  simp only [Pi.zero_apply, sub_zero] at h2
  rw [Real.norm_eq_abs]
  linarith only [h2, abs_sub_abs_le_abs_sub (F φ) (F 0)]

/-- One of the two signs of Lemma 5.5(iii). -/
private theorem neg_covariance_le [Fintype X] {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] (hμ : ∀ x, MemLp (fun φ : X → ℝ => φ x) 2 μ)
    (hpos : PositivelyCorrelated μ) {F₁ F₂ : (X → ℝ) → ℝ} {l₁ l₂ : X → ℝ}
    (h₁ : ∀ φ φ', |F₁ φ - F₁ φ'| ≤ ∑ x ∈ s, l₁ x * |φ x - φ' x|) (h₂ : ∀ φ φ', |F₂ φ - F₂ φ'| ≤ ∑ x ∈ s, l₂ x * |φ x - φ' x|) :
    -cov[F₁, F₂; μ] ≤ ∑ x ∈ s, ∑ y ∈ s, l₁ x * fieldCov μ x y * l₂ y := by
  have hL (k : X → ℝ) : MemLp (linearSum s k) 2 μ := memLp_finsetSum _ fun x _ => (hμ x).const_mul (k x)
  have hc (k : X → ℝ) : Continuous (linearSum s k) := by unfold linearSum; fun_prop
  have m₁ := memLp_of_lipschitz hμ h₁
  have m₂ := memLp_of_lipschitz hμ h₂
  have c₁ := continuous_of_lipschitz h₁
  have c₂ := continuous_of_lipschitz h₂
  have k₁ := hpos univ _ _ (dependsOnSpins_univ _) (dependsOnSpins_univ _) ((hc l₁).add c₁) ((hc l₂).add c₂)
    (monotone_linearSum_add h₁) (monotone_linearSum_add h₂) ((hL l₁).add m₁) ((hL l₂).add m₂)
  have k₂ := hpos univ _ _ (dependsOnSpins_univ _) (dependsOnSpins_univ _) ((hc l₁).add c₁.neg) ((hc l₂).add c₂.neg)
    (monotone_linearSum_add (lipschitz_neg h₁)) (monotone_linearSum_add (lipschitz_neg h₂)) ((hL l₁).add m₁.neg) ((hL l₂).add m₂.neg)
  rw [covariance_add_left (hL l₁) m₁ ((hL l₂).add m₂), covariance_add_right (hL l₁) (hL l₂) m₂, covariance_add_right m₁ (hL l₂) m₂] at k₁
  rw [covariance_add_left (hL l₁) m₁.neg ((hL l₂).add m₂.neg), covariance_add_right (hL l₁) (hL l₂) m₂.neg,
    covariance_add_right m₁.neg (hL l₂) m₂.neg, covariance_neg_left, covariance_neg_left, covariance_neg_right, covariance_neg_right] at k₂
  rw [← FieldCovariance.covariance_linearSum hμ]
  linarith only [k₁, k₂]

/-- **Lemma 5.5(iii)**: covariances of Lipschitz functions in an arbitrary field. -/
theorem arbitraryFieldLipschitz : Phi44Eps.ArbitraryField.partLipschitz.Stmt := by
  intro X _ g b J h hgb hJ
  obtain ⟨hexp, hpos⟩ := arbitraryFieldMonotone X g b J h hgb hJ
  have := hexp.1
  have hμ := FieldCovariance.memLp_apply hgb.1 b J h
  refine ⟨hexp, fun s F₁ F₂ l₁ l₂ h₁ h₂ => ⟨memLp_of_lipschitz hμ h₁, memLp_of_lipschitz hμ h₂, abs_le.mpr ⟨?_, ?_⟩⟩⟩
  · linarith only [neg_covariance_le hμ hpos h₁ h₂]
  · have := neg_covariance_le hμ hpos h₁ (lipschitz_neg h₂)
    rwa [covariance_neg_right, neg_neg] at this

end Phi44Eps.Proofs
