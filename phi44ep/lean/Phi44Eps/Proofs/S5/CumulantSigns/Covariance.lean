module

public import Phi44Eps.Proofs.S5.CumulantSigns.Cut
public import Phi44Eps.Proofs.S5.CumulantSigns.Ghost
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S5.CumulantSigns.Cluster
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity

/-!
# The Ising covariance as a sum over marked clusters

This is the real-field version of the identity in paper lines 878–891.
An auxiliary spin represents the field. Switching subtracts the contribution
from clusters containing the auxiliary spin, and the two exterior currents
produce the squared ratio of partition functions.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CumulantSigns

open Signs TwoCurrents

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The logarithm of the partition function divided by its zero-field value. -/
@[expose] public noncomputable def logPartition (J : Matrix X X ℝ) (h : X → ℝ) : ℝ :=
  Real.log ((ferroPartition ⊤ 1 J h).toReal / (ferroPartition ⊤ 1 J 0).toReal)

/-- Restrict the field to the complement of the cut. -/
@[expose] public def mask (S : Finset X) (h : X → ℝ) : X → ℝ :=
  fun x => if x ∈ S then 0 else h x

private def sites (U : Finset (Option X)) : Finset X := univ.filter fun x => some x ∈ U

private theorem cut_augment (U : Finset (Option X)) (hU : none ∉ U) (J : Matrix X X ℝ) (h : X → ℝ) :
    cut U (augment J h) = augment (cut (sites U) J) (mask (sites U) h) := by
  ext a b
  cases a <;> cases b <;> simp [cut, augment, mask, sites, hU]

private theorem fieldMoment_eq {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) (x : X) :
    (∫ φ, φ x ∂ferroLaw ⊤ 1 J h) =
      currentSum (augment J h) (oddSites ![some x, none]) / currentPartition (augment J h) := by
  have he := (ferroExpect_relative J h (fun φ => φ x)).symm
  exact he.trans (signTwoPoint_eq (augment_symm hJ h) (some x) none)

private theorem fieldPair_eq {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) (x y : X) :
    pairMoment (ferroLaw ⊤ 1 J h) x y =
      currentSum (augment J h) (oddSites ![some x, some y]) / currentPartition (augment J h) := by
  have he := (ferroExpect_relative J h (fun φ => φ x * φ y)).symm
  refine he.trans (?_ : ferroExpect ⊤ 1 (augment J h) 0 _ = _)
  rw [← signTwoPoint_eq (augment_symm hJ h) (some x) (some y)]
  change ferroExpect ⊤ 1 (augment J h) 0 (fun φ => (φ (some x) * φ none) * (φ (some y) * φ none)) =
    ferroExpect ⊤ 1 (augment J h) 0 (fun φ => φ (some x) * φ (some y))
  simp only [ferroExpect_top]
  congr 1
  refine sum_congr rfl fun s _ => congrArg (fun r : ℝ => signWeight 1 (augment J h) 0 s * r) ?_
  have hs := signField_mul_self (b := 1) zero_le_one s none
  linear_combination signField 1 s (some x) * signField 1 s (some y) * hs

private theorem exp_logPartition {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) :
    Real.exp (logPartition J h) = currentPartition (augment J h) / currentPartition (augment J 0) := by
  have hp (s : X → ℝ) : 0 < (ferroPartition ⊤ 1 J s).toReal := by
    rw [ferroPartition_top_toReal]
    exact sum_signWeight_pos _ _ _
  rw [logPartition, Real.exp_log (div_pos (hp _) (hp _)), ← currentPartition_augment hJ h, ← currentPartition_augment hJ 0]
  exact mul_div_mul_left _ _ (by positivity)

private theorem partition_ratio {J : Matrix X X ℝ} (hJ : J.IsSymm) {U : Finset (Option X)} (hU : none ∉ U) (h : X → ℝ) :
    (currentPartition (fun a b : ↥Uᶜ => augment J h a b) / currentPartition (augment J h)) ^ 2 =
      (currentPartition (fun a b : ↥Uᶜ => augment J 0 a b) / currentPartition (augment J 0)) ^ 2 *
        Real.exp (2 * (logPartition (cut (sites U) J) (mask (sites U) h) - logPartition J h)) := by
  let J₀ := cut (sites U) J
  have hJ₀ : J₀.IsSymm := cut_symm _ hJ
  have hcut (s : X → ℝ) :
      currentPartition (fun a b : ↥Uᶜ => augment J s a b) =
        currentPartition (augment J₀ (mask (sites U) s)) :=
    (currentPartition_cut U (augment_symm hJ s)).symm.trans (congrArg currentPartition (cut_augment U hU J s))
  have hz : mask (sites U) (0 : X → ℝ) = 0 := by ext x; simp [mask]
  have hex (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := Real.exp_nat_mul t 2
  rw [hcut h, hcut 0, hz, hex, Real.exp_sub,
    exp_logPartition hJ₀, exp_logPartition hJ]
  have h₀ := (currentPartition_pos (augment_symm hJ 0)).ne'
  have h₁ := (currentPartition_pos (augment_symm hJ h)).ne'
  have h₂ := (currentPartition_pos (augment_symm hJ₀ 0)).ne'
  field_simp

/-- The covariance identity of lines 878–891, in a real field. -/
public theorem covariance_cluster {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x y : X) :
    ∃ w : Finset (Option X) → ℝ, (∀ U, 0 ≤ w U) ∧ ∀ h : X → ℝ,
      cov[fun φ => φ x, fun φ => φ y; ferroLaw ⊤ 1 J h] =
        ∑ U, w U * Real.exp (2 * (logPartition (cut (univ.filter fun z => some z ∈ U) J)
          (mask (univ.filter fun z => some z ∈ U) h) - logPartition J h)) := by
  classical
  obtain ⟨w, hw, hwg, hrep⟩ := ghost_cluster_expansion (augment J 0) (augment_zero_ferro hJ) (some x) (some y) none
  refine ⟨fun U => w U * (currentPartition (fun a b : ↥Uᶜ => augment J 0 a b) / currentPartition (augment J 0)) ^ 2,
    fun U => mul_nonneg (hw U) (sq_nonneg _), fun h => ?_⟩
  let K := augment J h
  have hK : K.IsSymm := augment_symm hJ.1 h
  have hKJ : ∀ a ≠ none, ∀ b ≠ none, K a b = augment J 0 a b := by
    intro a ha b hb
    cases a <;> cases b <;> first | contradiction | rfl
  have hR := hrep K hK hKJ
  have hZ := (currentPartition_pos hK).ne'
  let μ := ferroLaw ⊤ 1 J h
  have instCovarianceProbability : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw_top 1 J h
  have hl (z : X) : MemLp (fun φ : X → ℝ => φ z) 2 μ := by
    rw [memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable]
    exact integrable_ferroLaw_top 1 J h _
  rw [covariance_eq_sub (hl x) (hl y)]
  change pairMoment μ x y - (∫ φ, φ x ∂μ) * (∫ φ, φ y ∂μ) = _
  rw [fieldPair_eq hJ.1, fieldMoment_eq hJ.1, fieldMoment_eq hJ.1, oddSites_comm (some y) none]
  change currentSum K _ / currentPartition K -
    currentSum K _ / currentPartition K * (currentSum K _ / currentPartition K) = _
  calc
    _ = (currentSum K (oddSites ![some x, some y]) * currentPartition K -
        currentSum K (oddSites ![some x, none]) * currentSum K (oddSites ![none, some y])) / currentPartition K ^ 2 := by
          field_simp
    _ = ∑ U : Finset (Option X), w U * (currentPartition (fun a b : ↥Uᶜ => K a b) / currentPartition K) ^ 2 := by
          rw [hR, sum_div]
          refine sum_congr rfl fun U _ => ?_
          rw [div_pow, mul_div_assoc]
    _ = _ := by
      refine sum_congr rfl fun U _ => ?_
      by_cases hg : none ∈ U
      · simp only [hwg _ hg, zero_mul]
      · rw [partition_ratio hJ.1 hg, mul_assoc]
        rfl

end Phi44Eps.Proofs.CumulantSigns
