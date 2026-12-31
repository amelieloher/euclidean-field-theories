module

public import SigmaModel.Defs.Entropy.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid

/-! # Finite coefficient coordinates and their norm (P2:L5381–5397). -/

public section

open MvPolynomial Finset Set

namespace SigmaModel.EntropyHarmonic

theorem coeffNorm_eq_sum {σ : Type*} (P : MvPolynomial σ ℝ)
    (S : Finset (σ →₀ ℕ)) (hS : P.support ⊆ S) :
    rotorCoeffNorm P = ∑ s ∈ S, ‖P.coeff s‖ := by
  classical
  unfold rotorCoeffNorm
  apply sum_subset hS
  intro s _ hs
  simp [notMem_support_iff.mp hs]

theorem coeffNorm_nonneg {σ : Type*} (P : MvPolynomial σ ℝ) : 0 ≤ rotorCoeffNorm P :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem coeffNorm_eq_zero {σ : Type*} (P : MvPolynomial σ ℝ) :
    rotorCoeffNorm P = 0 ↔ P = 0 := by
  classical
  constructor
  · intro h
    ext s
    by_cases hs : s ∈ P.support
    · have hs' := (sum_eq_zero_iff_of_nonneg (fun s _ => norm_nonneg (P.coeff s))).mp h s hs
      simpa using hs'
    · simpa using notMem_support_iff.mp hs
  · rintro rfl
    simp [rotorCoeffNorm]

theorem coeffNorm_smul {σ : Type*} (t : ℝ) (P : MvPolynomial σ ℝ) :
    rotorCoeffNorm (t • P) = ‖t‖ * rotorCoeffNorm P := by
  classical
  rw [coeffNorm_eq_sum _ P.support support_smul]
  simp only [coeff_smul, norm_smul, rotorCoeffNorm, mul_sum]

/-- The coefficient norm of a finite linear combination is continuous in its coefficients. -/
theorem continuous_coeffNorm_sum {σ I : Type*} [Fintype I]
    (F : I → MvPolynomial σ ℝ) :
    Continuous (fun c : I → ℝ => rotorCoeffNorm (∑ i, c i • F i)) := by
  classical
  let S := univ.biUnion fun i => (F i).support
  have hs (c : I → ℝ) : (∑ i, c i • F i).support ⊆ S := by
    refine support_sum.trans ?_
    intro s hs
    obtain ⟨i, hi, his⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨i, hi, support_smul his⟩
  simp_rw [fun c => coeffNorm_eq_sum _ S (hs c), coeff_sum, coeff_smul, smul_eq_mul]
  fun_prop

/-- Monomial indices of a specified homogeneous degree. -/
abbrev DegreeIndices (σ : Type*) (m : ℕ) := {s : σ →₀ ℕ // s.degree = m}

noncomputable instance degreeIndicesFintype (σ : Type*) [Finite σ] (m : ℕ) :
    Fintype (DegreeIndices σ m) := (Finsupp.finite_of_degree_eq m).fintype

noncomputable section

variable {σ : Type*} [Finite σ] {m : ℕ}

/-- Reconstruct a homogeneous polynomial from its finite coefficient array. -/
@[expose] def fromCoeffs (c : DegreeIndices σ m → ℝ) : MvPolynomial σ ℝ :=
  ∑ s, monomial s.1 (c s)

theorem fromCoeffs_homogeneous (c : DegreeIndices σ m → ℝ) :
    (fromCoeffs c).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_monomial _ s.2

theorem coeff_fromCoeffs (c : DegreeIndices σ m → ℝ) (s : DegreeIndices σ m) :
    (fromCoeffs c).coeff s.1 = c s := by
  classical
  simp [fromCoeffs, coeff_monomial, Subtype.coe_inj]

theorem fromCoeffs_reconstruct {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous m) :
    fromCoeffs (fun s : DegreeIndices σ m => P.coeff s.1) = P := by
  classical
  ext s
  by_cases hs : s.degree = m
  · exact coeff_fromCoeffs _ ⟨s, hs⟩
  · rw [(fromCoeffs_homogeneous _).coeff_eq_zero hs, hP.coeff_eq_zero hs]

theorem coeffNorm_fromCoeffs (c : DegreeIndices σ m → ℝ) :
    rotorCoeffNorm (fromCoeffs c) = ∑ s, ‖c s‖ := by
  classical
  let e : DegreeIndices σ m ↪ (σ →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : (fromCoeffs c).support ⊆ univ.map e := by
    intro s hs
    have hd : s.degree = m := by
      by_contra hn
      exact (mem_support_iff.mp hs) ((fromCoeffs_homogeneous c).coeff_eq_zero hn)
    exact mem_map.mpr ⟨⟨s, hd⟩, mem_univ _, rfl⟩
  rw [coeffNorm_eq_sum _ _ hs, sum_map]
  exact sum_congr rfl fun s _ => by rw [show e s = s.1 from rfl, coeff_fromCoeffs]

theorem fromCoeffs_smul (t : ℝ) (c : DegreeIndices σ m → ℝ) :
    fromCoeffs (fun s => t * c s) = t • fromCoeffs c := by
  classical
  unfold fromCoeffs
  rw [smul_sum]
  exact sum_congr rfl fun s _ => by rw [← map_smul]; rfl

end

end SigmaModel.EntropyHarmonic
