module

public import Phi44.Proofs.S1011.Cum.GaussianCovariance
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S1011.Cum.CovarianceContraction
import Phi44.Proofs.S1011.Cum.SymmetricJet
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Ring

/-!
# Uniform Gaussian forcing estimate

The covariance part of the forcing in Lemma 11.7, paper lines 3731–3735.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b n N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private theorem profile_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → TorusSite N) :
    quarticProfile b n N ν t (x ∘ σ) = quarticProfile b n N ν t x := by
  unfold quarticProfile
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Fintype.prod_equiv σ _ _ fun _ => rfl

private theorem contract_sub_scaled {L : ℕ} [NeZero L]
    (M : Matrix (TorusSite L) (TorusSite L) ℝ) (A P : (Fin 4 → TorusSite L) → ℝ) (a : ℝ)
    (y : Fin 4 → TorusSite L) :
    contract (fun _ => M) (fun u => A u - a * P u) y =
      contract (fun _ => M) A y - a * contract (fun _ => M) P y := by
  simp only [contract, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- At fixed block size the Gaussian forcing differs from the profile
forcing by at most a constant times the weighted fourth-derivative error. -/
theorem gaussian_forcing_bound (hRef : GaussianReference.Stmt) (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N → ∀ i : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    (b : ℝ) ^ 2 * t ≤ 1 → 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 →
    ∀ H : TorusField (b * N) → ℝ, HasExpGrowthDerivs H →
    ∀ (q ρ : ℝ), 0 ≤ ρ → ∀ y : Fin 4 → TorusSite (b * N),
    let C := refCov b i (b * N) ν t
    let D := refCov b (i + 1) N ν ((b : ℝ) ^ 2 * t)
    let J := refJ b i N ν t
    let V := fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let P := quarticProfile b i (b * N) ν t
    let Θ := contract (fun _ => C) P y - contract (fun _ => J * D * Jᵀ) P y
    let cov := fun z => covariance (wickProduct C 4 y) H (conditionalLaw b V z)
    Integrable cov (refLaw b (i + 1) N ν ((b : ℝ) ^ 2 * t)) ∧
    |(∫ z, cov z ∂refLaw b (i + 1) N ν ((b : ℝ) ^ 2 * t)) - 6 * q * Θ| ≤
      B * norm4 ρ (fun u => refAvgDeriv b i (b * N) ν t 4 H u - 6 * q * P u) ∧
    |Θ| ≤ B * norm4 ρ P := by
  obtain ⟨c, hc, K, hK, href⟩ := hRef
  obtain ⟨hCov, hΓ⟩ := href b hb ho
  let d := c / (b : ℝ)
  let S := K * convexExpMass d
  let B := 4 * (S * (K + K) ^ 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hS : 0 < S := mul_pos hK (convexExpMass_pos hd)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun N _ hN i ν hν t ht ht' hsize H hH q ρ hρ y => ?_⟩
  let C := refCov b i (b * N) ν t
  let D := refCov b (i + 1) N ν ((b : ℝ) ^ 2 * t)
  let J := refJ b i N ν t
  let Γ := refGamma b i N ν t
  let P := quarticProfile b i (b * N) ν t
  let A := fun u => refAvgDeriv b i (b * N) ν t 4 H u
  let V : TorusField (b * N) → ℝ := fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hCo := hCov (b * N) (hN.mul_left b) i ν hν t ht
  have hC : ∀ x y, |C x y| ≤ K := fun x y =>
    (hCo.2.2.2.2.2.2.2.1 hsize x y).trans
      (div_le_self hK.le (one_le_pow₀ (by linarith only [show 0 ≤ torusDist x y from Real.sqrt_nonneg _])))
  have hD := (hCov N hN (i + 1) ν hν ((b : ℝ) ^ 2 * t) ⟨mul_pos (by positivity) ht.1, ht'⟩).1
  have he : C = Γ + J * D * Jᵀ := (hchain b ho N i ν t hνpos ht.1).2.1
  have he' : C = J * D * Jᵀ + Γ := he.trans (add_comm _ _)
  have hΓ' (x z : TorusSite (b * N)) : |Γ x z| ≤ K * Real.exp (-d * torusDist x z) := by
    convert hΓ N hN i ν hν t ht x z using 2
    dsimp only [d]
    ring_nf
  have hΓsum (z : TorusSite (b * N)) : ∑ x, |Γ x z| ≤ S := calc
    _ ≤ ∑ x, K * Real.exp (-d * torusDist z x) := Finset.sum_le_sum fun x _ => by
      rw [coercive_dist_comm z x]
      exact hΓ' x z
    _ ≤ S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (convex_sum_exp d hd z) hK.le
  have hD' (x z : TorusSite (b * N)) : |(J * D * Jᵀ) x z| ≤ K + K := by
    have hh : (J * D * Jᵀ) x z = C x z - Γ x z := by
      rw [congrFun (congrFun he' x) z, Matrix.add_apply, add_sub_cancel_right]
    rw [hh]
    have hΓmax := (hΓ' x z).trans (mul_le_of_le_one_right hK.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.sqrt_nonneg _))))
    exact (abs_sub _ _).trans (add_le_add (hC x z) hΓmax)
  have hbound (F : (Fin 4 → TorusSite (b * N)) → ℝ)
      (hsym : ∀ (σ : Equiv.Perm (Fin 4)) x, F (x ∘ σ) = F x) :
      |contract (fun _ => C) F y - contract (fun _ => J * D * Jᵀ) F y| ≤ B * norm4 ρ F := by
    have hh := contract_covariance_sub_le hρ C (J * D * Jᵀ) Γ he' F hsym y
      (add_nonneg hK.le hK.le) (fun x z => (hC x z).trans (le_add_of_nonneg_right hK.le)) hD' hΓsum
    simpa only [B, mul_assoc] using hh
  have hSymA (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → TorusSite (b * N)) : A (x ∘ σ) = A x := by
    unfold A refAvgDeriv
    congr 1
    funext φ
    exact smooth_iteratedFDeriv_perm hH.1 3 σ φ (fun i => Pi.single (x i) 1)
  have hSymP (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → TorusSite (b * N)) : P (x ∘ σ) = P x :=
    profile_perm σ x
  obtain ⟨hInt, hEq⟩ := integral_reference_conditional_covariance hquad hchain b ho i N ν t hνpos ht.1
    hCo.1 hD H (hH.through 4) y
  dsimp only
  refine ⟨hInt, ?_, hbound P hSymP⟩
  rw [hEq]
  convert hbound (fun x => A x - 6 * q * P x)
    (fun σ x => by rw [hSymA σ x, hSymP σ x]) using 1
  rw [contract_sub_scaled, contract_sub_scaled]
  change |contract (fun _ => C) A y - contract (fun _ => J * D * Jᵀ) A y -
    6 * q * (contract (fun _ => C) P y - contract (fun _ => J * D * Jᵀ) P y)| = _
  congr 1
  ring

end Phi44.Proofs.Cum
