module

public import Phi44.Proofs.P1.W2.ContinuumWindow
public import Phi44.Proofs.P1.W2.LatticeNoise
import Phi44.Proofs.P1.W2.CellIntegral

/-! Identification of the common-noise waves with the continuum multiplier
and the cell-sampled lattice multiplier, paper lines 3397–3399. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal ComplexConjugate RealInnerProductSpace

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ
local notation "kappa" => (2 * Real.pi)

private theorem kappa_pos : 0 < kappa := by positivity

private theorem angular_wave (ξ x : E) :
    wave ξ (kappa⁻¹ • x) = Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) := by
  rw [wave, inner_smul_left, RCLike.conj_to_real]
  congr 2
  rw [← mul_assoc, mul_inv_cancel₀ kappa_pos.ne', one_mul]

private theorem angularCell_lattice_phase {R : ℝ} (hR : 0 < R) (ξ x : E) :
    wave (R • scaledMomentum R (kappa • ξ)) (kappa⁻¹ • x) *
      periodicPhase (ofLp (-(scaledMomentum R (kappa • ξ))))
        (fun i => (kappa * R * (kappa⁻¹ • x : E) i : UnitAddCircle)) =
    Complex.exp (Complex.I * (momentumDot (latticeMomentum R ξ) (fun i => ⌊R * x i⌋) : ℂ)) := by
  have he : R • scaledMomentum R (kappa • ξ) = kappa • ξ := by
    rw [scaledMomentum, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hp : ofLp (scaledMomentum R (kappa • ξ)) = latticeMomentum R ξ := by
    rw [latticeMomentum, scaledMomentum, smul_smul, div_eq_mul_inv, mul_comm kappa]
  have hx (i : Fin 4) : kappa * R * (kappa⁻¹ • x : E) i = R * x i := by
    change kappa * R * (kappa⁻¹ * x i) = _
    field_simp
  rw [he, angular_wave, periodicPhase_coe]
  simp_rw [hx]
  have hp' (i : Fin 4) : (-(scaledMomentum R (kappa • ξ)) : E) i = -(latticeMomentum R ξ i) := by
    rw [PiLp.neg_apply, ← hp]
  simp_rw [hp']
  rw [← Complex.exp_add]
  congr 1
  rw [← mul_add, ← Complex.ofReal_add]
  congr 1
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, PiLp.smul_apply, smul_eq_mul, momentumDot, Int.fract]
  have h (i : Fin 4) : x i * (kappa * ξ i) =
      latticeMomentum R ξ i * (R * x i) := by
    change x i * (kappa * ξ i) = kappa / R * ξ i * (R * x i)
    field_simp
  simp_rw [h, ← Finset.sum_add_distrib]
  exact_mod_cast (Finset.sum_congr rfl fun i _ => by ring)

/-- At each spatial point, the wave difference is exactly the difference
between the rescaled lattice kernel and the continuum multiplier. -/
theorem commonNoiseWave_identity {R ν : ℝ} (hR : 0 < R) (ξ x : E) :
    (Real.sqrt ν)⁻¹ • conj (commonNoiseWave R (kappa • ξ) (kappa⁻¹ • x)) =
      R • latticeNoiseIntegrand ν R (fun i => ⌊R * x i⌋) ξ -
        (Real.sqrt ν)⁻¹ • conj (continuumWave (kappa • ξ) (kappa⁻¹ • x)) := by
  have he : R • scaledMomentum R (kappa • ξ) = kappa • ξ := by
    rw [scaledMomentum, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hp : ofLp (scaledMomentum R (kappa • ξ)) = latticeMomentum R ξ := by
    rw [latticeMomentum, scaledMomentum, smul_smul, div_eq_mul_inv, mul_comm kappa]
  let p := latticeMomentum R ξ
  rw [rescaled_latticeNoiseIntegrand ν hR]
  by_cases hz : p ∈ brillouinZone
  · have hh : ofLp (scaledMomentum R (kappa • ξ)) ∈ brillouinZone := hp ▸ hz
    rw [commonNoiseWave, angularModulatedWave, commonNoiseModulation, ite_eq_left hh, hp,
      Set.indicator_of_mem hz, ← smul_sub, mul_sub, map_sub, he]
    congr 2
    · have hphase := angularCell_lattice_phase hR ξ x
      rw [he] at hphase
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm (wave _ _) _ _,
        hphase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rfl
    · rw [continuumWave, Complex.real_smul, mul_one]
  · have hh : ofLp (scaledMomentum R (kappa • ξ)) ∉ brillouinZone := hp ▸ hz
    rw [commonNoiseWave, angularModulatedWave, commonNoiseModulation, ite_eq_right hh,
      Set.indicator_of_notMem hz, smul_zero, zero_sub, ← smul_neg, ← map_neg, he, continuumWave,
      neg_smul, mul_neg]
    congr 2
    rw [Complex.real_smul, mul_one]

end Phi44.Proofs.W2
