module

public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S12.Testing.Resolvent
import Phi44.Proofs.S12.Testing.WaveGenerator
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S7.Ref.Form

/-! The sector and the weak equation of the nonlinear response, paper lines 4309–4314. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

public theorem wave_inSector (k : TorusSite N) : InSector μ k (wave k) := by
  intro a
  refine ae_of_all _ fun φ => ?_
  have h := S12Exist.wave_translate k (-a) φ
  have ht : torusShiftField a φ = fun x => φ (x + -a) :=
    funext fun x => congrArg φ (sub_eq_add_neg x a)
  have he : formWave k (-a) * formWave k a = 1 := by
    calc
      _ = formWave k (-a + a) := by
        simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
      _ = _ := by rw [neg_add_cancel, formWave_char]; simp
  have hp : Complex.exp (-(wavePhase k (-a) * Complex.I)) =
      Complex.exp (wavePhase k a * Complex.I) :=
    (Complex.exp_neg _).trans (inv_eq_of_mul_eq_one_right he)
  rw [hp] at h
  exact (congrArg (wave k) ht).trans h

private theorem spin_energy_shift (mass g : ℝ) (a : TorusSite N) (φ : TorusField N) :
    gibbsEnergy N mass g (fun x => φ (x + a)) = gibbsEnergy N mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight a) _ (fun x =>
      1 / 2 * ∑ i, (φ (x + unitSite i) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
      (fun x => by dsimp)

public theorem nonlinearResponse_inSector {mass g : ℝ} (hD : HasGibbsDensity (gibbsEnergy N mass g))
    (k : TorusSite N) {R A : ℝ} (hR : 0 < R) {Z : TorusField N → ℂ}
    {G : TorusField N → TorusSite N → ℂ}
    (hX : MemLp (wave k) 2 (torusGibbs N mass g))
    (hZ : IsResponse (torusGibbs N mass g) (wave k) (waveCoeff k) R A Z G) :
    InSector (torusGibbs N mass g) k (nonlinearResponse (torusGibbs N mass g) (wave k) Z) := by
  let μ := torusGibbs N mass g
  let s := (R ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hR)
  have hF : IsFormResolvent μ Set.univ s ((A : ℂ) • wave k) Z G := by
    refine ⟨hX.const_smul _, Set.mem_univ _, hZ.2.1, fun f v _ hf => ?_⟩
    rw [scalar_scale]
    exact hZ.2.2.2 f v hf
  have hS : InSector μ k ((A : ℂ) • wave k) := by
    intro a
    refine (wave_inSector (μ := μ) k a).mono fun φ hφ => ?_
    change (A : ℂ) * wave k (torusShiftField a φ) = _ * ((A : ℂ) * wave k φ)
    rw [hφ, mul_left_comm]
  have hZS := full_resolvent_inSector (S12Exist.smoothEnergy mass g).continuous hD
    (spin_energy_shift mass g) hs hS hF
  intro a
  filter_upwards [hZS a, wave_inSector (μ := μ) k a] with φ hφ hw
  change Z (torusShiftField a φ) - (responseCoeff μ (wave k) Z : ℂ) * wave k (torusShiftField a φ) =
    Complex.exp (wavePhase k a * Complex.I) *
      (Z φ - (responseCoeff μ (wave k) Z : ℂ) * wave k φ)
  rw [hφ, hw]
  ring

/-- Weak form of (e.Wequation) for a single response length. -/
public theorem nonlinearResponse_generator (k : TorusSite N)
    {R : ℝ} {Z : TorusField N → ℂ} {G : TorusField N → TorusSite N → ℂ} {LX : TorusField N → ℂ}
    (hX : IsWeakGenerator μ (wave k) (fun _ => waveCoeff k) LX)
    (hZ : IsWeakGenerator μ Z G (fun φ => -(((((sqNorm μ (wave k)).toReal)⁻¹ : ℝ) : ℂ) * wave k φ -
      (((R ^ 2)⁻¹ : ℝ) : ℂ) * nonlinearResponse μ (wave k) Z φ))) :
    let W := nonlinearResponse μ (wave k) Z
    let a := (responseCoeff μ (wave k) Z : ℂ)
    let s := (((R ^ 2)⁻¹ : ℝ) : ℂ)
    let n := ((((sqNorm μ (wave k)).toReal)⁻¹ : ℝ) : ℂ)
    IsWeakGenerator μ W (nonlinearResponseGrad μ (wave k) Z G (waveCoeff k))
      (s • W - (n • wave k + a • LX)) := by
  intro W a s n
  let LZ := fun φ => -(n * wave k φ - s * W φ)
  have hW : IsWeakGrad μ W (nonlinearResponseGrad μ (wave k) Z G (waveCoeff k)) :=
    weakGrad_sub_smul hZ.1 hX.1 a
  have hLZ : MemLp LZ 2 μ := hZ.2.1
  have hLZEq : LZ = s • W - n • wave k := by
    funext φ
    change -(n * wave k φ - s * W φ) = s * W φ - n * wave k φ
    rw [neg_sub]
  have hEq : s • W - (n • wave k + a • LX) = LZ - a • LX := by
    rw [hLZEq, sub_sub]
  rw [hEq]
  refine ⟨hW, hLZ.sub (hX.2.1.const_smul a), fun f v hf => ?_⟩
  change l2InnerField μ v (G - a • (fun _ => waveCoeff k)) = _
  rw [field_sub (W := a • (fun _ => waveCoeff k)) hf.2.1 hZ.1.2.1
    (fun i => (hX.1.2.1 i).const_smul a), field_scale,
    scalar_sub hf.1 hLZ (hX.2.1.const_smul a), scalar_scale]
  change l2InnerField μ v G - a * l2InnerField μ v (fun _ => waveCoeff k) = _
  rw [hZ.2.2 f v hf, hX.2.2 f v hf]
  ring

end Phi44.Proofs.S12Testing
