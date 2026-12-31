module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S8b.Exports.PredictionMeanMap
import Phi44.Proofs.S1011.Cov.BlockWave

/-! The block sum on the spin wave, paper lines 4300–4303. -/

open Matrix Complex
open scoped Matrix

namespace Phi44.Proofs.S12Testing

private theorem factor_eq {L : ℕ} [NeZero L] (s : ℕ) (p : TorusSite L) (i : Fin 4) :
    aliasFactor s (torusMomentum p i) =
      if Real.sin (torusMomentum p i / 2) = 0 then 1 else
        Real.sin ((s : ℝ) * torusMomentum p i / 2) /
          ((s : ℝ) * Real.sin (torusMomentum p i / 2)) := by
  unfold aliasFactor
  split_ifs with h
  · have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hval : ((p i).val : ℝ) < L := Nat.cast_lt.mpr (ZMod.val_lt (p i))
    have hnonneg : 0 ≤ torusMomentum p i / 2 := by unfold torusMomentum; positivity
    have hlt : torusMomentum p i / 2 < Real.pi := by
      unfold torusMomentum
      rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hL]
      nlinarith only [mul_lt_mul_of_pos_left hval Real.pi_pos]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h
    have hp : torusMomentum p i = 0 := by linarith
    simp [hp]
  · rfl

private theorem smoothing_wave {L : ℕ} [NeZero L] (p x : TorusSite L) :
    ∑ y, (smoothing L x y : ℂ) * waveCoeff p y =
      ((1 - omegaSymbol (torusMomentum p) / 64 : ℝ) : ℂ) * waveCoeff p x := by
  have he (y : TorusSite L) : waveCoeff p y = ((L : ℂ) ^ 2)⁻¹ * formWave p y := rfl
  simp only [he, smoothing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply, apply_ite Complex.ofReal, ofReal_one, ofReal_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hs : ∑ y, (((64 : ℝ)⁻¹ : ℝ) : ℂ) * (laplacian L x y : ℂ) *
        (((L : ℂ) ^ 2)⁻¹ * formWave p y) =
      ((((64 : ℝ)⁻¹ : ℝ) : ℂ) * ((L : ℂ) ^ 2)⁻¹) *
        ∑ y, (laplacian L x y : ℂ) * formWave p y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hs, laplacian_formWave]
  push_cast
  ring

private theorem block_wave {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (p : TorusSite (s * N)) (y : TorusSite N) :
    (s : ℂ) * (∑ x, (blockAvg s N y x : ℂ) *
        (∑ z, (smoothing (s * N) x z : ℂ) * waveCoeff p z)) =
      (blockSymbol s p : ℂ) * waveCoeff (foldMomentum p) y := by
  let q : TorusSite N := foldMomentum p
  obtain ⟨k, hk⟩ := exports_aliasIndex_exists p
  change covariance_aliasIndex q k = p at hk
  have hmomentum : torusMomentum p = aliasMomentum s (torusMomentum q) k := by
    funext i
    unfold torusMomentum aliasMomentum
    rw [← hk, covariance_aliasIndex_val]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr (NeZero.ne N)]
  have hfactor : aliasF s (torusMomentum q) k =
      ∏ i : Fin 4, (if Real.sin (torusMomentum p i / 2) = 0 then 1 else
        Real.sin ((s : ℝ) * torusMomentum p i / 2) /
          ((s : ℝ) * Real.sin (torusMomentum p i / 2))) := by
    unfold aliasF
    rw [← hmomentum]
    exact Finset.prod_congr rfl fun i _ => factor_eq s p i
  have hw : (∑ x, (blockAvg s N y x : ℂ) * exp (wavePhase p x * I)) =
      ((s : ℝ) * aliasF s (torusMomentum q) k : ℂ) * exp (wavePhase q y * I) := by
    have hp (x : TorusSite (s * N)) : wavePhase p x =
        2 * Real.pi * (∑ i, ((((q i).val + N * (k i : ℕ)) * (x i).val : ℕ) : ℝ)) / (s * N) := by
      unfold wavePhase
      rw [Nat.cast_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun n : ℕ => ((n * (x i).val : ℕ) : ℝ)) ((congrArg (fun p => (p i).val) hk).symm.trans
          (covariance_aliasIndex_val q k i))
    simp_rw [hp]
    exact gaussianReferencePlaneWave s hs N q k y
  simp only [smoothing_wave]
  simp only [waveCoeff, blockSymbol, ← hfactor, ofReal_mul]
  let a : ℂ := ((1 - omegaSymbol (torusMomentum p) / 64 : ℝ) : ℂ)
  change (s : ℂ) * (∑ x, (blockAvg s N y x : ℂ) *
      (a * ((((s * N : ℕ) : ℂ) ^ 2)⁻¹ * exp (wavePhase p x * I)))) =
    (a * (aliasF s (torusMomentum q) k : ℂ)) * (((N : ℂ) ^ 2)⁻¹ * exp (wavePhase q y * I))
  rw [show (∑ x, (blockAvg s N y x : ℂ) *
      (a * ((((s * N : ℕ) : ℂ) ^ 2)⁻¹ * exp (wavePhase p x * I)))) =
        (a * (((s * N : ℕ) : ℂ) ^ 2)⁻¹) *
          ∑ x, (blockAvg s N y x : ℂ) * exp (wavePhase p x * I) from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring, hw]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr (NeZero.ne N)]

private theorem block_wave_transport {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (h : L = s * N) (hs : Odd s) (p : TorusSite L) (y : TorusSite N) :
    (s : ℂ) * (∑ x, ((blockAvg s N).submatrix id (castSite h) * smoothing L) y x *
      waveCoeff p x) = (blockSymbol s p : ℂ) * waveCoeff (foldMomentum p) y := by
  subst L
  simp only [Matrix.mul_apply, ofReal_sum, ofReal_mul, Finset.sum_mul, Matrix.submatrix_apply,
    id_eq, castSite]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum, mul_assoc] using block_wave hs p y

/-- The block sum sends the spin wave's gradient to the folded wave's gradient
with the real multiplier in paper line 4302. -/
public theorem spinBlockSum_waveCoeff (C : ObservationChain) (hb : Odd C.b)
    (j : ℕ) (hj : j ≤ C.M) (p : TorusSite (C.side 0)) (y : TorusSite (C.side j)) :
    ∑ x, (C.spinBlockSum j hj y x : ℂ) * waveCoeff p x =
      (blockSymbol ((C.b : ℝ) ^ j) p : ℂ) * waveCoeff (foldMomentum p) y := by
  have hell : C.extEll (0 + (j + 1)) / C.extEll 0 = (C.b : ℝ) ^ j := by
    rw [Nat.zero_add]
    simp only [ObservationChain.extEll, div_one]
  have h (x : TorusSite (C.side 0)) :
      C.spinBlockSum j hj y x = ((C.b : ℝ) ^ j) *
        (((blockAvg (C.b ^ j) (C.side j)).submatrix id
          (castSite (exports_spinSide_eq C j hj))) * smoothing (C.side 0)) y x := by
    change (C.extEll (0 + (j + 1)) / C.extEll 0) *
        C.meanMap 0 (j + 1) (by omega) (castSite (C.extSide_spins j).symm y) x = _
    rw [hell]
    exact congrArg (((C.b : ℝ) ^ j) * ·) (congrArg (fun A => A y x)
      (exports_spin_meanMap_eq C hb j hj))
  simp only [h, ofReal_mul, mul_assoc, ← Finset.mul_sum]
  simpa only [Nat.cast_pow, ofReal_pow, ofReal_natCast] using
    block_wave_transport (exports_spinSide_eq C j hj) (hb.pow (n := j)) p y

end Phi44.Proofs.S12Testing
