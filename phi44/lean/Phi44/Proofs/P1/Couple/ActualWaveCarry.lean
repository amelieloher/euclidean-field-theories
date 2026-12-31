module

public import Phi44.Proofs.P1.Couple.ActualCarry
public import Phi44.Proofs.P1.Couple.TorusCarry
import Phi44.Proofs.S1011.Cov.AliasGrid
import Phi44.Proofs.P1.Couple.TorusScale

/-! Apply the carry estimates at paper lines 3332–3336 to an arbitrary
momentum on the original spin torus. -/

namespace Phi44.Proofs

open Matrix MeasureTheory

private theorem cast_momentum {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    (p : TorusSite L) :
    momNorm (siteCast h p) = momNorm p ∧
      torusMomentum (siteCast h p) = torusMomentum p ∧ (siteCast h p = 0 ↔ p = 0) := by
  subst L'
  simp [siteCast]

private theorem cast_spin_operator {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L')
    (mass g : ℝ) (p : TorusSite L) :
    let S (N : ℕ) [NeZero N] := smoothing N * covariance_secondMoments (torusGibbs N mass g)
    (covariance_complexMatrix (S L) *ᵥ waveCoeff p) ∘ (siteCast h).symm =
      covariance_complexMatrix (S L') *ᵥ waveCoeff (siteCast h p) := by
  subst L'
  rfl

/-- The covariance transport on a spin wave has the two bounds needed for
the depth-uniform wave budget. -/
public theorem coupling_actual_carry_wave_bounds (hChain : LevelLawChain.Stmt)
    (hPlane : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b) (hQ : Even Q)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (m : ℕ) (hm : m ≤ M) (p : TorusSite (levelSide Q b M 0)) :
    let w := covariance_complexMatrix (couplingLevelCarry b Q M mass g m hm) *ᵥ waveCoeff p
    let a := Real.sqrt (∑ x, ‖w x‖ ^ 2)
    (m = 0 ∨ (b : ℝ) ^ m * momNorm p ≤ 2 → a ≤ (64 / 3) * (b : ℝ) ^ m) ∧
      (p ≠ 0 → a ≤ (256 / 3) / ((b : ℝ) ^ m * omegaSymbol (torusMomentum p))) := by
  intro w a
  let L := levelSide Q b M 0
  let N := levelSide Q b M m
  let s := b ^ m
  let h := covariance_levelSide_split b Q M m hm
  let e := siteCast h
  let l := e p
  let u := (covariance_aliasIndexEquiv s N).symm l
  let j := u.1
  let k := u.2
  have hl : covariance_aliasIndex (s := s) j k = l := by
    rw [← covariance_aliasIndexEquiv_apply]
    exact (covariance_aliasIndexEquiv s N).apply_symm_apply _
  have hEven : Even (s * N) := by
    rw [← h]
    exact hQ.mul_right _
  let C₀ := covariance_secondMoments (spinLaw b Q M mass g)
  let D := covariance_secondMoments (levelLaw b Q M mass g m)
  let B := smoothing L
  let T := blockAvg s N
  let up := covariance_complexMatrix (B * C₀) *ᵥ waveCoeff p
  have hw : w = covariance_complexMatrix D⁻¹ *ᵥ (covariance_complexMatrix T *ᵥ (up ∘ e.symm)) := by
    change covariance_complexMatrix (couplingLevelCarry b Q M mass g m hm) *ᵥ waveCoeff p = _
    rw [couplingLevelCarry, covariance_blockProduct_eq b Q M ho m hm]
    change (D⁻¹ * (T.submatrix id e * (B * C₀))).map Complex.ofRealHom *ᵥ waveCoeff p = _
    rw [Matrix.map_mul (f := Complex.ofRealHom), Matrix.map_mul (f := Complex.ofRealHom),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have he : (T.submatrix id e).map Complex.ofRealHom =
        (T.map Complex.ofRealHom).submatrix id e := rfl
    rw [he, Matrix.submatrix_mulVec_equiv]
    rfl
  have hup : up ∘ e.symm = covariance_complexMatrix (smoothing (s * N)) *ᵥ
      (covariance_complexMatrix (covariance_secondMoments (torusGibbs (s * N) mass g)) *ᵥ waveCoeff l) := by
    rw [Matrix.mulVec_mulVec]
    change _ = ((smoothing (s * N)).map Complex.ofRealHom *
      (covariance_secondMoments (torusGibbs (s * N) mass g)).map Complex.ofRealHom) *ᵥ waveCoeff l
    rw [← Matrix.map_mul (f := Complex.ofRealHom)]
    exact cast_spin_operator h mass g p
  obtain ⟨hlow, hhigh⟩ := coupling_level_carry_wave_bounds hChain hPlane hIR hg ho hmom m hm hEven j k
  rw [hl] at hlow hhigh
  obtain ⟨hmomEq, htorusEq, hne⟩ := cast_momentum h p
  have hnorm : momNorm l = momNorm p := hmomEq
  have htorus : torusMomentum l = torusMomentum p := htorusEq
  have hs : (s : ℝ) = (b : ℝ) ^ m := Nat.cast_pow _ _
  rw [hnorm, hs] at hlow
  rw [htorus, hs] at hhigh
  have ha : a = Real.sqrt (∑ x, ‖(covariance_complexMatrix D⁻¹ *ᵥ
      (covariance_complexMatrix T *ᵥ (covariance_complexMatrix (smoothing (s * N)) *ᵥ
        (covariance_complexMatrix (covariance_secondMoments (torusGibbs (s * N) mass g)) *ᵥ
          waveCoeff l)))) x‖ ^ 2) := by dsimp only [a]; rw [hw, hup]
  rw [ha]
  exact ⟨hlow, fun hp => hhigh (fun hz => hp (hne.mp hz))⟩

end Phi44.Proofs
