module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S12.Forward
import Phi44.Proofs.S12.Chain
public import Phi44.Proofs.S8b.Exports.PredictionMeanMap
import Phi44.Proofs.S8b.Exports.Wave
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Forward expectation of a wave

A linear wave ignores the centered Gaussian noise in the observation
chain of Proposition 8.22, paper line 2618.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem exports_integral_wave_gaussian {N : ℕ} [NeZero N] (j : TorusSite N)
    (u : TorusField N) (S : Matrix (TorusSite N) (TorusSite N) ℝ) :
    (∫ z, wave j (u + WithLp.ofLp z) ∂multivariateGaussian 0 S) = wave j u := by
  let L : EuclideanSpace ℝ (TorusSite N) →L[ℝ] ℂ :=
    ∑ x, waveCoeff j x • Complex.ofRealCLM.comp (EuclideanSpace.proj x)
  have hc : ∀ z, L z = wave j (WithLp.ofLp z) := by
    intro z
    simp only [L, wave, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rfl
  have hi : Integrable (fun z => z) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have hL : Integrable (fun z => L z) (multivariateGaussian 0 S) := L.integrable_comp hi
  simp_rw [wave_add, ← hc]
  rw [integral_add (integrable_const _) hL, integral_const, probReal_univ, one_smul,
    L.integral_comp_comm hi, integral_id_multivariateGaussian, map_zero, add_zero]

/-- On a wave, the composed forward law applies only its linear mean map. -/
public theorem exports_forward_mean_wave (C : ObservationChain) (e d : ℕ) (h : e + d ≤ C.M + 1)
    (j : TorusSite (C.extSide (e + d))) (φ : TorusField (C.extSide e)) :
    C.condExpDown e d h (wave j) φ = wave j (C.meanMap e d h *ᵥ φ) := by
  obtain ⟨S, _, _, hS⟩ := liftLaw C e d h
  rw [ObservationChain.condExpDown, hS φ]
  rw [integral_map (by fun_prop) ((exports_wave_contDiff j).continuous.aestronglyMeasurable)]
  exact exports_integral_wave_gaussian j _ S

private theorem exports_castField_mulVec {N N' L : ℕ} [NeZero N] [NeZero N'] [NeZero L] (h : N = N')
    (A : Matrix (TorusSite N') (TorusSite L) ℝ) (φ : TorusField L) :
    castField h.symm (A *ᵥ φ) = A.submatrix (castSite h) id *ᵥ φ := by
  subst N'
  rfl

private theorem exports_cast_block_apply {N L P : ℕ} [NeZero N] [NeZero L] [NeZero P] (h : L = P)
    (A : Matrix (TorusSite N) (TorusSite P) ℝ) (v : TorusField L) :
    A.submatrix id (castSite h) *ᵥ v = A *ᵥ castField h v := by
  subst P
  rfl

/-- At a retained level, the forward mean of the wave is the wave of the
centered block average of the smoothed spin field. -/
public theorem exports_forward_mean_from_spin (C : ObservationChain) (ho : Odd C.b)
    (m : ℕ) (hm : m ≤ C.M) (p : TorusSite (C.side m)) (φ : TorusField (C.side 0)) :
    let h := exports_extSide_from_spin C m
    let hs := exports_spinSide_eq C m hm
    C.condExpDown 0 (m + 1) (by omega)
        (fun ψ => wave p (castField h.symm ψ)) φ =
      wave p (blockAvg (C.b ^ m) (C.side m) *ᵥ
        (smoothing (C.b ^ m * C.side m) *ᵥ castField hs φ)) := by
  intro h hs
  have hw {P Q : ℕ} [NeZero P] [NeZero Q] (h' : P = Q) (j : TorusSite P) (ψ : TorusField Q) :
      wave j (castField h'.symm ψ) = wave (castSite h' j) ψ := by
    subst Q
    rfl
  simp_rw [hw h p]
  change C.condExpDown 0 (m + 1) (by omega) (wave (castSite h p)) φ = _
  have hh := exports_forward_mean_wave C 0 (m + 1) (by omega) (castSite h p) φ
  rw [hh, ← hw h p]
  have hcast := exports_castField_mulVec h (C.meanMap 0 (m + 1) (by omega)) φ
  rw [hcast, exports_spin_meanMap_eq C ho m hm]
  change wave p (((blockAvg (C.b ^ m) (C.side m)).submatrix id (castSite hs) *
    smoothing (C.side 0)) *ᵥ φ) = _
  rw [← mulVec_mulVec, exports_cast_block_apply hs]
  congr 1
  have he {L L' : ℕ} [NeZero L] [NeZero L'] (h' : L = L') (z : TorusField L) :
      castField h' (smoothing L *ᵥ z) = smoothing L' *ᵥ castField h' z := by
    subst L'
    rfl
  rw [he]

end Phi44.Proofs
