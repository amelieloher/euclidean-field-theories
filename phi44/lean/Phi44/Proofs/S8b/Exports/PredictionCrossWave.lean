module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S12.Tuned
public import Phi44.Proofs.S8b.Exports.PredictionMeanMap
public import Phi44.Proofs.S8b.Exports.Alias
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionForwardWave
import Phi44.Proofs.S8b.Exports.PredictionAsChain
import Phi44.Proofs.S8b.Exports.Smoothing
import Phi44.Proofs.S8b.Exports.WaveCovariance
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-!
# The wave pairing with the prediction

The coefficient of the selected fine wave in the alias sum gives
the cross moment in Proposition 8.22, paper line 2682.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal Classical

private theorem exports_cast_wave_eq {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (p : TorusSite N') (φ : TorusField N) :
    wave p (castField h φ) = wave (castSite h.symm p) φ := by
  subst N'
  rfl

private theorem exports_cast_integral_spin {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (mass g : ℝ) (F : TorusField N' → ℂ) :
    (∫ φ, F (castField h φ) ∂torusGibbs N mass g) = ∫ φ, F φ ∂torusGibbs N' mass g := by
  subst N'
  rfl

private theorem exports_cast_memLp_spin {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (mass g : ℝ) (F : TorusField N' → ℂ) :
    MemLp (fun φ => F (castField h φ)) 2 (torusGibbs N mass g) ↔
      MemLp F 2 (torusGibbs N' mass g) := by
  subst N'
  rfl

private theorem exports_extLaw_pull_memLp (C : ObservationChain) {i j : ℕ} (e : i = j)
    (F : TorusField (C.extSide j) → ℂ) :
    MemLp (fun φ => F (castField (congrArg C.extSide e) φ)) 2 (C.extLaw i) ↔
      MemLp F 2 (C.extLaw j) := by
  subst i
  rfl

private theorem exports_extLaw_pull_integral (C : ObservationChain) {i j : ℕ} (e : i = j)
    (F : TorusField (C.extSide i) → ℂ) :
    (∫ φ, F (castField (congrArg C.extSide e.symm) φ) ∂C.extLaw j) =
      ∫ φ, F φ ∂C.extLaw i := by
  subst i
  rfl

private theorem exports_cast_roundtrip {N L : ℕ} (h : N = L) (φ : TorusField L) :
    castField h (castField h.symm φ) = φ := by
  subst L
  rfl

private theorem exports_cast_site_roundtrip {N L : ℕ} (h : N = L) (p : TorusSite N) :
    castSite h.symm (castSite h p) = p := by
  subst L
  rfl

private theorem exports_cast_wave_dispersion {N L : ℕ} [NeZero N] [NeZero L] (h : N = L)
    (p : TorusSite N) : omegaSymbol (torusMomentum (castSite h p)) = omegaSymbol (torusMomentum p) := by
  subst L
  rfl

/-- Finite-volume cross moment of a spin wave and the observation
at an arbitrary retained level, in alias-sum form. -/
public theorem exports_predict_wave_pairing (hD : FlowDomain.Stmt) (hObs : ObservationPosterior.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (m : ℕ) (hm : m ≤ M)
    (hspin : ∀ i : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ i) 2 (spinLaw b Q M mass g))
    (hlev : ∀ i : TorusSite (levelSide Q b M m), MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g m))
    (j : TorusSite (levelSide Q b M m)) (p : TorusSite (levelSide Q b M 0)) :
    let C := depthChain b Q M mass g
    let hs : levelSide Q b M 0 = b ^ m * levelSide Q b M m := exports_spinSide_eq C m hm
    let X := wave p
    let V := (sqNorm (spinLaw b Q M mass g) X).toReal
    l2Inner (levelLaw b Q M mass g m) (predict b Q M mass g X m) (wave j) =
      ((b : ℂ) ^ m)⁻¹ * ∑ k : Fin 4 → Fin (b ^ m),
        if exportsAliasIndex j k = castSite hs p then
          (((aliasF (b ^ m) (torusMomentum j) k) *
            (1 - omegaSymbol (torusMomentum p) / 64) * V : ℝ) : ℂ) else 0 := by
  intro C hs X V
  have hmC : m ≤ C.M := hm
  have heC : 0 + (m + 1) ≤ C.M + 1 := by omega
  let h := exports_extSide_from_spin C m
  let v (ψ : TorusField (C.extSide (0 + (m + 1)))) := wave j (castField h.symm ψ)
  have hX : MemLp X 2 (spinLaw b Q M mass g) := by
    unfold X wave
    exact memLp_finsetSum _ fun i _ => ((hspin i).ofReal).const_mul _
  have hv : MemLp v 2 (C.extLaw (0 + (m + 1))) := by
    exact (exports_extLaw_pull_memLp C (Nat.zero_add (m + 1)) (wave j)).mpr
      (by unfold wave; exact memLp_finsetSum _ fun i _ => ((hlev i).ofReal).const_mul _)
  have hp := exports_chain_pairing hD (chainConsistency_of hD hObs) b Q M mass g hg 0 (m + 1)
    (by omega) X v hX hv
  have hpred := exports_predict_eq_spinsTo b Q M mass g X m hm
  let A (φ : TorusField (levelSide Q b M 0)) :=
    wave j (blockAvg (b ^ m) (levelSide Q b M m) *ᵥ
      (smoothing (b ^ m * levelSide Q b M m) *ᵥ castField hs φ))
  have hp₁ : (∫ φ, conj (X φ) * A φ ∂spinLaw b Q M mass g) =
      l2Inner (levelLaw b Q M mass g m) (predict b Q M mass g X m) (wave j) := by
    rw [hpred]
    unfold l2Inner
    calc
      _ = ∫ φ, conj (X φ) * C.condExpDown 0 (m + 1) heC v φ ∂C.extLaw 0 :=
        integral_congr_ae (ae_of_all _ fun φ =>
          congrArg (conj (X φ) * ·) (exports_forward_mean_from_spin C ho m hm j φ).symm)
      _ = ∫ ψ, conj (C.condExpUp 0 (m + 1) heC X ψ) * v ψ ∂C.extLaw (0 + (m + 1)) := hp
      _ = _ := by
        have hI := exports_extLaw_pull_integral C (Nat.zero_add (m + 1))
          (fun ψ => conj (C.condExpUp 0 (m + 1) heC X ψ) * v ψ)
        refine hI.symm.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
        change conj (C.spinsTo m hmC X φ) * wave j (castField h.symm (castField h φ)) =
          conj (C.spinsTo m hmC X φ) * wave j φ
        exact congrArg (fun ψ : TorusField (C.side m) =>
          conj (C.spinsTo m hmC X φ) * wave j ψ) (exports_cast_roundtrip h.symm φ)
  rw [← hp₁]
  let p' : TorusSite (b ^ m * levelSide Q b M m) := castSite hs p
  let s := b ^ m
  let N := levelSide Q b M m
  let μ := torusGibbs (s * N) mass g
  let w (k : Fin 4 → Fin s) := exportsAliasIndex j k
  let f (k : Fin 4 → Fin s) := aliasF s (torusMomentum j) k
  let B (q : TorusSite (s * N)) := 1 - omegaSymbol (torusMomentum q) / 64
  have hXcast (φ : TorusField (levelSide Q b M 0)) : wave p' (castField hs φ) = X φ := by
    rw [exports_cast_wave_eq]
    change wave (castSite hs.symm (castSite hs p)) φ = wave p φ
    exact congrArg (fun z => wave z φ) (exports_cast_site_roundtrip hs p)
  have hW : ∀ q : TorusSite (s * N), MemLp (wave q) 2 μ := by
    intro q
    apply (exports_cast_memLp_spin hs mass g _).mp
    simp only [exports_cast_wave_eq]
    unfold wave
    exact memLp_finsetSum _ fun i _ => ((hspin i).ofReal).const_mul _
  have hV : ((V : ℝ) : ℂ) = l2Inner μ (wave p') (wave p') := by
    have hself {L : ℕ} [NeZero L] {μ' : Measure (TorusField L)} {u : TorusField L → ℂ}
        (hu : MemLp u 2 μ') : l2Inner μ' u u = ((sqNorm μ' u).toReal : ℂ) := by
      rw [← exports_l2Inner_toLp hu hu, inner_self_eq_norm_sq_to_K, exports_sqNorm_eq_lpNorm_sq hu,
        ENNReal.toReal_ofReal (sq_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
      push_cast
      rfl
    rw [← hself hX, l2Inner, l2Inner]
    simpa only [spinLaw, μ, s, N, hXcast] using
      exports_cast_integral_spin hs mass g (fun φ => conj (wave p' φ) * wave p' φ)
  have hB : B p' = 1 - omegaSymbol (torusMomentum p) / 64 := by
    change 1 - omegaSymbol (torusMomentum (castSite hs p)) / 64 = _
    rw [exports_cast_wave_dispersion hs p]
  have hBock (φ : TorusField (s * N)) : wave j (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) =
      (s : ℂ)⁻¹ * ∑ k, (f k : ℂ) * (B (w k) : ℂ) * wave (w k) φ :=
    exports_wave_blockAvg_smoothing (s := s) ho.pow j φ
  calc
    _ = ∫ φ, conj (wave p' φ) *
        wave j (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) ∂μ := by
      have hh := exports_cast_integral_spin hs mass g (fun φ =>
        conj (wave p' φ) * wave j (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)))
      simpa only [A, spinLaw, μ, s, N, hXcast] using hh
    _ = (s : ℂ)⁻¹ * ∑ k, (f k : ℂ) * (B (w k) : ℂ) * l2Inner μ (wave p') (wave (w k)) := by
      simp only [hBock]
      let c (k : Fin 4 → Fin s) := (f k : ℂ) * (B (w k) : ℂ)
      have he (φ : TorusField (s * N)) :
          conj (wave p' φ) * ((s : ℂ)⁻¹ * ∑ k, c k * wave (w k) φ) =
            (s : ℂ)⁻¹ * ∑ k, c k * (conj (wave p' φ) * wave (w k) φ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      change (∫ φ, conj (wave p' φ) * ((s : ℂ)⁻¹ * ∑ k, c k * wave (w k) φ) ∂μ) = _
      simp_rw [he]
      have hconj : MemLp (fun φ => conj (wave p' φ)) 2 μ :=
        (hW p').congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable (hW p').aestronglyMeasurable)
          (ae_of_all _ fun φ => (Complex.norm_conj (wave p' φ)).symm)
      have hI (k : Fin 4 → Fin s) : Integrable
          (fun φ : TorusField (s * N) => c k * (conj (wave p' φ) * wave (w k) φ)) μ :=
        (hconj.integrable_mul (hW (w k))).const_mul _
      rw [integral_const_mul, integral_finsetSum _ (fun k _ => hI k)]
      simp_rw [integral_const_mul]
      rfl
    _ = _ := by
      rw [Nat.cast_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ = if w k = p' then (((f k * (1 - omegaSymbol (torusMomentum p) / 64) * V : ℝ)) : ℂ) else 0
      split_ifs with hk
      · have hk' : w k = p' := hk
        rw [hk', hB, ← hV]
        push_cast
        rfl
      · have hk' : w k ≠ p' := hk
        have hz : l2Inner μ (wave p') (wave (w k)) = 0 :=
          exports_wave_orthogonal (gibbsEnergy (s * N) mass g)
            (exports_gibbsEnergy_translate mass g) (Ne.symm hk') (hW p') (hW (w k))
        rw [hz, mul_zero]

end Phi44.Proofs
