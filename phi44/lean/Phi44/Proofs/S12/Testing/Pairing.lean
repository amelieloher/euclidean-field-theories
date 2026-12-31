module

public import Phi44.Defs.S12.Setup
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionForwardWave
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Conditional expectation pairings in the tested equation, paper lines 4314 and 4349–4351. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.S12Testing

private theorem cast_memLp (C : ObservationChain) {i j : ℕ} (e : i = j)
    (F : TorusField (C.extSide j) → ℂ) :
    MemLp (fun φ => F (castField (congrArg C.extSide e) φ)) 2 (C.extLaw i) ↔
      MemLp F 2 (C.extLaw j) := by
  subst i
  rfl

private theorem cast_integral (C : ObservationChain) {i j : ℕ} (e : i = j)
    (F : TorusField (C.extSide i) → ℂ) :
    (∫ φ, F (castField (congrArg C.extSide e.symm) φ) ∂C.extLaw j) =
      ∫ φ, F φ ∂C.extLaw i := by
  subst i
  rfl

private theorem cast_roundtrip {N L : ℕ} (h : N = L) (φ : TorusField L) :
    castField h (castField h.symm φ) = φ := by
  subst L
  rfl

/-- The forward conditional expectation with the retained-level field as input. -/
@[expose] public noncomputable def forwardFromLevel (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    (f : TorusField (C.side j) → ℂ) : TorusField (C.side 0) → ℂ :=
  C.condExpDown 0 (j + 1) (by omega) fun ψ => f (castField (C.extSide_spins j) ψ)

public theorem pairing_symm {N : ℕ} (μ : Measure (TorusField N)) (f g : TorusField N → ℂ) :
    l2Inner μ f g = conj (l2Inner μ g f) := by
  unfold l2Inner
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by
    change conj (f φ) * g φ = conj (conj (g φ) * f φ)
    rw [map_mul, Complex.conj_conj, mul_comm]

/-- Pull a pairing at the retained level back to the spins. -/
public theorem spinsTo_pairing (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {F : TorusField (C.side 0) → ℂ} {f : TorusField (C.side j) → ℂ},
      MemLp F 2 (C.extLaw 0) → MemLp f 2 (C.extLaw (j + 1)) →
      l2Inner (C.extLaw (j + 1)) f (C.spinsTo j hj F) =
        l2Inner (C.extLaw 0) (forwardFromLevel C j hj f) F := by
  intro C F f hF hf
  let h := C.extSide_spins j
  let f' (ψ : TorusField (C.extSide (0 + (j + 1)))) := f (castField h ψ)
  have he : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  have hf' : MemLp f' 2 (C.extLaw (0 + (j + 1))) :=
    (cast_memLp C (Nat.zero_add (j + 1)) f).mpr hf
  have hp := exports_chain_pairing hD hC b Q M mass g hg 0 (j + 1) he F f' hF hf'
  change l2Inner (gibbsLaw (C.H j)) f (C.spinsTo j hj F) =
    l2Inner (torusGibbs (C.side 0) C.mass C.g) (forwardFromLevel C j hj f) F
  rw [pairing_symm _ f, pairing_symm _ (forwardFromLevel C j hj f)]
  congr 1
  unfold l2Inner
  change _ = ∫ φ, conj (F φ) * C.condExpDown 0 (j + 1) he f' φ ∂C.extLaw 0
  rw [hp]
  rw [← cast_integral C (Nat.zero_add (j + 1))]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  change conj (C.spinsTo j hj F φ) * f φ =
    conj (C.spinsTo j hj F φ) * f (castField h (castField h.symm φ))
  rw [cast_roundtrip]

/-- The reverse conditional expectation has finite square norm at the retained level. -/
public theorem spinsTo_memLp (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ {F : TorusField (C.side 0) → ℂ}, MemLp F 2 (C.extLaw 0) →
      MemLp (C.spinsTo j hj F) 2 (C.extLaw (j + 1)) := by
  intro C F hF
  have he : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  exact (cast_memLp C (Nat.zero_add (j + 1)).symm _).mpr
    (exports_condExpUp_memLp hD hC b Q M mass g hg 0 (j + 1) he F hF).1

private theorem cast_wave {N L : ℕ} [NeZero N] [NeZero L] (h : N = L)
    (p : TorusSite L) (φ : TorusField N) :
    wave p (castField h φ) = wave (castSite h.symm p) φ := by
  subst L
  rfl

/-- Orthogonality to each spin gives orthogonality to the wave at the retained level. -/
public theorem spinsTo_orthogonal_wave (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (k : TorusSite (C.side j)) {W : TorusField (C.side 0) → ℂ},
      MemLp (wave k) 2 (C.extLaw (j + 1)) → MemLp W 2 (C.extLaw 0) →
      (∀ s : TorusSite (C.side 0), MemLp (fun φ => (φ s : ℂ)) 2 (C.extLaw 0)) →
      OrthogonalToSpins (C.extLaw 0) W →
      l2Inner (C.extLaw (j + 1)) (wave k) (C.spinsTo j hj W) = 0 := by
  intro C k W hk hW hspin hperp
  refine (spinsTo_pairing hD hC hg j hj hW hk).trans ?_
  let e := C.extSide_spins j
  have he : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  let p := castSite e.symm k
  let A := C.meanMap 0 (j + 1) he
  have hh (φ : TorusField (C.side 0)) :
      forwardFromLevel C j hj (wave k) φ = wave p (A *ᵥ φ) := by
    unfold forwardFromLevel
    simp_rw [cast_wave e k]
    exact exports_forward_mean_wave C 0 (j + 1) he p φ
  have hh' (φ : TorusField (C.side 0)) :
      wave p (A *ᵥ φ) = ∑ s, (∑ y, waveCoeff p y * (A y s : ℂ)) * (φ s : ℂ) := by
    simp only [wave, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
  change l2Inner (torusGibbs (C.side 0) C.mass C.g) (forwardFromLevel C j hj (wave k)) W = 0
  unfold l2Inner
  simp only [hh, hh']
  let a (s : TorusSite (C.side 0)) : ℂ := conj (∑ y, waveCoeff p y * (A y s : ℂ))
  have ha (φ : TorusField (C.side 0)) :
      conj (∑ s, (∑ y, waveCoeff p y * (A y s : ℂ)) * (φ s : ℂ)) * W φ =
        ∑ s, a s * (φ s : ℂ) * W φ := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, Complex.conj_ofReal]
  simp only [ha]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro s _
    simp only [mul_assoc, integral_const_mul]
    have hz := hperp s
    unfold l2Inner at hz
    simp only [Complex.conj_ofReal] at hz
    change a s * (∫ φ, (φ s : ℂ) * W φ ∂C.extLaw 0) = 0
    rw [hz, mul_zero]
  · exact fun s _ => by
      rw [show (fun φ => a s * (φ s : ℂ) * W φ) =
        (fun φ => a s * ((φ s : ℂ) * W φ)) from funext fun _ => mul_assoc _ _ _]
      exact ((hspin s).integrable_mul hW).const_mul (a s)

end Phi44.Proofs.S12Testing
