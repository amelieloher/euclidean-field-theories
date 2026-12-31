module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionForwardWave
import Phi44.Proofs.S12.Exist.Sobolev

/-! The prediction of a spin-orthogonal function is perpendicular to
the level wave, as required at line 4385. -/

public section

open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.S12Step

private theorem spin_orthogonal_linear {L N : ℕ} [NeZero L] [NeZero N]
    {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (hF : MemLp F 2 μ) (hspins : ∀ x : TorusSite L, MemLp (fun φ => (φ x : ℂ)) 2 μ)
    (horth : OrthogonalToSpins μ F) (A : Matrix (TorusSite N) (TorusSite L) ℝ) (p : TorusSite N) :
    (∫ φ, conj (F φ) * wave p (A *ᵥ φ) ∂μ) = 0 := by
  have he (φ : TorusField L) : conj (F φ) * wave p (A *ᵥ φ) =
      ∑ y, ∑ x, (waveCoeff p y * (A y x : ℂ)) * (conj (F φ) * (φ x : ℂ)) := by
    simp only [wave, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hi (y : TorusSite N) (x : TorusSite L) :
      Integrable (fun φ => (waveCoeff p y * (A y x : ℂ)) * (conj (F φ) * (φ x : ℂ))) μ :=
    (S12Exist.integrableL2Inner hF (hspins x)).const_mul _
  have hx (x : TorusSite L) : (∫ φ, conj (F φ) * (φ x : ℂ) ∂μ) = 0 := by
    have hh := congrArg (starRingEnd ℂ) (horth x)
    unfold l2Inner at hh
    rw [← integral_conj] at hh
    simpa only [map_mul, starRingEnd_apply, star_star, mul_comm, Complex.conj_ofReal, map_zero] using hh
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ => hi y x)]
  apply Finset.sum_eq_zero
  intro y _
  rw [integral_finsetSum _ (fun x _ => hi y x)]
  exact Finset.sum_eq_zero fun x _ => by rw [integral_const_mul, hx, mul_zero]

theorem spinsTo_wave_orthogonal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (F : TorusField (C.side 0) → ℂ) (p : TorusSite (C.side j)),
      MemLp F 2 (C.extLaw 0) → OrthogonalToSpins (C.extLaw 0) F →
      (∀ x : TorusSite (C.side 0), MemLp (fun φ => (φ x : ℂ)) 2 (C.extLaw 0)) →
      MemLp (wave p) 2 (C.extLaw (j + 1)) →
      l2Inner (C.extLaw (j + 1)) (wave p) (C.spinsTo j hj F) = 0 := by
  intro C F p hF horth hspins hY
  let ie : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  let c := congrArg C.extSide (Nat.zero_add (j + 1))
  let p' := castSite c.symm p
  have hy : MemLp (wave p') 2 (C.extLaw (0 + (j + 1))) := by
    have aux {e n : ℕ} (a : e = n) (p : TorusSite (C.extSide n))
        (hp : MemLp (wave p) 2 (C.extLaw n)) :
        MemLp (wave (castSite (congrArg C.extSide a).symm p)) 2 (C.extLaw e) := by
      subst n
      exact hp
    exact aux (Nat.zero_add (j + 1)) p hY
  have hh := exports_chain_pairing hD hCons b Q M mass g hg 0 (j + 1) ie F (wave p') hF hy
  have hh' : (∫ φ, conj (F φ) * C.condExpDown 0 (j + 1) ie (wave p') φ ∂C.extLaw 0) =
      ∫ ψ, conj (C.condExpUp 0 (j + 1) ie F ψ) * wave p' ψ ∂C.extLaw (0 + (j + 1)) := hh
  simp_rw [exports_forward_mean_wave] at hh'
  have hzero := spin_orthogonal_linear hF hspins horth (C.meanMap 0 (j + 1) ie) p'
  have aux {e n : ℕ} (h : e = n) (p : TorusSite (C.extSide n))
      (U : TorusField (C.extSide e) → ℂ)
      (h0 : (∫ ψ, conj (U ψ) * wave (castSite (congrArg C.extSide h).symm p) ψ ∂C.extLaw e) = 0) :
      l2Inner (C.extLaw n) (wave p) (fun ψ => U (castField (congrArg C.extSide h).symm ψ)) = 0 := by
    subst n
    unfold l2Inner
    have h1 := congrArg (starRingEnd ℂ) h0
    rw [← integral_conj] at h1
    simpa only [castSite, castField, map_mul, starRingEnd_apply, star_star, mul_comm, map_zero] using h1
  exact aux (Nat.zero_add (j + 1)) p (C.condExpUp 0 (j + 1) ie F) (hh'.symm.trans hzero)

end Phi44.Proofs.S12Step
