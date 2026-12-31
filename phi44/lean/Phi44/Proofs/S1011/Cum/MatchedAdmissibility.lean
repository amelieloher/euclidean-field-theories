module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Defs.S1011.TwoTori
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S1011.Cum.PrimeEnergy
import Phi44.Proofs.S1011.Qdiff.MatchedStep

/-!
# Admissibility of the matched tuned windows

The two admissible energies in (H1) of Lemma 11.7, paper lines 3688–3690.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

/-- Transport the window on the smaller torus to the common side and
use the mass schedule of the larger torus. -/
theorem prime_window {D : TunedSetup} {g L W : ℝ} (T : TunedFlow D g) {M i : ℕ}
    (hM : 1 ≤ M) (hi : 1 ≤ i) {a : AdmConstants} {r : ℝ}
    (h : InWindow D.b (i - 1) (D.levSide (M - 1) (i - 1)) a
      (schedAt D.b (M - 1) D.θ (i - 1)) L W g 0
      (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1)) (primeNu T M i) r (primeG T M i)) :
    InWindow D.b (i - 1) (D.levSide M i) a (schedAt D.b M D.θ i) L W g 0
      (primeEnergy T M i) (primeNu T M i) r (primeG T M i) := by
  rw [schedAt_prime _ _ _ _ hM hi] at h
  rw [primeEnergy, dite_eq_left hi]
  exact Phi44.Proofs.qdiff_transport_window (prime_side_eq D.Q D.b M i hi) h

/-- The base derivative bounds transport with the field space. -/
theorem prime_admBase {D : TunedSetup} {g size : ℝ} (T : TunedFlow D g) {M i : ℕ}
    (hM : 1 ≤ M) (hi : 1 ≤ i) {a : AdmConstants}
    (h : AdmBase a D.b (i - 1) (D.levSide (M - 1) (i - 1)) size
      (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1))
      (primeNu T M i) (schedAt D.b (M - 1) D.θ (i - 1))) :
    AdmBase a D.b (i - 1) (D.levSide M i) size
      (primeEnergy T M i) (primeNu T M i) (schedAt D.b M D.θ i) := by
  have move {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ)
      (ν t : ℝ) (hh : AdmBase a D.b (i - 1) N size H ν t) :
      AdmBase a D.b (i - 1) N' size (transportEnergy e H) ν t := by
    subst N'
    exact hh
  rw [schedAt_prime _ _ _ _ hM hi] at h
  rw [primeEnergy, dite_eq_left hi]
  exact move (prime_side_eq D.Q D.b M i hi) _ _ _ h

/-- The unprimed energy enters at its native level. On the common
side the primed precision can be changed at the cost of the same-stiffness
precision discrepancy. -/
theorem matched_step_admissible {D : TunedSetup} {g L W ε₀ δ : ℝ} (T : TunedFlow D g)
    {M i : ℕ} (hM : 1 ≤ M) (hi : 1 ≤ i) {a : AdmConstants} {r r' : ℝ}
    (hA : InWindow D.b i (D.levSide M i) a (schedAt D.b M D.θ i) L W g 0
      (flowEnergy D.b D.Q M (T.lam M) g i) (T.nu M i) r (T.coup M i))
    (hA₀ : AdmBase a D.b i (D.levSide M i) (L * Real.sqrt (T.coup M i))
      (flowEnergy D.b D.Q M (T.lam M) g i) (T.nu M i) (schedAt D.b M D.θ i))
    (hB : InWindow D.b (i - 1) (D.levSide (M - 1) (i - 1)) a
      (schedAt D.b (M - 1) D.θ (i - 1)) L W g 0
      (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1)) (primeNu T M i) r' (primeG T M i))
    (hB₀ : AdmBase a D.b (i - 1) (D.levSide (M - 1) (i - 1)) (L * Real.sqrt (primeG T M i))
      (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1))
      (primeNu T M i) (schedAt D.b (M - 1) D.θ (i - 1)))
    (ht : schedAt D.b M D.θ i ≤ a.θ / (D.b : ℝ) ^ 2)
    (hδ : 0 ≤ δ) (hε₀ : ε₀ ≤ 1) (hΛ : 0 ≤ a.Λ') (hς : 0 ≤ a.ς)
    (hεA : L * Real.sqrt (T.coup M i) ≤ ε₀)
    (hεB : L * Real.sqrt (primeG T M i) + δ ≤ ε₀)
    (hcov : ∀ x y, |(refCov D.b i (D.levSide M i) (primeNu T M i) (schedAt D.b M D.θ i))⁻¹ x y -
        (refCov D.b (i - 1) (D.levSide M i) (primeNu T M i) (schedAt D.b M D.θ i))⁻¹ x y| ≤
          δ * Real.exp (-a.ϱ' * torusDist x y)) :
    IsChainEnergy a D.b i (D.levSide M i) ε₀ (flowEnergy D.b D.Q M (T.lam M) g i) ∧
      IsChainEnergy a D.b i (D.levSide M i) ε₀ (primeEnergy T M i) := by
  have hb₀ := prime_admBase T hM hi hB₀
  have hb := prime_window T hM hi hB
  have hcov' (x y : TorusSite (D.levSide M i)) := (abs_sub_comm _ _).trans_le (hcov x y)
  have hs := stepAdmissible_change_level a (primeEnergy T M i) (primeNu T M i) (schedAt D.b M D.θ i)
    (L * Real.sqrt (primeG T M i)) δ hb.2.1 hb₀ ht hδ (hεB.trans hε₀) hΛ hς hcov'
  exact ⟨Or.inl ⟨_, hεA, hA.2.1, _, _, ht, hA₀⟩, Or.inl ⟨_, hεB, hs⟩⟩

end Phi44.Proofs.Cum
