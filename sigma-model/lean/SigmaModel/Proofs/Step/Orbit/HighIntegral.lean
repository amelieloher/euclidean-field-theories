module

public import SigmaModel.Proofs.Step.Orbit.IntegralBudget
public import SigmaModel.Proofs.Step.OrbitDomination.Proof

/-! Integrating the operator bound for high derivatives of each short moved term
(L1820–L1824, L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open MeasureTheory MovedLongAux
open scoped Matrix

theorem high_integral_order {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G]
    [AddCommGroup G'] {n r m : ℕ} (X : StepOn 𝕜 n G G')
    (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (N t a b : ℝ) (V : Config G' n) (A : Fin m → G' → Skew n)
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hf : X.T.IsTermAt r X.u x Q E f N) (hm : m ≤ r) (ha : 0 ≤ a)
    (hgood : ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ, ‖Z‖ ≤ t →
      ‖iteratedFDeriv ℝ m
        (fun z => X.movedIntegrand x Q E f (rotateSpins A z V) Z) 0‖ ≤ a)
    (hbad : (∫ Z in {Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ | t < ‖Z‖},
      ‖iteratedFDeriv ℝ m
        (fun z => X.movedIntegrand x Q E f (rotateSpins A z V) Z) 0‖
        ∂X.noise n (X.regionOf x Q) ∅) ≤ b) :
    ContDiffAt ℝ r (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 ∧
    ‖iteratedFDeriv ℝ m (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0
      (fun i => Pi.single i 1)‖ ≤ a + b := by
  classical
  have hdiff := integral_derivatives X x Q E f V m A (r := r)
    (OrbitDomination.moved_domination X x Q hg hc hu hK hcap E f N hf V m A)
  refine ⟨hdiff.1, ?_⟩
  rw [(hdiff.2.2 m hm).2]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hv : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
          by_cases hij : j = i <;> simp [hij]
      _ = 1 := by simp
  apply (mul_le_of_le_one_right (norm_nonneg _) hv).trans
  apply (norm_integral_le_integral_norm _).trans
  exact integral_budget _ _ t a b ha (hdiff.2.2 m hm).1.norm hgood hbad

end SigmaModel.Orbit
