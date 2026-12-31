module

public import Phi44.Proofs.S1314.LocalApprox.BoxFlow
public import Phi44.Proofs.S1314.LocalApprox.Variation

/-!
Comparison of the torus and box walk masses, using (e.compare) at paper
lines 4479–4482 and 4983.
-/

public section

open Set
open scoped NNReal

namespace Phi44.Proofs.LocalApprox

open TorusRev

private theorem sum_projected_box {L : ℕ} [NeZero L] (ρ : ℕ) (u : Field) :
    (∑ x : TorusSite L, ∑ z ∈ box ρ, if toTorusSite L z = x then u z else 0) =
      ∑ z ∈ box ρ, u z := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The pathwise error of the sums of first variations is bounded by the
walk integral of the difference of the two onsite potentials on the inner box,
plus the exit term. -/
theorem torusWalkMass_sub_boxWalkMass_le (hwalk : WalkBounds.Stmt)
    {L : ℕ} [NeZero L] {ρ k : ℕ} (hL : 2 * ρ + 2 < L) (hk : k ≤ ρ)
    (m mb g : ℝ) (hg : 0 ≤ g) (a : TorusE L) (ab : BoxE (box ρ))
    (w : Wiener.WienerPath (TorusSite L)) (wb : BoxDriver ρ) (t : ℝ≥0) :
    let V (s : ℝ) (x : TorusSite L) := m + 3 * g * (torusPath m g hg s.toNNReal a w) x ^ 2
    let Vb (s : ℝ) (z : Site) := mb + 3 * g * boxFlow ρ mb g hg ab wb s z ^ 2
    |torusWalkMass m g hg t a w - boxWalkMass ρ mb g hg ab wb t| ≤
      Real.exp ((|m| + |mb|) * t) *
        ((∫ s in (0 : ℝ)..(t : ℝ), ∑ z ∈ (box ρ).filter (fun z => siteDistOne z 0 ≤ k),
          walkKernel s z * |V s (toTorusSite L z) - Vb s z|) + 2 * expTail t k) := by
  classical
  let V (s : ℝ) (x : TorusSite L) := m + 3 * g * (torusPath m g hg s.toNNReal a w) x ^ 2
  let Vb (s : ℝ) (z : Site) := mb + 3 * g * boxFlow ρ mb g hg ab wb s z ^ 2
  have hc : Continuous (fun s : ℝ => torusPath m g hg s.toNNReal a w) :=
    (Infra.gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) a (Real.sqrt 2 • w)).continuous.comp continuous_real_toNNReal
  have hcV (x : TorusSite L) : Continuous (fun s => V s x) :=
    continuous_const.add (continuous_const.mul
      (((PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).comp hc).pow 2))
  have hcVb (z : Site) : Continuous (fun s => Vb s z) :=
    continuous_const.add (continuous_const.mul ((continuous_boxFlow ρ mb g hg ab wb z).pow 2))
  have hb : ∀ t x, m ≤ V t x := fun t x => le_add_of_nonneg_right (by positivity)
  have hbb : ∀ t z, mb ≤ Vb t z := fun t z => le_add_of_nonneg_right (by positivity)
  have h := hwalk.2.2.2 L ρ k hL hk m mb V (torusVariation m g hg a w)
    Vb (boxVariation ρ mb g hg ab wb) hcV hb (isTorusWalkSolution_torusVariation m g hg a w)
    hcVb hbb (isBoxWalkSolution_boxVariation ρ mb g hg ab wb) t t.2
  refine le_trans ?_ h
  rw [torusWalkMass_eq_sum, boxWalkMass, ← sum_projected_box (L := L), ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

end Phi44.Proofs.LocalApprox
