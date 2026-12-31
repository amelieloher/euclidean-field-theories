module

public import SigmaModel.Defs.Lift.Square
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-! Translated path estimate for counting norms on quotient lattices, L4121–L4124. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.LiftMomentDerivativeAux

open Bg Bg.PathGeometry
open Classical
noncomputable section

variable {Ω G : Type} [MeasurableSpace Ω] [Fintype G] [AddCommGroup G]
variable (μ : Measure Ω) (p : ℝ) (T : Periods G) (a : G → Ω → ℝ)

private theorem oriented_step_bound (r : G) (u : Fin 2 × Bool) :
    MixedNorm.squareNorm μ p (fun x ω => a (x + r + T.proj (signedStep u)) ω -
      a (x + r) ω) ≤ MixedNorm.squareNorm μ p (liftSpatialGrad T.step a) := by
  obtain ⟨j, b⟩ := u
  let d := liftSpatialGrad T.step a
  have hs (v : G) : (∑ x : G, lpNorm (d (x + v, j)) (ENNReal.ofReal p) μ ^ 2) ≤
      ∑ e, lpNorm (d e) (ENNReal.ofReal p) μ ^ 2 := by
    rw [show (∑ x : G, lpNorm (d (x + v, j)) (ENNReal.ofReal p) μ ^ 2) =
      ∑ x : G, lpNorm (d (x, j)) (ENNReal.ofReal p) μ ^ 2 from
      Equiv.sum_comp (Equiv.addRight v) (fun x : G =>
        lpNorm (d (x, j)) (ENNReal.ofReal p) μ ^ 2)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro x _
    exact Finset.single_le_sum (f := fun k : Fin 2 =>
      lpNorm (d (x, k)) (ENNReal.ofReal p) μ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  unfold MixedNorm.squareNorm
  apply Real.sqrt_le_sqrt
  cases b
  · have he (x : G) : (fun ω => a (x + r + T.proj (signedStep (j, false))) ω -
        a (x + r) ω) = -d (x + (r - T.step j), j) := by
      funext ω
      simp only [d, liftSpatialGrad, signedStep, Bool.false_eq_true, ite_false, map_neg,
        show latticeStep j = unitStep j from rfl, Pi.neg_apply]
      rw [show x + (r - T.step j) + T.step j = x + r by abel,
        show x + (r - T.step j) = x + r + -T.step j by abel]
      change a (x + r + -T.step j) ω - a (x + r) ω = _
      ring
    simp_rw [he, lpNorm_neg]
    exact hs (r - T.step j)
  · have he (x : G) : (fun ω => a (x + r + T.proj (signedStep (j, true))) ω -
        a (x + r) ω) = d (x + r, j) := by
      rfl
    simp_rw [he]
    exact hs r

/-- All translated chords are bounded in counting norm by their shortest graph length
times the forward-gradient counting norm. -/
theorem translated_chord (hp : 1 ≤ p) (hm : ∀ x, MemLp (a x) (ENNReal.ofReal p) μ)
    (z : G) :
    MixedNorm.squareNorm μ p (fun x ω => a (x + z) ω - a x ω) ≤
      (T.graphDist 0 z : ℝ) * MixedNorm.squareNorm μ p (liftSpatialGrad T.step a) := by
  obtain ⟨v, hv, hd⟩ := ObsLoads.graphDist_witness T 0 z
  rw [sub_zero] at hv
  let N := (coordinatePath v).length
  have hN : N = T.graphDist 0 z := by
    dsimp [N]
    rw [← hd, length_coordinatePath]
    rfl
  let F (j : Fin N) (x : G) (ω : Ω) :=
    a (x + T.proj (pathOffset v (j.val + 1))) ω - a (x + T.proj (pathOffset v j)) ω
  have hF (j : Fin N) (x : G) : MemLp (F j x) (ENNReal.ofReal p) μ := (hm _).sub (hm _)
  have he : (fun x ω => a (x + z) ω - a x ω) = ∑ j, F j := by
    funext x ω
    simp only [Finset.sum_apply]
    let f (k : ℕ) := a (x + T.proj (pathOffset v k)) ω
    change _ = ∑ j : Fin N, (fun k : ℕ => f (k + 1) - f k) j.val
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k + 1) - f k)]
    rw [Finset.sum_range_sub (f := f)]
    simp only [f, offset_zero, map_zero, add_zero]
    rw [show N = (coordinatePath v).length from rfl, offset_end, hv]
  rw [he]
  calc
    _ ≤ ∑ j, MixedNorm.squareNorm μ p (F j) :=
      MixedNorm.proof.1 Ω G (Fin N) ℝ μ p F hp hF
    _ ≤ ∑ _j : Fin N, MixedNorm.squareNorm μ p (liftSpatialGrad T.step a) := by
      apply Finset.sum_le_sum
      intro j _
      unfold F
      rw [offset_succ v j, map_add]
      simp_rw [← add_assoc]
      exact oriented_step_bound μ p T a (T.proj (pathOffset v j)) ((coordinatePath v).get j)
    _ = _ := by simp [hN, nsmul_eq_mul]

end
end SigmaModel.LiftMomentDerivativeAux
