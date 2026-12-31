module

public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Envelope

/-!
# Invariance of the Gaussian inverse under projection of its argument

L3293–L3302 and L3358. Ambient normal coordinates may be carried
by the auxiliary Gaussian and ignored by the potential and the test.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.SpinDivergence

open Bg

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem g0_translate_invariant (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (a : I → ℝ) (ha : ∀ (z : I → ℝ) (t : ℝ), f (z + t • a) = f z) :
    ∀ (z : I → ℝ) (t : ℝ) (i : I), gaussianG0 P m f (z + t • a) i = gaussianG0 P m f z i := by
  intro z t i
  unfold gaussianG0
  apply integral_congr_ae
  filter_upwards with θ
  apply integral_congr_ae
  filter_upwards with w
  congr 1
  have he : gaussianAngle m (z + t • a) w θ =
      gaussianAngle m z w θ + (Real.cos θ * t) • a := by
    simp only [GaussianInverse.angle_eq, add_sub_right_comm, smul_add, smul_smul]
    abel
  rw [he, ha]

private theorem coordDeriv_translate_invariant (W : (I → ℝ) → ℝ) (hW : Differentiable ℝ W)
    (a : I → ℝ) (ha : ∀ (z : I → ℝ) (t : ℝ), W (z + t • a) = W z) :
    ∀ (z : I → ℝ) (t : ℝ) (i : I), coordDeriv i W (z + t • a) = coordDeriv i W z := by
  intro z t i
  have hd := (hW (z + t • a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (t • a))
  have he : W ∘ (fun x => x + t • a) = W := funext fun x => ha x t
  simp only [id_eq] at hd
  rw [he] at hd
  have hf := hd.unique (hW z).hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id, coordDeriv] using
    congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) hf

/-- Translation invariance in a normal direction is preserved by all terms of
the Neumann series, independently of the covariance and mean. -/
theorem spin_inverse_translate_invariant (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hW : Differentiable ℝ W)
    (a : I → ℝ)
    (hWa : ∀ (z : I → ℝ) (t : ℝ), W (z + t • a) = W z)
    (hfa : ∀ (z : I → ℝ) (t : ℝ), f (z + t • a) = f z)
    (J : ℕ) :
    ∀ (z : I → ℝ) (t : ℝ) (i : I),
      spinInverse P m W f J (z + t • a) i = spinInverse P m W f J z i := by
  let T := spinInverseStep P m W
  have hterm (h : ℕ) : ∀ (z : I → ℝ) (t : ℝ), (T^[h] f) (z + t • a) = (T^[h] f) z := by
    induction h with
    | zero => exact hfa
    | succ h ih =>
      intro z t
      simp only [Function.iterate_succ_apply']
      change -(∑ i, coordDeriv i W (z + t • a) *
        gaussianG0 P m (T^[h] f) (z + t • a) i) =
        -(∑ i, coordDeriv i W z * gaussianG0 P m (T^[h] f) z i)
      simp_rw [coordDeriv_translate_invariant W hW a hWa z t,
        g0_translate_invariant P m _ a ih z t]
  intro z t i
  unfold spinInverse
  apply Finset.sum_congr rfl
  intro h _
  exact g0_translate_invariant P m _ a (hterm h) z t i

end SigmaModel.SpinDivergence
