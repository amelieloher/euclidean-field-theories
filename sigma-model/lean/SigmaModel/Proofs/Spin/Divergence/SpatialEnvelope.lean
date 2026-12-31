module

public import SigmaModel.Proofs.Spin.Inverse.Locality
public import SigmaModel.Proofs.Spin.Divergence.SourceDerivative

/-!
# The site envelope of the finite inverse

L3312, L3349–L3356 and L3360. Sum the coordinate envelope over
the ambient components, retaining the derivative weight at each source site.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore

theorem inverse_site_envelope {X S : Type} [Fintype X] [DecidableEq X] [Fintype S]
    {n : ℕ} (d : X → X → ℝ) (hd₀ : ∀ x y, 0 ≤ d x y) (hd₁ : ∀ x, d x x = 0)
    (hd₂ : ∀ x y z, d x z ≤ d x y + d y z)
    (α σ : ℝ) (hα : 0 < α) (hσ : 0 < σ)
    (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
    (W f : (X × Fin n → ℝ) → ℝ) (s : X × Fin n → ℝ)
    (H : Matrix (X × Fin n) (X × Fin n) ℝ) (A T B : ℝ)
    (hP : P.PosDef) (hA : 0 ≤ A) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 1 f)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (ι : S → X) (a : S → ℝ) (ha : ∀ y, 0 ≤ a y)
    (hsource : ∀ z i, |coordDeriv i f z| ≤
      B * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), a y)
    (hrow : ∀ i, ∑ j, spinInverseWeight α σ (d i.1 j.1) * |P i j| ≤ A)
    (hN : ∀ i, ∑ j, spinInverseWeight α σ (d i.1 j.1) *
      |spinInverseEnvelope P s H i j| ≤ T) (J : ℕ) (z : X × Fin n → ℝ) (x : X) :
    ‖siteVector x (fun i => spinInverse P m W f J z i)‖ ≤
      Real.sqrt n * A * (∑ h ∈ Finset.range (J + 1), T ^ h) * n * B *
        ∑ y, (spinInverseWeight α σ (d x (ι y)))⁻¹ * a y := by
  classical
  let w := fun (i j : X × Fin n) => spinInverseWeight α σ (d i.1 j.1)
  let a' := fun (i : X × Fin n) =>
    B * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), a y
  let C := A * (∑ h ∈ Finset.range (J + 1), T ^ h) * n * B *
    ∑ y, (spinInverseWeight α σ (d x (ι y)))⁻¹ * a y
  have hC : 0 ≤ C := by
    have hweight (y : S) : 0 ≤ (spinInverseWeight α σ (d x (ι y)))⁻¹ := by
      unfold spinInverseWeight
      positivity
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA
      (Finset.sum_nonneg fun h _ => pow_nonneg hT h)) (Nat.cast_nonneg n)) hB)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hweight y) (ha y))
  have hbound (k : Fin n) : |spinInverse P m W f J z (x,k)| ≤ C := by
    have h := SpinInverseLocality.proof (fun (i j : X × Fin n) => d i.1 j.1)
      (fun i j => hd₀ i.1 j.1) (fun i => hd₁ i.1) (fun i j k => hd₂ i.1 j.1 k.1)
      α σ hα hσ P m W f a' s H A T hP hA hT hW hf hs hH hsource hrow hN J z (x,k)
    refine h.trans_eq ?_
    have he : (∑ j : X × Fin n, (w (x,k) j)⁻¹ * a' j) =
        n * B * ∑ y, (spinInverseWeight α σ (d x (ι y)))⁻¹ * a y := by
      simp only [w, a', Fintype.sum_prod_type, Finset.sum_filter]
      let h := fun u : X => (spinInverseWeight α σ (d x u))⁻¹ *
        (B * ∑ y, if ι y = u then a y else 0)
      change (∑ u : X, ∑ _ : Fin n, h u) = _
      have hh : (∑ u : X, ∑ _ : Fin n, h u) = ∑ u, (n : ℝ) * h u := by
        apply Finset.sum_congr rfl
        intro u _
        simp
      rw [hh]
      simp only [h]
      simp_rw [mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (ι y)]
      · simp only [ite_true]
        ring
      · intro x' _ hx'
        simp [Ne.symm hx']
      · simp
    change A * (∑ h ∈ Finset.range (J + 1), T ^ h) *
      (∑ j, (w (x,k) j)⁻¹ * a' j) = C
    rw [he]
    dsimp only [C]
    ring
  rw [EuclideanSpace.norm_eq]
  simp only [siteVector_apply, Real.norm_eq_abs]
  calc
    _ ≤ √(∑ _ : Fin n, C ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hbound k) _)
    _ = Real.sqrt n * C := by
      simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hC, nsmul_eq_mul]
    _ = _ := by dsimp only [C]; ring

end SigmaModel.SpinDivergence
