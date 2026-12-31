module

public import SigmaModel.Proofs.Spin.Means.Geometry

/-! The square-cell ancestor count of e.mob.ref, L5178–L5182.
We sharpen the square-or-line estimate of Spin/Means/Geometry.lean for full squares. -/

public section

namespace SigmaModel.MobReferenceProof

open Classical SpinMeanProof

/-- The absolute mass and grouped square sum over a full ordinary cell. -/
theorem square_mass {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m h : ℕ} (hm : m ≤ h) (hh : k + h ≤ j)
    (Y : Lattice) (z : Lattice → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hz : ∀ x ∈ spinDescendants (L ^ h) Y none, |z x| ≤ A) :
    let S := spinDescendants (L ^ h) Y none
    let c := averageCoefficients S z
    let Γ := spinAncestorMass (X.per (k+m)) (fun _ => ordinaryGrid φ L) k m c
    c.sum (fun _ v => |v|) ≤ A ∧
      Real.sqrt (∑ y, Γ y ^ 2) ≤ A * ((L : ℝ)^m / (L : ℝ)^h) := by
  intro S c Γ
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (descendants_nonempty (pow_pos hL _) Y none)
  have hcoef (x : Lattice) (hx : x ∈ S) :
      |(S.card : ℝ)⁻¹ * z x| ≤ (S.card : ℝ)⁻¹ * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hz x hx) (by positivity)
  have htotal : c.sum (fun _ v => |v|) ≤ A :=
    (descendant_mass hL hX hm hh Y none z A hA hz).1
  refine ⟨htotal, ?_⟩
  let f := fun x => (X.per (k+m)).proj (ancestor (fun _ => ordinaryGrid φ L) k x m)
  have hΓ (y : X.Grp (k+m)) :
      Γ y = ∑ x ∈ S.filter (fun x => f x = y), |(S.card : ℝ)⁻¹ * z x| := by
    dsimp only [Γ, spinAncestorMass, c]
    rw [averageCoefficients_sum _ _ _ (by simp), Finset.sum_filter]
  have hΓpos y : 0 ≤ Γ y := by rw [hΓ]; positivity
  have hSum : ∑ y, Γ y = c.sum (fun _ v => |v|) := by
    simp_rw [hΓ]
    rw [Finset.sum_fiberwise S f (fun x => |(S.card : ℝ)⁻¹ * z x|)]
    exact (averageCoefficients_sum S z (fun _ v => |v|) (by simp)).symm
  let R := (L : ℝ)^m / (L : ℝ)^h
  have hmax (y : X.Grp (k+m)) : Γ y ≤ A * R^2 := by
    rw [hΓ]
    calc
      _ ≤ ∑ x ∈ S.filter (fun x => f x = y), (S.card : ℝ)⁻¹ * A :=
        Finset.sum_le_sum fun x hx => hcoef x (Finset.mem_filter.mp hx).1
      _ = A * ((S.filter (fun x => f x = y)).card / (S.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ A * R^2 := by
        apply mul_le_mul_of_nonneg_left _ hA
        have hc := descendant_fibre_card_le hL hX hm hh Y none y
        simp only [Option.isNone_none, ite_true] at hc
        have hc' : ((S.filter (fun x => f x = y)).card : ℝ) ≤ ((L : ℝ)^m)^2 := by
          exact_mod_cast hc
        have hcard : (S.card : ℝ) = ((L : ℝ)^h)^2 := by
          simp [S, descendants_card]
        dsimp only [R]
        rw [div_pow, ← hcard]
        exact div_le_div_of_nonneg_right hc' hS.le
  have hsq : ∑ y, Γ y ^ 2 ≤ (A * R^2) * A := by
    calc
      _ ≤ ∑ y, (A * R^2) * Γ y := Finset.sum_le_sum fun y _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmax y) (hΓpos y)
      _ ≤ _ := by
        rw [← Finset.mul_sum, hSum]
        exact mul_le_mul_of_nonneg_left htotal (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, hsq.trans_eq ?_⟩
  ring

end SigmaModel.MobReferenceProof
