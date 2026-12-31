module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.PassExtension.Ambient
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# Locality of the derivative of a transported density factor

P2:L3829–3835. Convert a first-jet comparison on matching balls to an
exponentially localized derivative about the centre of the change.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

/-- The decaying error in a comparison on balls, evaluated at the largest
integer ball that misses the change region. -/
theorem comparison_decay {I S : Type*} {R : ℕ} (pos : I → Site R R)
    (o y : Site R R) (n : ℕ) {ρ C K D : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hD : D ≤ C) (q q' : I → S)
    (hmatch : ∀ x, n < siteDist o (pos x) → q x = q' x)
    (hloc : ∀ l : ℕ, (∀ x, siteDist (pos x) y ≤ l → q x = q' x) →
      D ≤ K * Real.exp (-ρ * l)) :
    D ≤ (C + K) * Real.exp (ρ * (n + 1)) * Real.exp (-ρ * siteDist o y) := by
  rw [mul_assoc, ← Real.exp_add]
  by_cases h : n < siteDist o y
  · let l := siteDist o y - (n + 1)
    have hm (x : I) (hx : siteDist (pos x) y ≤ l) : q x = q' x := by
      apply hmatch x
      have ht := CompactLocalCentres.siteDist_triangle o (pos x) y
      dsimp [l] at hx
      omega
    have he : (-ρ * l) = ρ * (n + 1) + -ρ * siteDist o y := by
      dsimp only [l]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← he]
    exact (hloc l hm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.exp_nonneg _))
  · have hm : (siteDist o y : ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
    have he : 1 ≤ Real.exp (ρ * (n + 1) + -ρ * siteDist o y) :=
      Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hm hρ])
    exact hD.trans ((le_add_of_nonneg_right hK).trans
      (le_mul_of_one_le_right (add_nonneg hC hK) he))

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A first fine jet with the observation held fixed equals the joint jet in the same
fine direction. -/
theorem fine_jet_eq_joint {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : State X Y n → Z) (q : Config X n) (V : Config Y n)
    (hf : DifferentiableAt ℝ (normalizedExtension (f ∘ splitState))
      (Bg.ambientConfig (joinState (q,V)))) (x : X) (v : Amb n) :
    jet (fun q' => f (q', V)) q ![x] ![v] =
      jet (f ∘ splitState) (joinState (q,V)) ![.inl x] ![v] := by
  let L : (X → Amb n) →L[ℝ] (X ⊕ Y → Amb n) :=
    ContinuousLinearMap.pi (Sum.elim (fun x => ContinuousLinearMap.proj (R := ℝ) x)
      (fun _ => 0))
  let b : X ⊕ Y → Amb n := Sum.elim (0 : X → Amb n) (Bg.ambientConfig V)
  let aff (u : X → Amb n) := L u + b
  have hAff (u : X → Amb n) : aff u = Sum.elim u (Bg.ambientConfig V) := by
    funext k
    cases k <;> simp [aff, L, b]
  have hPoint : aff (Bg.ambientConfig q) = Bg.ambientConfig (joinState (q,V)) := by
    rw [hAff]
    funext k
    cases k <;> rfl
  have hder : HasFDerivAt aff L (Bg.ambientConfig q) := L.hasFDerivAt.add_const _
  have he : normalizedExtension (fun q' => f (q',V)) =ᶠ[𝓝 (Bg.ambientConfig q)]
      normalizedExtension (f ∘ splitState) ∘ aff := by
    filter_upwards [CompactPass.nonzero_nhds (w := Bg.ambientConfig q)
      (fun x => CompactLocalCentres.spin_ne_zero (q x))] with w hw
    have hwa : ∀ z, aff w z ≠ 0 := by
      rw [hAff]
      intro z
      cases z with
      | inl x => exact hw x
      | inr y => exact CompactLocalCentres.spin_ne_zero (V y)
    simp only [Function.comp_apply, normalizedExtension, dite_eq_left hw, dite_eq_left hwa]
    congr 1
    apply Prod.ext
    · funext x
      apply Subtype.ext
      change hat (w x) = hat (aff w (.inl x))
      rw [hAff]
      rfl
    · funext y
      have h : aff w (.inr y) = (V y : Amb n) := by rw [hAff]; rfl
      apply Subtype.ext
      change (V y : Amb n) = hat (aff w (.inr y))
      rw [h]
      exact (congrArg Subtype.val
        (CompactLocalCentres.unitSpin_coe (V y) (CompactLocalCentres.spin_ne_zero (V y)))).symm
  have hcomp := (hPoint.symm ▸ hf.hasFDerivAt).comp (Bg.ambientConfig q) hder
  have hsingle : L (Pi.single x v) = Pi.single (.inl x) v := by
    funext k
    cases k <;> simp [L, Pi.single_apply]
  unfold jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change fderiv ℝ (normalizedExtension (fun q' => f (q', V))) (Bg.ambientConfig q)
    (Pi.single x v) = _
  rw [he.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hsingle, hPoint]
  rfl

/-- Differentiate the cutoff times the avoidance probability times the
exponential of the log ratio. All estimates are on the same direction. -/
theorem cut_probability_exp_fderiv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A P L : E → ℝ) {q : E}
    (hA : DifferentiableAt ℝ A q) (hP : DifferentiableAt ℝ P q)
    (hL : DifferentiableAt ℝ L q) (v : E) {K : ℝ} (hK : Real.exp (L q) ≤ K)
    (ha : |A q| ≤ 1) (hp : |P q| ≤ 1) :
    |fderiv ℝ (fun q' => A q' * P q' * Real.exp (L q')) q v| ≤
      K * (|fderiv ℝ A q v| + |fderiv ℝ P q v| + |fderiv ℝ L q v|) := by
  have hf := (hA.hasFDerivAt.mul hP.hasFDerivAt).mul hL.hasFDerivAt.exp
  change |fderiv ℝ (A * P * (fun x => Real.exp (L x))) q v| ≤ _
  rw [hf.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  let da := fderiv ℝ A q v
  let dp := fderiv ℝ P q v
  let dl := fderiv ℝ L q v
  have hp₀ : 0 ≤ |P q| := abs_nonneg _
  have hda : |P q * da| ≤ |da| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _)
  have hdp : |A q * dp| ≤ |dp| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)
  have hdl : |(A q * P q) * dl| ≤ |dl| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul ha hp hp₀ zero_le_one)
      (le_rfl : |dl| ≤ |dl|) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hs : |P q * da + A q * dp + (A q * P q) * dl| ≤ |da| + |dp| + |dl| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hda hdp)) hdl)
  conv_lhs =>
    rw [show A q * P q * (Real.exp (L q) * dl) + Real.exp (L q) * (A q * dp + P q * da) =
      Real.exp (L q) * (P q * da + A q * dp + (A q * P q) * dl) by ring]
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul hK hs (abs_nonneg _) ((Real.exp_nonneg _).trans hK)

end SigmaModel.DelReverseResidualBias
