module

public import SigmaModel.Statements.Lift.InverseLocal
public import SigmaModel.Proofs.Lift.VectorPatch.Angle
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals

/-!
# Locality of scalar angle averages (L3917, L3950)

Only the Gaussian marginal of the arguments and the noise label is needed.
-/

public section

namespace SigmaModel.LiftVectorPatchTools

open Bg Bg.Homotopy Matrix Finset MeasureTheory Set
open scoped Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The zero extension in the inverse definitions is a continuous linear map. -/
@[expose] def zeroExtendCLM (U : Finset I) : (U → ℝ) →L[ℝ] (I → ℝ) :=
  ({ toFun := liftZeroExtend U
     map_add' := by
       intro x y
       funext i
       by_cases hi : i ∈ U <;> simp [liftZeroExtend, hi]
     map_smul' := by
       intro a x
       funext i
       by_cases hi : i ∈ U <;> simp [liftZeroExtend, hi] } :
    (U → ℝ) →ₗ[ℝ] (I → ℝ)).toContinuousLinearMap

@[simp] theorem zeroExtendCLM_apply (U : Finset I) (x : U → ℝ) :
    zeroExtendCLM U x = liftZeroExtend U x := rfl

omit [Fintype I] in
theorem extend_restrict (U : Finset I) (x : I → ℝ) (i : U) :
    liftZeroExtend U (fun j : U => x j) i = x i := by
  simp [liftZeroExtend, i.property]

private theorem line_derivative {f : (I → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1)) (coordDeriv i f x) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : I → ℝ)
  have h' := h.const_add x
  have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i 1) := by
    simpa only [zero_smul, add_zero] using (hf x).hasFDerivAt
  convert hF.comp_hasDerivAt 0 h' using 1
  · rfl
  · simp [coordDeriv]

/-- A function independent of a coordinate has vanishing derivative in that coordinate. -/
theorem coordDeriv_zero_of_depends {f : (I → ℝ) → ℝ} {S : Set I}
    (hf : Differentiable ℝ f) (hs : DependsOn f S) {i : I} (hi : i ∉ S) (x : I → ℝ) :
    coordDeriv i f x = 0 := by
  have he : (fun t : ℝ => f (x + t • Pi.single i 1)) = fun _ => f x := by
    funext t
    apply hs
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]
  have hd := line_derivative hf x i
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Differentiation in a retained coordinate commutes with zero extension. -/
theorem coordDeriv_zeroExtend (U : Finset I) {f : (I → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (z : U → ℝ) (i : U) :
    coordDeriv i (f ∘ liftZeroExtend U) z =
      coordDeriv (i : I) f (liftZeroExtend U z) := by
  let L := zeroExtendCLM U
  change fderiv ℝ (f ∘ L) z (Pi.single i 1) = _
  rw [fderiv_comp _ (hf _) L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  by_cases hj : j ∈ U
  · simp only [L, zeroExtendCLM_apply, liftZeroExtend, dite_eq_left hj, Pi.single_apply]
    simp only [Subtype.ext_iff]
  · have hji : j ≠ (i : I) := fun h => hj (h ▸ i.property)
    simp [L, liftZeroExtend, hj, hji]

/-- For a fixed noise label, the angle average has the same argument support as its source. -/
theorem weightedAngle_depends (P : Matrix I I ℝ) (m : I → ℝ) (w : ℝ → ℝ)
    {f : (I → ℝ) → ℝ} {S : Set I} (hs : DependsOn f S) (i : I) :
    DependsOn (fun z => weightedAngle P m w f z i) S := by
  intro x y hxy
  unfold weightedAngle angleMoment
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  apply congrArg (w θ * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun ζ => ?_
  apply congrArg (ζ i * ·)
  apply hs
  intro k hk
  simp only [gaussianAngle, hxy k hk]

/-- The covariance must join the noise label to a source argument. -/
theorem weightedAngle_zero (P : Matrix I I ℝ) (m : I → ℝ) (w : ℝ → ℝ)
    (hP : P.PosDef) {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {S : Set I} (hs : DependsOn f S) (i : I) (hi : ∀ j ∈ S, P i j = 0)
    (z : I → ℝ) : weightedAngle P m w f z i = 0 := by
  have h θ : angleMoment P m z f i θ = 0 := by
    rw [angleMoment, (GaussianAngleDerivative.proof P m z f hP hf i).2 θ |>.2.2]
    have hz : ∑ j, P i j *
        ∫ ζ, coordDeriv j f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp [hi j hj]
      · simp [coordDeriv_zero_of_depends (hf.1.differentiable (by simp)) hs hj]
    rw [hz, mul_zero]
  simp [weightedAngle, h]

/-- Restrict a scalar angle average using the common covariance on a patch of coordinates. -/
theorem weightedAngle_marginal (P : Matrix I I ℝ) (m z : I → ℝ) (U : Finset I)
    (Q : Matrix U U ℝ) (m' : U → ℝ) (B : Finset I) (hBU : B ⊆ U)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hcov : ∀ i j : B, P i j = Q ⟨i, hBU i.property⟩ ⟨j, hBU j.property⟩)
    (hm : ∀ i : B, m i = m' ⟨i, hBU i.property⟩)
    (w : ℝ → ℝ) {f : (I → ℝ) → ℝ} {g : (U → ℝ) → ℝ}
    (hf : Continuous f) (hs : DependsOn f (B : Set I))
    (hfg : ∀ x, f x = g (fun j : U => x j)) (i : B) :
    weightedAngle P m w f z i =
      weightedAngle Q m' w g (fun j : U => z j) ⟨i, hBU i.property⟩ := by
  let e : B → U := fun j => ⟨j, hBU j.property⟩
  let a : (I → ℝ) → B → ℝ := fun x j => x j
  let b : (U → ℝ) → B → ℝ := fun x j => x (e j)
  have ha := SpinContraction.centered_gaussian_marginal (Subtype.val : B → I) P hP
  have hb := SpinContraction.centered_gaussian_marginal e Q hQ
  have hsub : P.submatrix (Subtype.val : B → I) Subtype.val = Q.submatrix e e := by
    ext i j
    exact hcov i j
  have hmap : (gaussianCoords 0 P).map a = (gaussianCoords 0 Q).map b := by
    rw [hsub] at ha
    exact ha.trans hb.symm
  have ha' : Measurable a := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hb' : Measurable b := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  unfold weightedAngle
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  apply congrArg (w θ * ·)
  let H : (B → ℝ) → ℝ := fun ζ => ζ i *
    f (liftZeroExtend B (gaussianAngle (a m) (a z) ζ θ))
  have hH : Continuous H := (continuous_apply i).mul
    (hf.comp ((zeroExtendCLM B).continuous.comp
      ((angle_joint_continuous (a m) (a z)).comp
        (continuous_const.prodMk continuous_id))))
  have hleft (ζ : I → ℝ) :
      ζ i * f (gaussianAngle m z ζ θ) = H (a ζ) := by
    unfold H
    congr 1
    apply hs
    intro j hj
    change j ∈ B at hj
    simp [a, gaussianAngle, liftZeroExtend, hj]
  have hright (ζ : U → ℝ) :
      ζ (e i) * g (gaussianAngle m' (fun j : U => z j) ζ θ) = H (b ζ) := by
    unfold H
    congr 1
    let y := gaussianAngle m' (fun j : U => z j) ζ θ
    have he := hfg (liftZeroExtend U y)
    have hres : (fun j : U => liftZeroExtend U y j) = y := by
      funext j
      simp [liftZeroExtend, j.property]
    rw [hres] at he
    change g y = _
    rw [← he]
    apply hs
    intro j hj
    change j ∈ B at hj
    let k : B := ⟨j, hj⟩
    have hk := hm k
    simp only [liftZeroExtend, dite_eq_left (hBU hj), dite_eq_left hj, gaussianAngle]
    change m' (e k) + Real.cos θ * (z j - m' (e k)) + Real.sin θ * ζ (e k) =
      m j + Real.cos θ * (z j - m j) + Real.sin θ * ζ (e k)
    rw [hk]
  change (∫ ζ, ζ i * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P) =
    ∫ ζ, ζ (e i) * g (gaussianAngle m' (fun j : U => z j) ζ θ) ∂gaussianCoords 0 Q
  simp_rw [hleft, hright]
  rw [← integral_map ha'.aemeasurable hH.aestronglyMeasurable,
    ← integral_map hb'.aemeasurable hH.aestronglyMeasurable, hmap]

end
end SigmaModel.LiftVectorPatchTools
