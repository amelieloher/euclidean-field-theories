module

public import SigmaModel.Proofs.Drift.OneStep.CoordinateTriple
public import SigmaModel.Proofs.Drift.OneStep.TimeCorrectionDerivative
import SigmaModel.Proofs.Drift.OneStep.ScalarFormSegment

/-!
# The affine family for a first correction comparison

L2418. Three coordinates represent the base change, old
direction and difference direction. The segment between the
two base forms remains admissible.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity

theorem correction_comparison_setup {d : ℕ} {h U : ℝ} (hh : 0 < h)
    {F : FormClass} (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hT' : IsDriftJetLocal h T') (hAff : driftAffine (T'.K 0 0) = driftAffine (T.K 0 0))
    (hForm : IsForm F (T.K 0 0)) (hForm' : IsForm F (T'.K 0 0))
    (hBound : ∀ X ∈ [T,T'], driftTensorNorm (fun x y => euclNorm (y-x)) h (X.F 0) ≤
      ENNReal.ofReal U ∧ driftTensorNorm (fun x y => euclNorm (y-x)) h X.G ≤ ENNReal.ofReal U)
    (V W : LocalizedCorrectionDirection d h) :
    let Δ := leading_displacement hh T T' hT hT' hAff
    let Z := W.sub hh V
    ∃ (S : CorrectionCoordinates d (Fin 3) h) (e v z : Fin 3 → ℝ),
      (∀ t ∈ Set.Icc (0:ℝ) 1,
        let u := 0+t • (e-0)
        IsDriftScalar F h 0 (S.scalar u) ∧
        driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).F ≤ ENNReal.ofReal U ∧
        driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).G ≤ ENNReal.ofReal U) ∧
      S.budget (e-0) = Δ.norm.toReal ∧ S.budget v = V.norm.toReal ∧ S.budget z = Z.norm.toReal ∧
      (∀ t : ℝ, S.input (0+t • v) = correctionRayInput (T.eval 0) V t) ∧
      (∀ t : ℝ, S.input (e+t • v) = correctionRayInput (T'.eval 0) V t) ∧
      (∀ t : ℝ, S.input (e+t • z) = correctionRayInput (T'.eval 0) Z t) ∧
      (∀ t : ℝ, S.input (e+t • (z+v)) = correctionRayInput (T'.eval 0) W t) := by
  intro Δ Z
  let S := series_coordinates hh T hT (![Δ,V,Z] : Fin 3 → LocalizedCorrectionDirection d h)
  let e : Fin 3 → ℝ := ![1,0,0]
  let v : Fin 3 → ℝ := ![0,1,0]
  let z : Fin 3 → ℝ := ![0,0,1]
  let A := T.eval 0
  let A' := T'.eval 0
  have hInput (u : Fin 3 → ℝ) : S.input u =
      ⟨T.K 0+(u 0 • convKer Δ.k+u 1 • convKer V.k+u 2 • convKer Z.k),
        T.F 0+(u 0 • Δ.F+u 1 • V.F+u 2 • Z.F),
        T.G+(u 0 • Δ.G+u 1 • V.G+u 2 • Z.G)⟩ :=
    series_coordinates_three hh T hT Δ V Z u
  have hBudget (u : Fin 3 → ℝ) : S.budget u =
      Δ.norm.toReal*|u 0|+V.norm.toReal*|u 1|+Z.norm.toReal*|u 2| :=
    series_budget_three hh T hT Δ V Z u
  have hSegment (t : ℝ) : S.input (t • e) = A.mix A' t := by
    rw [hInput]
    dsimp only [DriftTensors.mix]
    congr 1
    · funext x y
      simp [e,Δ,A,A',leading_displacement,eval_zero_coefficients,convKer_sub,
        ← scalar_row_conv hT 0,← scalar_row_conv hT' 0]
      ring
    · funext I w
      simp [e,Δ,A,A',leading_displacement,eval_zero_coefficients]
      ring
    · funext I w
      simp [e,Δ,A,A',leading_displacement,eval_zero_coefficients]
      ring
  have hScalar (t : ℝ) : S.scalar (t • e) = scalarMix (T.K 0 0) (T'.K 0 0) t := by
    change (series_coordinates hh T hT (![Δ,V,Z] : Fin 3 → LocalizedCorrectionDirection d h)).scalar
      (t • e) = _
    rw [series_scalar_three]
    funext x
    simp [scalarMix,e,Δ,leading_displacement]
    ring
  let r := fun x y : Lattice => euclNorm (y-x)
  have hmix {n : ℕ} (F F' : DriftTensor d Lattice n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (hf : driftTensorNorm r h F ≤ ENNReal.ofReal U)
      (hf' : driftTensorNorm r h F' ≤ ENNReal.ofReal U) :
      driftTensorNorm r h ((1-t) • F+t • F') ≤ ENNReal.ofReal U := by
    refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add
      ((tensorNorm_smul_le _ _ _ _).trans (mul_le_mul_of_nonneg_left hf zero_le))
      ((tensorNorm_smul_le _ _ _ _).trans (mul_le_mul_of_nonneg_left hf' zero_le))).trans_eq ?_)
    rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1-t),abs_of_nonneg ht.1,← add_mul,
      ← ENNReal.ofReal_add (by linarith [ht.2]) ht.1]
    simp
  have hBase (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      IsDriftScalar F h 0 (S.scalar (0+t • (e-0))) ∧
      driftTensorNorm r h (S.input (0+t • (e-0))).F ≤ ENNReal.ofReal U ∧
      driftTensorNorm r h (S.input (0+t • (e-0))).G ≤ ENNReal.ofReal U := by
    simp only [sub_zero,zero_add,hScalar,hSegment,A,A',eval_zero_coefficients,DriftTensors.mix]
    have h₀ := leading_isDriftScalar (ε := 0) le_rfl hForm (scalar_row_conv hT 0) hT
    have h₁ := leading_isDriftScalar (ε := 0) le_rfl hForm' (scalar_row_conv hT' 0) hT'
    exact ⟨scalarForm_segment hh h₀ h₁ hForm hForm' t ht.1 ht.2,
      hmix (T.F 0) (T'.F 0) t ht (hBound T (by simp)).1 (hBound T' (by simp)).1,
      hmix T.G T'.G t ht (hBound T (by simp)).2 (hBound T' (by simp)).2⟩
  have heB : S.budget (e-0) = Δ.norm.toReal := by
    rw [hBudget]
    simp [e]
  have hvB : S.budget v = V.norm.toReal := by
    rw [hBudget]
    simp [v]
  have hzB : S.budget z = Z.norm.toReal := by
    rw [hBudget]
    simp [z]
  have hV₀ (t : ℝ) : S.input (0+t • v) = correctionRayInput A V t := by
    rw [hInput]
    simp [v,correctionRayInput,A,eval_zero_coefficients]
  have hV₁ (t : ℝ) : S.input (e+t • v) = correctionRayInput A' V t := by
    rw [hInput]
    congr 1
    · funext x y
      simp [e,v,Δ,leading_displacement,A',eval_zero_coefficients,
        convKer_sub,← scalar_row_conv hT 0,← scalar_row_conv hT' 0]
      ring
    · funext I w
      simp [e,v,Δ,leading_displacement,A',eval_zero_coefficients]
      ring
    · funext I w
      simp [e,v,Δ,leading_displacement,A',eval_zero_coefficients]
      ring
  have hZ₁ (t : ℝ) : S.input (e+t • z) = correctionRayInput A' Z t := by
    rw [hInput]
    congr 1
    · funext x y
      simp [e,z,Δ,leading_displacement,A',eval_zero_coefficients,
        convKer_sub,← scalar_row_conv hT 0,← scalar_row_conv hT' 0]
      ring
    · funext I w
      simp [e,z,Δ,leading_displacement,A',eval_zero_coefficients]
      ring
    · funext I w
      simp [e,z,Δ,leading_displacement,A',eval_zero_coefficients]
      ring
  have hW₁ (t : ℝ) : S.input (e+t • (z+v)) = correctionRayInput A' W t := by
    rw [hInput]
    congr 1
    · funext x y
      simp [e,z,v,Z,Δ,leading_displacement,LocalizedCorrectionDirection.sub,
        A',eval_zero_coefficients,convKer_sub,
        ← scalar_row_conv hT 0,← scalar_row_conv hT' 0]
      ring
    · funext I w
      simp [e,z,v,Z,Δ,leading_displacement,LocalizedCorrectionDirection.sub,
        A',eval_zero_coefficients]
      ring
    · funext I w
      simp [e,z,v,Z,Δ,leading_displacement,LocalizedCorrectionDirection.sub,
        A',eval_zero_coefficients]
      ring
  exact ⟨S,e,v,z,hBase,heB,hvB,hzB,hV₀,hV₁,hZ₁,hW₁⟩

end SigmaModel.DriftMapOneStepBounds
