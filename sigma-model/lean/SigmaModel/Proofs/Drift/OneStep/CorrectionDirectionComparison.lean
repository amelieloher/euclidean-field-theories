module

public import SigmaModel.Proofs.Drift.OneStep.TimeCorrectionDerivative
public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateBounds
import SigmaModel.Proofs.Drift.OneStep.CorrectionComparisonSetup

/-!
# First correction derivative under a change of base and direction

L2418–L2420. The two parts of the difference are controlled
by joint differentiation at a common base and by the
mixed derivative along the segment of leading inputs.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard DriftMapRegularity

theorem correction_direction_comparison (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
          ∀ (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
            (hT' : IsDriftJetLocal h T') (hAff : driftAffine (T'.K 0 0) = driftAffine (T.K 0 0)),
            IsForm F (T.K 0 0) → IsForm F (T'.K 0 0) →
            (∀ X ∈ [T,T'], driftTensorNorm (fun x y => euclNorm (y-x)) h (X.F 0) ≤
              ENNReal.ofReal U ∧
              driftTensorNorm (fun x y => euclNorm (y-x)) h X.G ≤ ENNReal.ofReal U) →
            ∀ V W : LocalizedCorrectionDirection d h, ∀ s m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 →
              ∀ p : Fin 2,
                let D := squareCorrectionDerivative (L := L) φ s
                let P := squarePeriods s
                driftTensorNorm P.dist c (D (T.eval 0) V m p) ≤
                  ENNReal.ofReal C * V.norm ∧
                driftTensorNorm P.dist c (D (T'.eval 0) W m p-D (T.eval 0) V m p) ≤
                  ENNReal.ofReal C *
                    ((leading_displacement hh T T' hT hT' hAff).norm*V.norm+(W.sub hh V).norm) := by
  obtain ⟨c,h₁,hc,hh₁,est⟩ := square_correction_coordinate_bounds hReg d hd φ hφ F
  obtain ⟨a,h₂,ha,hh₂,_,setup⟩ := scalar_parameters φ hφ F
  refine ⟨c,min h₁ h₂,hc,lt_min hh₁ hh₂,fun h hh hr => ?_⟩
  obtain ⟨L₁,est⟩ := est h hh (hr.trans (min_le_left _ _))
  obtain ⟨ε,R,hε,hR,L₂,setup⟩ := setup h hh (hr.trans (min_le_right _ _))
  refine ⟨max L₁ L₂,fun L _ hL U hU => ?_⟩
  obtain ⟨C,hC,est⟩ := est L ((le_max_left _ _).trans hL) U hU
  obtain ⟨Ag,hg,setup⟩ := setup L ((le_max_right _ _).trans hL)
  refine ⟨C,hC,?_⟩
  intro T T' hT hT' hAff hForm hForm' hBound V W s m hm p D P
  let Δ := leading_displacement hh T T' hT hT' hAff
  let Z := W.sub hh V
  let A := T.eval 0
  let A' := T'.eval 0
  obtain ⟨S,e,v,z,hBase,heB,hvB,hzB,hV₀,hV₁,hZ₁,hW₁⟩ :=
    correction_comparison_setup hh T T' hT hT' hAff hForm hForm' hBound V W
  let r := fun x y : Lattice => euclNorm (y-x)
  obtain ⟨h₀,h₁⟩ := est S 0 e v hBase s m hm p
  have hBase' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      IsDriftScalar F h 0 (S.scalar (e+t • (e-e))) ∧
      driftTensorNorm r h (S.input (e+t • (e-e))).F ≤ ENNReal.ofReal U ∧
      driftTensorNorm r h (S.input (e+t • (e-e))).G ≤ ENNReal.ofReal U := by
    simpa using hBase 1 (by simp)
  have h₂ := (est S e e z hBase' s m hm p).1
  have hDir₀ : squareCorrectionDirection (L := L) φ s S 0 v m p = D A V m p := by
    funext I w
    simp only [squareCorrectionDirection,D,squareCorrectionDerivative,hV₀,A]
  have hDir₁ : squareCorrectionDirection (L := L) φ s S e v m p = D A' V m p := by
    funext I w
    simp only [squareCorrectionDirection,D,squareCorrectionDerivative,hV₁,A']
  have hDir₂ : squareCorrectionDirection (L := L) φ s S e z m p = D A' Z m p := by
    funext I w
    simp only [squareCorrectionDirection,D,squareCorrectionDerivative,hZ₁,A',Z]
  change driftTensorNorm P.dist c (squareCorrectionDirection (L := L) φ s S 0 v m p) ≤
    ENNReal.ofReal (C*S.budget v) at h₀
  change driftTensorNorm P.dist c (squareCorrectionDirection (L := L) φ s S e v m p -
    squareCorrectionDirection (L := L) φ s S 0 v m p) ≤
    ENNReal.ofReal (C*S.budget (e-0)*S.budget v) at h₁
  change driftTensorNorm P.dist c (squareCorrectionDirection (L := L) φ s S e z m p) ≤
    ENNReal.ofReal (C*S.budget z) at h₂
  rw [hDir₀,hvB] at h₀
  rw [hDir₁,hDir₀,heB,hvB] at h₁
  rw [hDir₂,hzB] at h₂
  have hEq : D A' W m p-D A' V m p = D A' Z m p := by
    funext I w
    let f (u : Fin 3 → ℝ) := squareCorrections φ L s (S.input u) m p I w
    have hS : IsDriftScalar F h 0 (S.scalar e) := by simpa using (hBase 1 (by simp)).1
    have hf := (correction_coordinate_smooth hg hh hε
      (div_pos ha (by exact_mod_cast NeZero.pos L)) (show 0 ≤ R*(L:ℝ)^2 by positivity)
      setup S e hS s m p I w 2).differentiableAt (by decide)
    have h := line_deriv_sub_direction f e (z+v) v hf
    rw [add_sub_cancel_right] at h
    simpa only [f,hV₁,hZ₁,hW₁,D,squareCorrectionDerivative,Pi.sub_apply] using h
  have h₀' : driftTensorNorm P.dist c (D A V m p) ≤ ENNReal.ofReal C * V.norm := by
    rw [← ENNReal.ofReal_toReal (V.norm_finite hh),← ENNReal.ofReal_mul hC.le]
    exact h₀
  refine ⟨h₀',?_⟩
  have heq : D A' W m p-D A V m p = D A' Z m p+(D A' V m p-D A V m p) := by
    rw [← hEq]
    abel
  rw [heq]
  refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal (Z.norm_finite hh),
    ENNReal.ofReal_mul (by positivity : 0 ≤ C*Δ.norm.toReal),
    ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal (Δ.norm_finite hh),
    ENNReal.ofReal_toReal (V.norm_finite hh),mul_add,mul_assoc,add_comm]

end SigmaModel.DriftMapOneStepBounds





