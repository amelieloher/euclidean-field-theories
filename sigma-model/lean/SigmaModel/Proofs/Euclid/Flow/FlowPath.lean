module

public import SigmaModel.Proofs.Euclid.Flow.Gradient
public import SigmaModel.Proofs.Euclid.Flow.FiniteTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Compact-interval path representation and jets, P2:L2581 and L2635. -/

public section

namespace SigmaModel.EuclidFlowTools

open MeasureTheory Set
noncomputable section

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant path as a bounded linear map. -/
def constPathCLM : E →L[ℝ] C(K,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K
      map_add' := fun x y => by ext t; rfl
      map_smul' := fun r x => by ext t; rfl }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)

theorem constPathCLM_apply (z : E) (t : K) : constPathCLM z t = z := by rfl

private theorem norm_constPathCLM_le : ‖(constPathCLM : E →L[ℝ] C(K,E))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl

private theorem norm_evalCLM_le (t : K) :
    ‖(ContinuousMap.evalCLM ℝ t : C(K,E) →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using ContinuousMap.norm_coe_le_norm u t

theorem contDiff_path_initial {S : C(K,E) → C(K,E)}
    (hS : ContDiff ℝ (⊤ : ℕ∞) S) (A : C(K,E)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => S (constPathCLM z + A)) :=
  hS.comp ((constPathCLM : E →L[ℝ] C(K,E)).contDiff.add contDiff_const)

theorem iteratedFDeriv_path_initial {S : C(K,E) → C(K,E)}
    (hS : ContDiff ℝ (⊤ : ℕ∞) S) (A : C(K,E)) (z : E) (r : ℕ) (t : K) :
    iteratedFDeriv ℝ r (fun z => S (constPathCLM z + A) t) z =
      (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ r S (constPathCLM z + A)).compContinuousLinearMap
          fun _ => constPathCLM) := by
  change iteratedFDeriv ℝ r ((ContinuousMap.evalCLM ℝ t) ∘
    (fun z => S (constPathCLM z + A))) z = _
  rw [(ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left
    ((contDiff_path_initial hS A).contDiffAt) (by simp)]
  change (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap
    (iteratedFDeriv ℝ r ((fun y => S (y+A)) ∘ constPathCLM) z) = _
  have hS' : ContDiff ℝ (⊤ : ℕ∞) (fun y => S (y+A)) :=
    hS.comp (contDiff_id.add contDiff_const)
  rw [constPathCLM.iteratedFDeriv_comp_right hS' z (by simp)]
  rw [iteratedFDeriv_comp_add_right]

theorem norm_iteratedFDeriv_path_initial_le {S : C(K,E) → C(K,E)}
    (hS : ContDiff ℝ (⊤ : ℕ∞) S) (A : C(K,E)) (z : E) (r : ℕ) (t : K) :
    ‖iteratedFDeriv ℝ r (fun z => S (constPathCLM z + A) t) z‖ ≤
      ‖iteratedFDeriv ℝ r S (constPathCLM z + A)‖ := by
  rw [iteratedFDeriv_path_initial hS]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..) (norm_nonneg _)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := pow_le_pow_left₀ (norm_nonneg (constPathCLM : E →L[ℝ] C(K,E)))
    norm_constPathCLM_le r
  calc
    _ ≤ 1 * (‖iteratedFDeriv ℝ r S (constPathCLM z + A)‖ * 1^r) := by
      gcongr
      exact norm_evalCLM_le t
    _ = _ := by simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {N : EuclidNoise ι d} {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
  {γ b : ℝ} {T : ℝ}

/-- Restrict a continuous noise realization to the fixed time interval. -/
def noisePath (hN : N.IsBrownian b) (ξ : N.Ω) : C(Set.Icc (0 : ℝ) T,EuclidCoords ι d) :=
  ⟨fun t => N.path ξ t, (hN.2.2.1 ξ).1.comp continuous_subtype_val⟩

theorem noisePath_apply (hN : N.IsBrownian b) (ξ : N.Ω) (t : Set.Icc (0 : ℝ) T) :
    noisePath hN ξ t = N.path ξ t := by rfl

/-- Restrict a given solution to the fixed time interval. -/
def flowPath (hX : X.IsSolution N W) (ξ : N.Ω) (z : EuclidCoords ι d) :
    C(Set.Icc (0 : ℝ) T,EuclidCoords ι d) :=
  ⟨fun t => X ξ z t, (hX.2 ξ z).1.comp continuous_subtype_val⟩

theorem flowPath_apply (hX : X.IsSolution N W) (ξ : N.Ω) (z : EuclidCoords ι d)
    (t : Set.Icc (0 : ℝ) T) : flowPath hX ξ z t = X ξ z t := by rfl

theorem flowPath_eq_integral (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hT : 0 ≤ T) (ξ : N.Ω) (z : EuclidCoords ι d) :
    flowPath hX ξ z = constPathCLM z + noisePath hN ξ +
      pathIntegralCLM hT (pathCompose (-euclidGrad W)
        (contDiff_grad hW.2.1).continuous.neg (flowPath hX ξ z)) := by
  apply ContinuousMap.ext
  intro t
  change X ξ z t = z + N.path ξ t + pathIntegralCLM hT _ t
  rw [(hX.2 ξ z).2 t t.2.1, pathIntegralCLM_apply, sub_eq_add_neg, ←
    intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  let r : Set.Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
  rw [show s = (r : ℝ) from rfl, pathExtend_eq, pathCompose_apply, flowPath_apply]
  rfl

theorem flowPath_representation (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hT : 0 ≤ T) :
    ∃ S : C(Set.Icc (0 : ℝ) T,EuclidCoords ι d) → C(Set.Icc (0 : ℝ) T,EuclidCoords ι d),
      (∀ ξ z, flowPath hX ξ z = S (constPathCLM z + noisePath hN ξ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) S ∧
      ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        ∀ u, ‖iteratedFDeriv ℝ r S u‖ ≤ C*(1+‖u‖)^k := by
  obtain ⟨L,hL⟩ := grad_lipschitz hW
  have hF := (contDiff_grad hW.2.1).neg
  obtain ⟨S,he,hS,hj⟩ := finite_time_solution hL.neg hF
    (fun r => by
      obtain ⟨C,k,hC,h⟩ := grad_polynomial_jets hW.2.1 r
      exact ⟨C,k,hC,fun z => by simpa [iteratedFDeriv_neg] using h z⟩) hT
  refine ⟨S,fun ξ z => (he _ _ (flowPath_eq_integral hN hW hX hT ξ z)).symm,hS,hj⟩

end
end SigmaModel.EuclidFlowTools
