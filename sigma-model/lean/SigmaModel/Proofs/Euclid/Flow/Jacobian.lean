module

public import SigmaModel.Proofs.Euclid.Flow.FlowPath
public import Mathlib.Analysis.ODE.Gronwall

/-! EuclidFlowJacobian, P2:L2581. Differentiate the continuous-path integral
equation and identify the resulting linear equation with the given propagator. -/

public section

open MeasureTheory Set Finset
namespace SigmaModel

open EuclidFlowTools

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {N : EuclidNoise ι d} {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
  {γ b : ℝ} {T : ℝ}

private theorem neg_grad_deriv (hW : EuclidPotential W γ)
    (x v : EuclidCoords ι d) (c : EuclidCoord ι d) :
    fderiv ℝ (-euclidGrad W) x v c = -(∑ e, euclidHess W x c e * v e) := by
  have hd := ((contDiff_grad hW.2.1).neg.differentiable (by simp)) x
  have he := congrArg (fun A : EuclidCoords ι d →L[ℝ] ℝ => A v) (fderiv_apply hd c)
  change fderiv ℝ (fun y => -euclidGrad W y c) x v =
    fderiv ℝ (-euclidGrad W) x v c at he
  rw [← he]
  change fderiv ℝ (-(fun y => euclidGrad W y c)) x v = _
  rw [fderiv_neg]
  simp [fderiv_grad_coord]

private theorem flowPath_differentiable (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hT : 0 ≤ T) (ξ : N.Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (flowPath (T := T) hX ξ) := by
  obtain ⟨S,hs,hSs,_⟩ := flowPath_representation hN hW hX hT
  rw [show flowPath (T := T) hX ξ = fun z => S (constPathCLM z+noisePath hN ξ) from
    funext (hs ξ)]
  exact contDiff_path_initial hSs _

private theorem flowPath_linear_eq (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hT : 0 ≤ T) (ξ : N.Ω) (z v : EuclidCoords ι d) :
    let U := flowPath (T := T) hX ξ
    let F := -euclidGrad W
    let hF := (contDiff_grad hW.2.1).neg
    let D := fderiv ℝ U z v
    D = constPathCLM v + pathIntegralCLM hT
      (pathApplyCLM (pathCompose (fderiv ℝ F) (hF.continuous_fderiv (by simp)) (U z)) D) := by
  dsimp only
  let U := flowPath (T := T) hX ξ
  let F := -euclidGrad W
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_grad hW.2.1).neg
  have hU := (flowPath_differentiable hN hW hX hT ξ).differentiable (by simp) z
  let A := fderiv ℝ U z
  let P := pathApplyCLM (pathCompose (fderiv ℝ F) (hF.continuous_fderiv (by simp)) (U z))
  have hd : HasFDerivAt U (constPathCLM + (pathIntegralCLM hT).comp (P.comp A)) z := by
    have h1 : HasFDerivAt (fun y => constPathCLM y+noisePath (T := T) hN ξ)
        constPathCLM z := ((constPathCLM : EuclidCoords ι d →L[ℝ]
          C(Set.Icc (0 : ℝ) T,EuclidCoords ι d)).hasFDerivAt).add_const _
    have h2 : HasFDerivAt (fun y => pathCompose F hF.continuous (U y)) (P.comp A) z :=
      (pathCompose_hasFDerivAt (hF.of_le (by simp)) (U z)).comp z hU.hasFDerivAt
    have h3 := h1.add ((pathIntegralCLM hT).hasFDerivAt.comp z h2)
    convert h3 using 1
    funext y
    exact flowPath_eq_integral hN hW hX hT ξ y
  have he := congrArg (fun L : EuclidCoords ι d →L[ℝ]
      C(Set.Icc (0 : ℝ) T,EuclidCoords ι d) => L v) hd.fderiv
  exact he

omit [DecidableEq ι] in
private theorem linear_solution_unique {A : ℝ → EuclidCoords ι d →L[ℝ] EuclidCoords ι d}
    {D H : ℝ → EuclidCoords ι d} {L : ℝ} (hA : Continuous A)
    (hAb : ∀ s, ‖A s‖ ≤ L) (hD : Continuous D) (hH : Continuous H)
    (h0 : D 0 = H 0) (hT : 0 ≤ T)
    (hd : ∀ s ∈ Set.Icc 0 T, D s = D 0 + ∫ r in 0..s, A r (D r))
    (hh : ∀ s ∈ Set.Icc 0 T, H s = H 0 + ∫ r in 0..s, A r (H r)) :
    D T = H T := by
  have he (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      D s-H s = ∫ r in 0..s, A r (D r-H r) := by
    rw [hd s hs, hh s hs, h0]
    simp only [map_sub]
    rw [intervalIntegral.integral_sub (f := fun r => A r (D r))
      (g := fun r => A r (H r))
      ((hA.clm_apply hD).intervalIntegrable 0 s) ((hA.clm_apply hH).intervalIntegrable 0 s)]
    abel
  have hc : Continuous (fun r => A r (D r-H r)) := hA.clm_apply (hD.sub hH)
  -- Use the right derivative of the difference on [0,T), by the fundamental theorem.
  apply sub_eq_zero.mp
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun s => A s (D s-H s)) (K := L) (a := 0) (b := T)
    (hD.sub hH).continuousOn (fun s hs => ?_) (by exact sub_eq_zero.mpr h0)
    (fun s _ => ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAb s) (norm_nonneg _)))
    T ⟨hT,le_rfl⟩
  apply (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt
    |>.congr_of_eventuallyEq_of_mem
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hs.2)] with r hr hr'
    exact he r ⟨hs.1.trans hr,hr'.le⟩
  · exact le_rfl

private theorem derivative_path_eq (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hT : 0 ≤ T) (ξ : N.Ω) (z v : EuclidCoords ι d) :
    let D := pathExtend hT (fderiv ℝ (flowPath (T := T) hX ξ) z v)
    ∀ s ∈ Set.Icc 0 T, D s = v + ∫ r in 0..s, fderiv ℝ (-euclidGrad W) (X ξ z r) (D r) := by
  dsimp only
  let U := flowPath (T := T) hX ξ
  let F := -euclidGrad W
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_grad hW.2.1).neg
  let D := fderiv ℝ U z v
  let P := pathApplyCLM (pathCompose (fderiv ℝ F) (hF.continuous_fderiv (by simp)) (U z))
  have he : D = constPathCLM v + pathIntegralCLM hT (P D) :=
    flowPath_linear_eq hN hW hX hT ξ z v
  intro s hs
  let q : Set.Icc (0 : ℝ) T := ⟨s,hs⟩
  have h := congrArg (fun u : C(Set.Icc (0 : ℝ) T,EuclidCoords ι d) => u q) he
  change D q = constPathCLM v q + pathIntegralCLM hT (P D) q at h
  rw [constPathCLM_apply, pathIntegralCLM_apply] at h
  change pathExtend hT D s = v + ∫ r in 0..s, fderiv ℝ F (X ξ z r) (pathExtend hT D r)
  rw [show s = (q : ℝ) from rfl, pathExtend_eq, h]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  let q' : Set.Icc (0 : ℝ) T := ⟨r,hr.1,hr.2.trans hs.2⟩
  change pathExtend hT (P D) q' = fderiv ℝ F (X ξ z q') (pathExtend hT D q')
  rw [pathExtend_eq, pathExtend_eq]
  dsimp only [P]
  rw [pathApplyCLM_apply, pathCompose_apply, flowPath_apply]

theorem EuclidFlowJacobian.proof : EuclidFlowJacobian.Stmt := by
  intro ι _ _ d γ b W N X _ hN hW hX
  let := N.space
  intro G hG ξ z t c e ht
  let U := flowPath (T := t) hX ξ
  let F := -euclidGrad W
  let v : EuclidCoords ι d := Pi.single e 1
  let D := pathExtend ht (fderiv ℝ U z v)
  let H : ℝ → EuclidCoords ι d := fun s k => G (ξ,z) s 0 k e
  let A : ℝ → EuclidCoords ι d →L[ℝ] EuclidCoords ι d := fun s => fderiv ℝ F (X ξ z s)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_grad hW.2.1).neg
  have hA : Continuous A := (hF.continuous_fderiv (by simp)).comp (hX.2 ξ z).1
  have hD : Continuous D := pathExtend_continuous ht _
  have hHd (s : ℝ) : HasDerivAt H (A s (H s)) s := by
    apply hasDerivAt_pi.mpr
    intro k
    rw [show A s (H s) k = -(∑ l, euclidHess W (X ξ z s) k l * H s l)
      from neg_grad_deriv hW ..]
    exact hG.2.2 (ξ,z) 0 s k e
  have hH : Continuous H := continuous_iff_continuousAt.mpr
    fun s => (hHd s).continuousAt
  have hH0 : H 0 = v := by
    funext k
    change G (ξ,z) 0 0 k e = (Pi.single e (1 : ℝ) : EuclidCoords ι d) k
    rw [hG.2.1 (ξ,z) 0]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hDe (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      D s = v + ∫ r in 0..s, A r (D r) :=
    derivative_path_eq hN hW hX ht ξ z v s hs
  have hD0 : D 0 = v := by rw [hDe 0 ⟨le_rfl,ht⟩]; simp
  have hHe (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      H s = H 0 + ∫ r in 0..s, A r (H r) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hHd r)
      ((hA.clm_apply hH).intervalIntegrable 0 s)]
    abel
  obtain ⟨L,hL⟩ := grad_lipschitz hW
  have hAb (s : ℝ) : ‖A s‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL.neg
  have hDH := linear_solution_unique hA hAb hD hH (hD0.trans hH0.symm) ht
    (fun s hs => by rw [hD0]; exact hDe s hs) hHe
  let q : Set.Icc (0 : ℝ) t := ⟨t,ht,le_rfl⟩
  have hco : (fun u => X ξ u t c) = fun u => U u q c := by
    funext u
    exact (congrFun (flowPath_apply hX ξ u q) c).symm
  have hUd := (flowPath_differentiable hN hW hX ht ξ).differentiable (by simp) z
  let V : C(Set.Icc (0 : ℝ) t,EuclidCoords ι d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj c).comp (ContinuousMap.evalCLM ℝ q)
  have hEval : HasFDerivAt (V ∘ U) (V.comp (fderiv ℝ U z)) z :=
    V.hasFDerivAt.comp z hUd.hasFDerivAt
  have hEval' : HasFDerivAt (fun u => U u q c) (V.comp (fderiv ℝ U z)) z := hEval
  rw [Bg.coordDeriv,hco,hEval'.fderiv]
  change fderiv ℝ U z v q c = H t c
  have he : D t = fderiv ℝ U z v q := pathExtend_eq ht _ q
  exact congrFun (he.symm.trans hDH) c

end
end SigmaModel
