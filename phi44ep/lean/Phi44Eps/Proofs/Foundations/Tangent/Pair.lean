module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Tangent.First
import Phi44Eps.Proofs.Foundations.Tangent.Flow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The solution together with its tangent flow

The pair `U((u₀,w),t) = (Φ(u₀,t), J(u₀,t) w)` is itself the flow of a system: its drift is `(φ,w) ↦ (b(s,φ), ∂b(s,φ) w)`, and its
initial value is `(u₀,w)`. So `flow_tangent` applies to it. The derivative of the second component in the direction `(e,0)` is the second derivative of the
solution (`Second.lean`).
-/

public section

open MeasureTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

namespace Tangent

variable {X : Type} [Fintype X] [DecidableEq X] {b : ℝ≥0 → (X → ℝ) → X → ℝ} {f : ℝ≥0 → X → ℝ}

/-- The drift of the pair. -/
private noncomputable def pairDrift (b : ℝ≥0 → (X → ℝ) → X → ℝ) (s : ℝ) (p : (X → ℝ) × (X → ℝ)) : (X → ℝ) × (X → ℝ) :=
  (b s.toNNReal p.1, driftJacobian b s.toNNReal p.1 *ᵥ p.2)

/-- The derivative of the drift of the pair. -/
private noncomputable def pairDeriv (b : ℝ≥0 → (X → ℝ) → X → ℝ) (s : ℝ) (p : (X → ℝ) × (X → ℝ)) :
    (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) × (X → ℝ) :=
  ((fderiv ℝ (b s.toNNReal) p.1) ∘L ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.pi fun x => ∑ z, (driftJacobian b s.toNNReal p.1 x z • (ContinuousLinearMap.proj z ∘L ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)) +
      p.2 z • (fderiv ℝ (fun φ => driftJacobian b s.toNNReal φ x z) p.1 ∘L ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ))))

private theorem pairDeriv_fst (s : ℝ) (p v : (X → ℝ) × (X → ℝ)) : (pairDeriv b s p v).1 = driftJacobian b s.toNNReal p.1 *ᵥ v.1 := by
  simp [pairDeriv, fderiv_eq_mulVec]

private theorem pairDeriv_snd (s : ℝ) (p v : (X → ℝ) × (X → ℝ)) (x : X) : (pairDeriv b s p v).2 x =
    ∑ z, (driftJacobian b s.toNNReal p.1 x z * v.2 z + p.2 z * fderiv ℝ (fun φ => driftJacobian b s.toNNReal φ x z) p.1 v.1) := by
  simp [pairDeriv]

private theorem contDiff_jacobian (hd : ∀ t, ContDiff ℝ 2 (b t)) (t : ℝ≥0) (x y : X) : ContDiff ℝ 1 fun φ => driftJacobian b t φ x y := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (b t)) := (hd t).fderiv_right (by norm_num)
  exact contDiff_pi.1 (h1.clm_apply contDiff_const) x

private theorem hasFDerivAt_pairDrift (hd : ∀ t, ContDiff ℝ 2 (b t)) (s : ℝ) (p : (X → ℝ) × (X → ℝ)) :
    HasFDerivAt (pairDrift b s) (pairDeriv b s p) p := by
  refine HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.2 fun x => ?_)
  · exact (((hd _).differentiable (by norm_num)) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  · refine HasFDerivAt.fun_sum fun z _ => ?_
    refine HasFDerivAt.mul ?_ ?_
    · exact (((contDiff_jacobian hd s.toNNReal x z).differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) z) ∘L ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).hasFDerivAt

private theorem continuous_pairDrift (hb : Continuous (uncurry b)) (hJ : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) :
    Continuous (uncurry (pairDrift b)) := by
  have h1 : Continuous fun q : ℝ × (X → ℝ) × (X → ℝ) => (q.1.toNNReal, q.2.1) := by fun_prop
  exact (hb.comp h1).prodMk ((hJ.comp h1).matrix_mulVec (by fun_prop))

private theorem continuous_pairDeriv (hJ : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2)
    (hJ' : ∀ x y, Continuous fun p : ℝ≥0 × (X → ℝ) => fderiv ℝ (fun φ => driftJacobian b p.1 φ x y) p.2) : Continuous (uncurry (pairDeriv b)) := by
  have h1 : Continuous fun q : ℝ × (X → ℝ) × (X → ℝ) => (q.1.toNNReal, q.2.1) := by fun_prop
  refine continuous_clm_apply.2 fun v => ?_
  refine Continuous.prodMk (f := fun q : ℝ × (X → ℝ) × (X → ℝ) => (pairDeriv b q.1 q.2 v).1)
    (g := fun q : ℝ × (X → ℝ) × (X → ℝ) => (pairDeriv b q.1 q.2 v).2) ?_ (continuous_pi fun x => ?_)
  · simp only [pairDeriv_fst]
    exact (hJ.comp h1).matrix_mulVec continuous_const
  · simp only [pairDeriv_snd]
    refine continuous_finsetSum _ fun z _ => ?_
    have h2 : Continuous fun q : ℝ × (X → ℝ) × (X → ℝ) => driftJacobian b q.1.toNNReal q.2.1 x z := (hJ.comp h1).matrix_elem x z
    have h3 : Continuous fun q : ℝ × (X → ℝ) × (X → ℝ) => fderiv ℝ (fun φ => driftJacobian b q.1.toNNReal φ x z) q.2.1 v.1 :=
      ((hJ' x z).comp h1).clm_apply continuous_const
    exact (h2.mul continuous_const).add (((continuous_apply z).comp (continuous_snd.comp continuous_snd)).mul h3)

/-- The flow of the pair. -/
@[expose] noncomputable def pairFlow (Φ : (X → ℝ) → ℝ≥0 → X → ℝ) (J : (X → ℝ) → ℝ≥0 → Matrix X X ℝ) (p : (X → ℝ) × (X → ℝ)) (t : ℝ) : (X → ℝ) × (X → ℝ) :=
  (Φ p.1 t.toNNReal, J p.1 t.toNNReal *ᵥ p.2)

variable {Φ : (X → ℝ) → ℝ≥0 → X → ℝ} {J : (X → ℝ) → ℝ≥0 → Matrix X X ℝ}

omit [DecidableEq X] in
private theorem continuous_pairFlow (hΦ : Continuous (uncurry Φ)) (hJ : Continuous (uncurry J)) : Continuous (uncurry (pairFlow Φ J)) := by
  have h1 : Continuous fun q : ((X → ℝ) × (X → ℝ)) × ℝ => (q.1.1, q.2.toNNReal) := by fun_prop
  exact (hΦ.comp h1).prodMk ((hJ.comp h1).matrix_mulVec (by fun_prop))

/-- The tangent flow `J` is continuous, and `J w` solves the linearised equation. -/
private theorem jacobian_flow (hb : IsDissipativeDrift b) (hd : ∀ t, Differentiable ℝ (b t))
    (hJb : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) (hΦ : ∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀))
    (hJ : ∀ u₀ t, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' (J u₀ t)).toContinuousLinearMap u₀) :
    Continuous (uncurry J) ∧ ∀ u t, 0 ≤ t → ∀ w, J u t.toNNReal *ᵥ w =
      w + ∫ s in (0 : ℝ)..t, driftJacobian b s.toNNReal (Φ u s.toNNReal) *ᵥ (J u s.toNNReal *ᵥ w) := by
  obtain ⟨D, hD, hDd, hDe⟩ := forced_tangent hb hd hJb hΦ
  have hDJ : ∀ u (t : ℝ) (w : X → ℝ), 0 ≤ t → D u t w = J u t.toNNReal *ᵥ w := fun u t w ht => by
    rw [(hDd u t ht).unique (hJ u t.toNNReal)]
    exact Matrix.toLin'_apply _ _
  refine ⟨continuous_pi fun x => continuous_pi fun y => ?_, fun u t ht w => ?_⟩
  · have h1 : Continuous fun p : (X → ℝ) × ℝ≥0 => D p.1 p.2 (Pi.single y 1) x :=
      (continuous_apply x).comp ((hD.comp (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))).clm_apply continuous_const)
    refine h1.congr fun p => ?_
    rw [hDJ p.1 p.2 _ p.2.2, Real.toNNReal_coe, Matrix.mulVec_single_one]
    rfl
  · rw [← hDJ u t w ht, hDe u t ht w]
    refine congrArg (w + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    exact congrArg (driftJacobian b s.toNNReal (Φ u s.toNNReal) *ᵥ ·) (hDJ u s w hs.1)

private theorem pairFlow_eq (hb : Continuous (uncurry b)) (hJb : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2)
    (hΦ : ∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀)) (hU : Continuous (uncurry (pairFlow Φ J)))
    (hJe : ∀ u t, 0 ≤ t → ∀ w, J u t.toNNReal *ᵥ w = w + ∫ s in (0 : ℝ)..t, driftJacobian b s.toNNReal (Φ u s.toNNReal) *ᵥ (J u s.toNNReal *ᵥ w))
    (p : (X → ℝ) × (X → ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    pairFlow Φ J p t = p + (f t.toNNReal - f 0, 0) + ∫ s in (0 : ℝ)..t, pairDrift b s (pairFlow Φ J p s) := by
  have hc : Continuous fun s => pairDrift b s (pairFlow Φ J p s) :=
    (continuous_pairDrift hb hJb).comp (continuous_id.prodMk (hU.comp (continuous_const.prodMk continuous_id)))
  have h1 := (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  have h2 := (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  refine Prod.ext ?_ ?_
  · have h3 := forced_vector hb (hΦ p.1).2 ht
    rw [(hΦ p.1).1] at h3
    exact h3.trans (congrArg (p.1 + (f t.toNNReal - f 0) + ·) h1)
  · refine (hJe p.1 t ht p.2).trans ?_
    rw [Prod.snd_add, Prod.snd_add, add_zero]
    exact congrArg (p.2 + ·) h2

/-- The second component of the equation for the derivative of the pair, in a direction `(e,0)`. -/
private theorem pair_snd_eq {G : (X → ℝ) × (X → ℝ) → ℝ → (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) × (X → ℝ)} {U : ℝ → (X → ℝ) × (X → ℝ)}
    {p : (X → ℝ) × (X → ℝ)} {t : ℝ} (hc : Continuous fun s => pairDeriv b s (U s) ∘L G p s)
    (hG : G p t = ContinuousLinearMap.id ℝ _ + ∫ s in (0 : ℝ)..t, pairDeriv b s (U s) ∘L G p s) (e : X → ℝ) (x : X) :
    (G p t (e, 0)).2 x = ∫ s in (0 : ℝ)..t, (pairDeriv b s (U s) (G p s (e, 0))).2 x := by
  have hc' : Continuous fun s => pairDeriv b s (U s) (G p s (e, 0)) := hc.clm_apply continuous_const
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) ∘L ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).intervalIntegral_comp_comm
    (hc'.intervalIntegrable (μ := volume) 0 t)
  have h2 : G p t (e, 0) = (e, 0) + ∫ s in (0 : ℝ)..t, pairDeriv b s (U s) (G p s (e, 0)) := by
    nth_rw 1 [hG]
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    rfl
  rw [h2, Prod.snd_add, zero_add]
  exact h1.symm

private theorem pairFlow_tangent (hb : Continuous (uncurry b)) (hd : ∀ t, ContDiff ℝ 2 (b t))
    (hJb : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2)
    (hF' : Continuous (uncurry (pairDeriv b))) (hU : Continuous (uncurry (pairFlow Φ J)))
    (hUe : ∀ p t, 0 ≤ t → pairFlow Φ J p t = p + (f t.toNNReal - f 0, 0) + ∫ s in (0 : ℝ)..t, pairDrift b s (pairFlow Φ J p s)) :
    ∃ G : (X → ℝ) × (X → ℝ) → ℝ → (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) × (X → ℝ), Continuous (uncurry G) ∧
      (∀ p t, 0 ≤ t → HasFDerivAt (fun q => pairFlow Φ J q t) (G p t) p) ∧
      ∀ p t, 0 ≤ t → G p t = ContinuousLinearMap.id ℝ _ + ∫ s in (0 : ℝ)..t, pairDeriv b s (pairFlow Φ J p s) ∘L G p s :=
  flow_tangent (E := (X → ℝ) × (X → ℝ)) (F := pairDrift b) (F' := pairDeriv b) (c := fun t => (f t.toNNReal - f 0, 0)) (U := pairFlow Φ J)
    (continuous_pairDrift hb hJb) (hasFDerivAt_pairDrift hd) hF' hU hUe

private theorem pairFlow_fst (hJ : ∀ u₀ t, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' (J u₀ t)).toContinuousLinearMap u₀)
    {L : (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) × (X → ℝ)} {p : (X → ℝ) × (X → ℝ)} {s : ℝ} (hL : HasFDerivAt (fun q => pairFlow Φ J q s) L p) (e : X → ℝ) :
    (L (e, 0)).1 = J p.1 s.toNNReal *ᵥ e := by
  have h1 : HasFDerivAt (fun q : (X → ℝ) × (X → ℝ) => Φ q.1 s.toNNReal) (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ) ∘L L) p := hL.fst
  have h2 : HasFDerivAt (fun q : (X → ℝ) × (X → ℝ) => Φ q.1 s.toNNReal)
      ((Matrix.toLin' (J p.1 s.toNNReal)).toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ)) p :=
    (hJ p.1 s.toNNReal).comp p hasFDerivAt_fst
  have h3 := DFunLike.congr_fun (h1.unique h2) (e, 0)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using h3

/-- The derivative of the flow of the pair. -/
theorem pair_tangent (hb : IsDissipativeDrift b) (hd : ∀ t, ContDiff ℝ 2 (b t))
    (hJb : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2)
    (hJb' : ∀ x y, Continuous fun p : ℝ≥0 × (X → ℝ) => fderiv ℝ (fun φ => driftJacobian b p.1 φ x y) p.2)
    (hΦ : ∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀))
    (hJ : ∀ u₀ t, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' (J u₀ t)).toContinuousLinearMap u₀) :
    ∃ G : (X → ℝ) × (X → ℝ) → ℝ → (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) × (X → ℝ), Continuous (uncurry G) ∧
      (∀ p t, 0 ≤ t → HasFDerivAt (fun q => pairFlow Φ J q t) (G p t) p) ∧
      ∀ p t, 0 ≤ t → ∀ e x, (G p t (e, 0)).2 x = ∫ s in (0 : ℝ)..t, ∑ z, (driftJacobian b s.toNNReal (Φ p.1 s.toNNReal) x z * (G p s (e, 0)).2 z +
        (J p.1 s.toNNReal *ᵥ p.2) z * fderiv ℝ (fun φ => driftJacobian b s.toNNReal φ x z) (Φ p.1 s.toNNReal) (J p.1 s.toNNReal *ᵥ e)) := by
  obtain ⟨hJc, hJe⟩ := jacobian_flow hb (fun t => (hd t).differentiable (by norm_num)) hJb hΦ hJ
  have hU := continuous_pairFlow (forced_continuous hb hΦ) hJc
  have hF' := continuous_pairDeriv hJb hJb'
  obtain ⟨G, hG, hGd, hGe⟩ := pairFlow_tangent hb.continuous hd hJb hF' hU (pairFlow_eq hb.continuous hJb hΦ hU hJe)
  refine ⟨G, hG, hGd, fun p t ht e x => ?_⟩
  have h1 : Continuous fun s : ℝ => (p, s) := by fun_prop
  have hc : Continuous fun s : ℝ => pairDeriv b s (pairFlow Φ J p s) ∘L G p s :=
    (hF'.comp (continuous_id.prodMk (hU.comp h1))).clm_comp (hG.comp h1)
  refine (pair_snd_eq hc (hGe p t ht) e x).trans (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le ht] at hs
  refine (pairDeriv_snd s _ _ x).trans ?_
  rw [pairFlow_fst hJ (hGd p s hs.1) e]
  simp only [pairFlow]

end Tangent

end Phi44Eps.Proofs
