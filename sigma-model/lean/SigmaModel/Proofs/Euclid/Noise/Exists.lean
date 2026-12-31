module

public import SigmaModel.Proofs.Euclid.Noise.Scalar
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Euclidean Brownian noise by independent scalar paths
P2:L2570.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace SigmaModel

noncomputable section

private theorem gaussian_const {I : Type*} [Fintype I] [DecidableEq I]
    (v : ℝ) (hv : 0 ≤ v) :
    Bg.gaussianCoords (0 : I → ℝ) (v • (1 : Matrix I I ℝ)) =
      Measure.pi (fun _ : I => gaussianReal 0 v.toNNReal) := by
  rw [Matrix.smul_one_eq_diagonal, EuclidNoiseProof.gaussianCoords_diagonal _ (fun _ => hv)]

private theorem scalar_increment_law (N : EuclidNoise Unit 1) (b : ℝ)
    (hb : 0 < b) (hN : N.IsBrownian b) (m : ℕ) (s t : Fin m → ℝ)
    (hst : ∀ i, 0 ≤ s i ∧ s i ≤ t i) (hord : ∀ i j, i < j → t i ≤ s j) :
    letI := N.space
    N.law.map (fun ξ i => N.path ξ (t i) ((),0) - N.path ξ (s i) ((),0)) =
      Measure.pi (fun i => gaussianReal 0 (2 * (t i - s i) / b).toNNReal) := by
  let := N.space
  have h := hN.2.2.2 m s t hst hord
  let F := fun z : Fin m → EuclidCoords Unit 1 => fun i => z i ((),0)
  have hF : Measurable F := by fun_prop
  have hpath (r : ℝ) : Measurable (fun ξ => N.path ξ r) :=
    hN.2.1.comp (measurable_id.prodMk measurable_const)
  have hinc : Measurable (fun ξ i => N.path ξ (t i) - N.path ξ (s i)) :=
    measurable_pi_iff.mpr fun i => (hpath _).sub (hpath _)
  have h' := congrArg (Measure.map F) h
  rw [Measure.map_map hF hinc] at h'
  have hg (i : Fin m) := gaussian_const (I := EuclidCoord Unit 1) (2 * (t i - s i) / b)
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hst i).2)) hb.le)
  simp_rw [hg] at h'
  rw [show F = (fun z i => z i ((),0)) from rfl, Measure.pi_map_pi
    (fun _ => (measurable_pi_apply ((),0)).aemeasurable)] at h'
  simpa only [Function.comp_def, Pi.sub_apply,
    (measurePreserving_eval _ ((), (0 : Fin 1))).map_eq] using h'

private theorem product_increment_law {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (F : Ω → Fin m → ℝ)
    (hF : Measurable F) (v : Fin m → ℝ≥0)
    (hlaw : μ.map F = Measure.pi (fun i => gaussianReal 0 (v i))) :
    (Measure.pi (fun _ : I => μ)).map (fun ξ i c => F (ξ c) i) =
      Measure.pi (fun i => Measure.pi (fun _ : I => gaussianReal 0 (v i))) := by
  let P := Measure.pi (fun _ : I => μ)
  let X := fun (c : I) (i : Fin m) (ξ : I → Ω) => F (ξ c) i
  have hm (c : I) (i : Fin m) : Measurable (X c i) := by
    exact (measurable_pi_apply i).comp (hF.comp (measurable_pi_apply c))
  have hl (c : I) : P.map (fun ξ i => X c i ξ) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
    change P.map (F ∘ Function.eval c) = _
    rw [← Measure.map_map hF (measurable_pi_apply c), (measurePreserving_eval _ c).map_eq, hlaw]
  have hl' (c : I) (i : Fin m) : P.map (X c i) = gaussianReal 0 (v i) := by
    change P.map ((Function.eval i) ∘ (fun ξ j => X c j ξ)) = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr (hm c)),
      hl c, (measurePreserving_eval _ i).map_eq]
  have hi : iIndepFun (fun c ξ i => X c i ξ) P :=
    iIndepFun_pi (fun _ => hF.aemeasurable)
  have hj (c : I) : iIndepFun (X c) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm c i).aemeasurable)).2
    rw [hl c]
    simp_rw [hl' c]
  have hall := iIndepFun_uncurry' hm hi hj
  let Q := Measure.pi (fun i : Fin m => Measure.pi (fun _ : I => gaussianReal 0 (v i)))
  let Y := fun (i : Fin m) (c : I) (z : Fin m → I → ℝ) => z i c
  have hy (i : Fin m) (c : I) : Measurable (Y i c) :=
    (measurable_pi_apply c).comp (measurable_pi_apply i)
  have hQ : iIndepFun (fun i z c => Y i c z) Q :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hQi (i : Fin m) : iIndepFun (Y i) Q := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun c => (hy i c).aemeasurable)).2
    have he := (measurePreserving_eval
      (fun i : Fin m => Measure.pi (fun _ : I => gaussianReal 0 (v i))) i).map_eq
    change Q.map (Function.eval i) = _ 
    rw [he]
    congr 1
    funext c
    change _ = Q.map (Function.eval c ∘ Function.eval i)
    rw [← Measure.map_map (measurable_pi_apply c) (measurable_pi_apply i), he,
      (measurePreserving_eval _ c).map_eq]
  have hflat := iIndepFun_uncurry' hy hQ hQi
  have hflat' := hall.precomp (g := fun p : Fin m × I => p.swap) Prod.swap_injective
  let e : (Fin m → I → ℝ) ≃ᵐ (Fin m × I → ℝ) :=
    { toEquiv := Equiv.curry (Fin m) I ℝ |>.symm
      measurable_toFun := by fun_prop
      measurable_invFun := measurable_pi_iff.mpr fun i =>
        measurable_pi_iff.mpr fun c => measurable_pi_apply (i,c) }
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (by fun_prop)]
  change P.map (fun ξ (p : Fin m × I) => X p.2 p.1 ξ) =
    Q.map (fun z (p : Fin m × I) => Y p.1 p.2 z)
  have hx : iIndepFun (fun (p : Fin m × I) ξ => X p.2 p.1 ξ) P := hflat'
  have hxmap := hx.map_fun_eq_pi_map (fun p : Fin m × I => (hm p.2 p.1).aemeasurable)
  have hymap := hflat.map_fun_eq_pi_map (fun p : Fin m × I => (hy p.1 p.2).aemeasurable)
  refine hxmap.trans (Eq.trans ?_ hymap.symm)
  congr 1
  funext p
  rw [hl' p.2 p.1]
  change _ = Q.map (Function.eval p.2 ∘ Function.eval p.1)
  rw [← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
      (measurePreserving_eval _ p.1).map_eq, (measurePreserving_eval _ p.2).map_eq]

theorem EuclidNoiseExists.proof : EuclidNoiseExists.Stmt := by
  intro ι _ _ d b hb
  classical
  obtain ⟨N, hN⟩ := EuclidScalarNoise.proof b hb
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  let I := EuclidCoord ι d
  let M : EuclidNoise ι d :=
    ⟨I → N.Ω, inferInstance, Measure.pi (fun _ => N.law),
      fun ξ t c => N.path (ξ c) t ((),0)⟩
  refine ⟨M, inferInstance, ?_, ?_, ?_⟩
  · change Measurable (fun p : (I → N.Ω) × ℝ => fun c => N.path (p.1 c) p.2 ((),0))
    apply measurable_pi_iff.mpr
    intro c
    have hm : Measurable (fun p : (I → N.Ω) × ℝ => (p.1 c, p.2)) :=
      ((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd
    exact (measurable_pi_apply ((), (0 : Fin 1))).comp (hN.2.1.comp hm)
  · intro ξ
    constructor
    · apply continuous_pi
      intro c
      change Continuous (fun t => N.path (ξ c) t ((),0))
      exact (continuous_apply ((), (0 : Fin 1))).comp (hN.2.2.1 (ξ c)).1
    · funext c
      exact congrFun (hN.2.2.1 (ξ c)).2 ((),0)
  · intro m s t hst hord
    let F : N.Ω → Fin m → ℝ := fun ξ i =>
      N.path ξ (t i) ((),0) - N.path ξ (s i) ((),0)
    have hpath (r : ℝ) : Measurable (fun ξ => N.path ξ r) :=
      hN.2.1.comp (measurable_id.prodMk measurable_const)
    have hF : Measurable F := measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply _).comp (hpath _)).sub ((measurable_pi_apply _).comp (hpath _))
    change (Measure.pi (fun _ : I => N.law)).map (fun ξ i c => F (ξ c) i) = _
    rw [product_increment_law N.law F hF _ (scalar_increment_law N b hb hN m s t hst hord)]
    congr 1
    funext i
    symm
    exact gaussian_const _ (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hst i).2)) hb.le)

end
end SigmaModel
