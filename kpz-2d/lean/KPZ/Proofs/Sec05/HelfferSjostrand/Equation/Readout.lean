module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Jets
public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Cylinder
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Spatial testing of the height and tangent equations

Integrating against a spatial test is a continuous linear operation on the
compact restrictions in (2.4), with separate height and tangent coordinates.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.HelfferSjostrand.Equation

variable {l : ℝ≥0∞} {m : ℕ}

private noncomputable def asRepresentative (l : ℝ≥0∞) (x : Plane) : Representatives l :=
  open Classical in
  if hx : x ∈ Representatives l then ⟨x, hx⟩
  else ⟨0, by simpa only [Metric.mem_closedBall, dist_self] using ENNReal.toReal_nonneg⟩

private theorem asRepresentative_measurable (l : ℝ≥0∞) : Measurable (asRepresentative l) := by
  apply measurable_of_restrict_of_restrict_compl (s := Representatives l)
    Metric.isClosed_closedBall.measurableSet
  · have H : (fun x : Representatives l => asRepresentative l x) = id := by
      funext x
      simp only [asRepresentative, dite_eq_left x.2, Subtype.coe_eta, id_eq]
    change Measurable (fun x : Representatives l => asRepresentative l x)
    simpa only [H] using (measurable_id : Measurable (id : Representatives l → Representatives l))
  · have H (x : {x : Plane // x ∉ (Representatives l : Set Plane)}) : asRepresentative l x =
        ⟨0, by simpa only [Metric.mem_closedBall, dist_self] using ENNReal.toReal_nonneg⟩ := by
      simp only [asRepresentative, dite_eq_right x.2]
    change Measurable (fun x : {x : Plane // x ∉ (Representatives l : Set Plane)} =>
      asRepresentative l x)
    simp only [H, measurable_const]

private theorem weighted_compact_integrable (g : C(Representatives l, ℝ)) {e : Plane → ℝ}
    (he : IntegrableOn e (cell l)) :
    IntegrableOn (fun x => g (asRepresentative l x) * e x) (cell l) :=
  he.bdd_mul ((g.continuous.measurable.comp (asRepresentative_measurable l)).aestronglyMeasurable)
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm g (asRepresentative l x))

private noncomputable def compactFunctional (e : Plane → ℝ) (he : IntegrableOn e (cell l)) :
    C(Representatives l, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x in cell l, g (asRepresentative l x) * e x
      map_add' := fun g h => by
        simp_rw [ContinuousMap.add_apply, add_mul]
        exact integral_add (weighted_compact_integrable g he) (weighted_compact_integrable h he)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_assoc]
        exact integral_const_mul _ _ }
    (∫ x in cell l, ‖e x‖) (fun g => by
      calc
        ‖∫ x in cell l, g (asRepresentative l x) * e x‖ ≤
            ∫ x in cell l, ‖g (asRepresentative l x) * e x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in cell l, ‖g‖ * ‖e x‖ := by
          apply integral_mono (weighted_compact_integrable g he).norm (he.norm.const_mul _)
          intro x
          change ‖g (asRepresentative l x) * e x‖ ≤ ‖g‖ * ‖e x‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _)
        _ = _ := by rw [integral_const_mul, mul_comm])

/-- The vector of spatial modes of a compactly restricted height. -/
public noncomputable def compactReadout (e : Fin m → Plane → ℝ)
    (he : ∀ i, IntegrableOn (e i) (cell l)) :
    C(Representatives l, ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => compactFunctional (e i) (he i)

private theorem compactReadout_apply (e : Fin m → Plane → ℝ)
    (he : ∀ i, IntegrableOn (e i) (cell l)) (g : C(Representatives l, ℝ)) (i : Fin m) :
    compactReadout e he g i = ∫ x in cell l, g (asRepresentative l x) * e i x := by
  unfold compactReadout compactFunctional
  rfl

public theorem compactReadout_agree (hl : 0 < l) (hlt : l < ⊤)
    (e : Fin m → Plane → ℝ) (hc : ∀ i, Continuous (e i))
    (he : ∀ i, IntegrableOn (e i) (cell l)) {g : C(Representatives l, ℝ)} {u : PeriodicHeight l}
    (heq : ∀ x : Representatives l, g x = u.1 x) :
    compactReadout e he g = cylinderReadout hl hlt e hc u := by
  funext i
  rw [compactReadout_apply, cylinderReadout_apply]
  apply setIntegral_congr_fun (Maps.measurableSet_cell l)
  intro x hx
  have hx' : x ∈ Representatives l := cell_subset_ball hl hlt hx
  have hex : asRepresentative l x = ⟨x, hx'⟩ := by
    unfold asRepresentative
    rw [dite_eq_left hx']
  change g (asRepresentative l x) * e i x = u.1 x * e i x
  rw [hex, heq]

/-- Linear projection onto the coordinates of the height. -/
@[expose] public noncomputable def heightBlock (m : ℕ) :
    (Fin (m + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)

/-- Linear projection onto the coordinates of the tangent direction. -/
@[expose] public noncomputable def tangentBlock (m : ℕ) :
    (Fin (m + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd m i)

@[simp] public theorem heightBlock_append (u v : Fin m → ℝ) :
    heightBlock m (Fin.append u v) = u := by
  funext i
  exact Fin.append_left u v i

@[simp] public theorem tangentBlock_append (u v : Fin m → ℝ) :
    tangentBlock m (Fin.append u v) = v := by
  funext i
  exact Fin.append_right u v i

/-- Concatenation of two finite linear observations. -/
public noncomputable def appendCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L R : E →L[ℝ] (Fin m → ℝ)) : E →L[ℝ] (Fin (m + m) → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j => (ContinuousLinearMap.proj j).comp L)
    (fun j => (ContinuousLinearMap.proj j).comp R) i

@[simp] public theorem appendCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L R : E →L[ℝ] (Fin m → ℝ)) (g : E) :
    appendCLM L R g = Fin.append (L g) (R g) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [appendCLM, ContinuousLinearMap.pi_apply, Fin.addCases_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Fin.append_left]
  · simp only [appendCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Fin.append_right]

end KPZ.HelfferSjostrand.Equation
