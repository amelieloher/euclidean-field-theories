module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
public import Phi44.Proofs.Foundations.GPPS.Expand.LatticeEnergy
import Phi44.Proofs.S9.Moment.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The boundary field and its exponential tilt, as used at phi44.tex lines 2775 and 2789. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.Extremal

open GPPS GPPSExpand

/-- The box log density with the exterior half-squares canceled. -/
@[expose] public noncomputable def correctedLog (g m h : ℝ) (U : Finset Site) (η : Field)
    (z : U → ℝ) : ℝ :=
  -localEnergy g m h U (glue U z η) + exteriorConstant U η

/-- The change of the interior log density after changing boundary and field. -/
public theorem corrected_log_difference (g m h k : ℝ) (U : Finset Site)
    (η ξ : Field) (z : U → ℝ) :
    correctedLog g m k U ξ z =
      correctedLog g m h U η z +
        ∑ x : U, (latticeGhostField U ξ k x - latticeGhostField U η h x) * z x := by
  unfold correctedLog
  rw [localEnergy_decomposition, localEnergy_decomposition]
  have hi : internalCross U (glue U z ξ) = internalCross U (glue U z η) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
    by_cases hy : x + unitVec i ∈ U <;> simp [hy, glue, hx]
  rw [hi]
  have hsum (θ : Field) (t : ℝ) :
      (∑ x ∈ U, (g / 4 * (glue U z θ x) ^ 4 + (8 + m) / 2 * (glue U z θ x) ^ 2 -
        latticeGhostField U θ t x * glue U z θ x)) =
      ∑ x : U, (g / 4 * z x ^ 4 + (8 + m) / 2 * z x ^ 2 - latticeGhostField U θ t x * z x) := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by simp only [glue, dite_eq_left x.property]
  rw [hsum, hsum]
  have he : ∀ x : U,
      (g / 4 * z x ^ 4 + (8 + m) / 2 * z x ^ 2 - latticeGhostField U ξ k x * z x) -
        (g / 4 * z x ^ 4 + (8 + m) / 2 * z x ^ 2 - latticeGhostField U η h x * z x) =
        -(latticeGhostField U ξ k x - latticeGhostField U η h x) * z x := by
    intro x
    ring
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset U)) rfl (fun x _ => he x)
  simp only [neg_mul, Finset.sum_neg_distrib] at hs
  rw [Finset.sum_sub_distrib] at hs
  linarith only [hs]

private theorem extendSpins_eq_glue (U : Finset Site) (η : Field) :
    Moment.extendSpins U η = fun z => glue U z η := by
  funext z y
  simp only [Moment.extendSpins, glue]

private theorem raw_weight_integrable {g : ℝ} (hg : 0 < g) (m h : ℝ)
    (U : Finset Site) (η : Field) :
    Integrable (fun z : U → ℝ => Real.exp (-localEnergy g m h U (glue U z η))) := by
  have hi := Moment.integrable_spinWeight Moment.latticeStep U hg m h η
  unfold Moment.spinWeight at hi
  simpa only [Moment.energy_lattice, dataLocalEnergy_uniform, extendSpins_eq_glue] using hi

/-- The volume weight is integrable, including for large exterior configurations. -/
public theorem corrected_weight_integrable {g : ℝ} (hg : 0 < g) (m h : ℝ)
    (U : Finset Site) (η : Field) :
    Integrable (fun z => Real.exp (correctedLog g m h U η z)) := by
  simp only [correctedLog, Real.exp_add]
  exact (raw_weight_integrable hg m h U η).mul_const _

private theorem tilt_add_constant {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : Integrable (fun x => Real.exp (f x)) ν)
    (c : ℝ) [NeZero ν] :
    ν.tilted (fun x => f x + c) = ν.tilted f := by
  have hp := isProbabilityMeasure_tilted hf
  let : IsProbabilityMeasure (ν.tilted f) := hp
  rw [← show f + (fun _ => c) = (fun x => f x + c) from rfl, ← tilted_tilted hf, tilted_const]

/-- The finite-dimensional specification uses the corrected density. -/
public theorem specification_corrected_tilt {g : ℝ} (hg : 0 < g) (m h : ℝ)
    (U : Finset Site) (η : Field) :
    specification g m h U η =
      (volume.tilted (correctedLog g m h U η)).map (fun z => glue U z η) := by
  unfold correctedLog
  rw [tilt_add_constant (raw_weight_integrable hg m h U η)]
  simpa only [Moment.energy_lattice, dataLocalEnergy_uniform, extendSpins_eq_glue] using
    (Moment.specification_as_tilt hg m h U η)

private theorem ghost_order {U : Finset Site} {η ξ : Field}
    (h : ∀ z, IsExteriorNeighbour U z → η z ≤ ξ z) (x : U) :
    latticeGhostField U η 0 x ≤ latticeGhostField U ξ 0 x := by
  unfold latticeGhostField
  gcongr with k _
  · split
    · exact le_rfl
    · rename_i hnot
      exact h _ ⟨hnot, k, Or.inr (by simpa only [add_sub_cancel_right] using x.property)⟩
  · split
    · exact le_rfl
    · rename_i hnot
      exact h _ ⟨hnot, k, Or.inl (by simpa only [sub_add_cancel] using x.property)⟩

private theorem tilt_mono {U : Finset Site} {ν : Measure (U → ℝ)} [IsProbabilityMeasure ν]
    {F H : (U → ℝ) → ℝ} (hF : Continuous F) (hH : Continuous H) (hmono : Monotone H)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (hFKG : ∀ G : (U → ℝ) → ℝ, Continuous G → Monotone G → (∃ M, ∀ z, |G z| ≤ M) →
      (∫ z, F z ∂ν) * (∫ z, G z ∂ν) ≤ ∫ z, F z * G z ∂ν)
    (hi : Integrable (fun z => Real.exp (H z)) ν) :
    (∫ z, F z ∂ν) ≤ ∫ z, F z ∂ν.tilted H := by
  let G (n : ℕ) (z : U → ℝ) := min (n : ℝ) (Real.exp (H z))
  have hG (n : ℕ) : Continuous (G n) := continuous_const.min (Real.continuous_exp.comp hH)
  have hn (n : ℕ) (z : U → ℝ) : 0 ≤ G n z := le_min (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have he (z : U → ℝ) : ∀ᶠ n in atTop, G n z = Real.exp (H z) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp (H z))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact min_eq_right (hk.trans (Nat.cast_le.mpr hn))
  have hlim (f : (U → ℝ) → ℝ) (hf : Measurable f) (D : ℝ)
      (hd : ∀ z, |f z| ≤ D) :
      Tendsto (fun n => ∫ z, f z * G n z ∂ν) atTop (𝓝 (∫ z, f z * Real.exp (H z) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => D * Real.exp (H z))
      (fun n => (hf.mul (hG n).measurable).aestronglyMeasurable)
      (hi.const_mul _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n z)]
      exact mul_le_mul (hd z) (min_le_right _ _) (hn n z) ((abs_nonneg _).trans (hd z))
    · exact tendsto_const_nhds.congr' ((he z).mono fun n hn => congrArg (f z * ·) hn.symm)
  have hGlim := hlim (fun _ => 1) measurable_const 1 (fun _ => by simp)
  simp only [one_mul] at hGlim
  have hle : (∫ z, F z ∂ν) * (∫ z, Real.exp (H z) ∂ν) ≤
      ∫ z, F z * Real.exp (H z) ∂ν :=
    le_of_tendsto_of_tendsto (hGlim.const_mul _) (hlim F hF.measurable C hC)
      (Eventually.of_forall fun n => hFKG _ (hG n)
        (fun _ _ h => min_le_min_left _ (Real.exp_le_exp.mpr (hmono h)))
        ⟨n, fun z => by rw [abs_of_nonneg (hn n z)]; exact min_le_left _ _⟩)
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm (Real.exp _), mul_comm (Real.exp _) (F _),
    integral_mul_const]
  exact (le_div_iff₀ (integral_exp_pos hi)).mpr hle

private theorem restrict_integral {g : ℝ} (hg : 0 < g) (m h : ℝ) (U : Finset Site)
    (η : Field) {F : (U → ℝ) → ℝ} (hF : Measurable F) :
    (∫ φ, F (restrictTo U φ) ∂specification g m h U η) =
      ∫ z, F z ∂volume.tilted (correctedLog g m h U η) := by
  have hr : Measurable (restrictTo U) := Measurable.of_eval fun x => measurable_pi_apply x.val
  rw [specification_corrected_tilt hg, integral_map (measurable_glue U η).aemeasurable
    (show Measurable (fun φ => F (restrictTo U φ)) from hF.comp hr).aestronglyMeasurable]
  have he (z : U → ℝ) : restrictTo U (glue U z η) = z := by
    funext x
    simp only [restrictTo, glue, dite_eq_left x.property]
  simp_rw [he]

/-- FKG gives stochastic increase under an increase of the exterior spins. -/
public theorem boundary_order (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (m : ℝ) {U V : Finset Site} (hVU : V ⊆ U)
    (η ξ : Field) (hηξ : ∀ z, IsExteriorNeighbour U z → η z ≤ ξ z)
    (F : (V → ℝ) → ℝ) (hF : Continuous F) (hm : Monotone F) (hb : ∃ C, ∀ z, |F z| ≤ C) :
    (∫ φ, F (restrictTo V φ) ∂specification g m 0 U η) ≤
      ∫ φ, F (restrictTo V φ) ∂specification g m 0 U ξ := by
  let J (z : U → ℝ) := F (fun x : V => z ⟨x, hVU x.property⟩)
  have hc : Continuous J := hF.comp (continuous_pi fun x => continuous_apply _)
  have hJ : Monotone J := fun _ _ h => hm fun x => h ⟨x, hVU x.property⟩
  change (∫ φ, J (restrictTo U φ) ∂specification g m 0 U η) ≤
    ∫ φ, J (restrictTo U φ) ∂specification g m 0 U ξ
  rw [restrict_integral hg m 0 U η hc.measurable, restrict_integral hg m 0 U ξ hc.measurable]
  let A := correctedLog g m 0 U η
  let H (z : U → ℝ) :=
    ∑ x : U, (latticeGhostField U ξ 0 x - latticeGhostField U η 0 x) * z x
  have hA := corrected_weight_integrable hg m 0 U η
  have he : A + H = correctedLog g m 0 U ξ :=
    funext fun z => (corrected_log_difference g m 0 0 U η ξ z).symm
  have hi : Integrable (fun z => Real.exp (H z)) (volume.tilted A) := by
    rw [integrable_tilted_iff hA]
    simp only [smul_eq_mul, ← Real.exp_add]
    change Integrable (fun z => Real.exp ((A + H) z)) volume
    rw [he]
    exact corrected_weight_integrable hg m 0 U ξ
  rw [← he, ← tilted_tilted hA]
  let : IsProbabilityMeasure (volume.tilted A) := isProbabilityMeasure_tilted hA
  obtain ⟨C, hC⟩ := hb
  refine tilt_mono hc (by unfold H; fun_prop) (fun _ _ h => ?_)
    (fun z => hC _) (fun G hG hmono hbound => ?_) hi
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr (ghost_order hηξ x))
  · have hh := hfkg g hg m 0 U η U J G hc hG hJ hmono ⟨C, fun _ => hC _⟩ hbound
    rwa [restrict_integral hg m 0 U η hc.measurable,
      restrict_integral hg m 0 U η hG.measurable,
      restrict_integral hg m 0 U η (show Measurable (fun z => J z * G z) from hc.measurable.mul hG.measurable)] at hh

end Phi44.Proofs.Extremal
