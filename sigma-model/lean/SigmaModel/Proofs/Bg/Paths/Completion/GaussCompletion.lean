module

public import SigmaModel.Proofs.Bg.Lp.Moments.PowersStormer
public import SigmaModel.Proofs.Bg.Paths.Completion.Array

/-!
# GaussCompletion

The discrete mesh-limit coupling for the martingale at L8186 and the conditional
Gaussian comparison of L8205–L8236. The proof uses predictable covariance
correction and a weak subsequential limit on the three output coordinates.
-/

public section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix NNReal Topology

namespace SigmaModel.Bg.GaussCompletion

private noncomputable def clipTarget {d : ℕ} (cap : ℝ) (B : Cov d) : Cov d := by
  classical
  exact if B.PosSemidef ∧ B.trace ≤ cap then B else 0

private lemma clipTarget_measurable {d : ℕ} (cap : ℝ) :
    Measurable (clipTarget (d := d) cap) := by
  classical
  have htrace : Measurable (fun B : Cov d => B.trace) :=
    Finset.measurable_fun_sum _ fun _ _ => Matrix.measurable_apply
  have hm : MeasurableSet {B : Cov d | B.PosSemidef ∧ B.trace ≤ cap} :=
    Matrix.posSemidef_is_closed.measurableSet.inter (measurableSet_le htrace measurable_const)
  exact Measurable.ite hm measurable_id measurable_const

private lemma clipTarget_psd {d : ℕ} (cap : ℝ) (B : Cov d) :
    (clipTarget cap B).PosSemidef := by
  classical
  unfold clipTarget
  split_ifs with h
  · exact h.1
  · exact Matrix.PosSemidef.zero

private lemma clipTarget_trace {d : ℕ} {cap : ℝ} (hc : 0 ≤ cap) (B : Cov d) :
    (clipTarget cap B).trace ≤ cap := by
  classical
  unfold clipTarget
  split_ifs with h
  · exact h.2
  · simpa only [Matrix.trace_zero] using hc

private lemma clipTarget_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {B : Ω → Cov d} {cap : ℝ} (h : ∀ᵐ o ∂P, (B o).PosSemidef ∧ (B o).trace ≤ cap) :
    (fun o => clipTarget cap (B o)) =ᵐ[P] B := by
  classical
  filter_upwards [h] with o ho
  simp [clipTarget, ho]

private lemma quad_eq_coords {d : ℕ} (A : Cov d) (ξ : Amb d) :
    inner ℝ ξ (applyCov A ξ) = ∑ i, ∑ j, ξ i * A i j * ξ j := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem prove_completion : GaussCompletion.Stmt := by
  intro Ω mΩ P hP n d E U hE hU
  dsimp only
  intro F X B V K D hK hD hE₀ hX hUlim hcenter hB hV hfour hdiscrepancy
  let R (m : ℕ) : MeshRow P d (m + 1) := {
    filtration := F m
    step := X m
    target := fun k o => clipTarget (K / meshSize m) (B m k (E o))
    cap := K / meshSize m
    cap_nonneg := div_nonneg hK (meshSize_pos m).le
    step_measurable := fun k => (hX m k).1
    step_memLp := fun k => (hX m k).2
    centered := hcenter m
    target_measurable := fun k => (clipTarget_measurable _).comp ((hB m k).1.comp (hE₀ m))
    target_psd := fun k o => clipTarget_psd _ _
    target_trace := fun k o => clipTarget_trace (div_nonneg hK (meshSize_pos m).le) _ }
  have hBae (m : ℕ) (k : Fin (m + 1)) :
      (R m).target k =ᵐ[P] fun o => B m k (E o) :=
    clipTarget_ae ((hB m k).2)
  have hVae (m : ℕ) : (fun o => ∑ k, (R m).target k o) =ᵐ[P] fun o => V (E o) := by
    filter_upwards [ae_all_iff.mpr (hBae m), hV m] with o ho hv
    exact (Finset.sum_congr rfl fun k _ => ho k).trans hv
  let V₀ o := ∑ k, (R 0).target k o
  have hV₀ : Measurable V₀ := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    simp only [V₀, Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (((R 0).target_measurable k).mono ((R 0).filtration.le 0) le_rfl).eval_matrix
  have hV₀pos (o : Ω) : (V₀ o).PosSemidef := Matrix.posSemidef_sum _ fun k _ => (R 0).target_psd k o
  have hVsum (m : ℕ) : (fun o => ∑ k, (R m).target k o) =ᵐ[P] V₀ :=
    (hVae m).trans (hVae 0).symm
  have hq : Tendsto (rowFourth R) atTop (𝓝 0) := rowFourth_tendsto R hfour
  have hC (η : ℝ) (hη : 0 < η) : ∀ᶠ m in atTop,
      (∑ k, ∫⁻ o, ENNReal.ofReal (completionHS ((R m).source k o - (R m).target k o)) ∂P) ≤
        ENNReal.ofReal (D + η) := by
    filter_upwards [hdiscrepancy η hη] with m hm
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_))) hm
    apply lintegral_congr_ae
    filter_upwards [(R m).source_ae k, hBae m k] with o ha hb
    rw [ha, hb, conditionalCovariance_apply]
  let S (m : ℕ) (o : Ω) := ∑ k, X m k o
  have hS (m : ℕ) : Measurable (S m) :=
    Finset.measurable_fun_sum _ fun k _ => (hX m k).1.mono ((F m).le _) le_rfl
  let a := stepRegularization (rowFourth R)
  let γ (m : ℕ) := (R m).law (a m) hE
  let μ := probabilityLaw P (hE.aemeasurable.prodMk hU)
  let ν := gaussianJoint P hE hV₀
  have hμ : Tendsto (fun m => (γ m).map (fun z => (z.1, z.2.1))) atTop (𝓝 μ) := by
    have hEq (m : ℕ) :
        (γ m).map (fun z => (z.1, z.2.1)) =
          probabilityLaw P (hE.aemeasurable.prodMk (hS m).aemeasurable) :=
      Subtype.ext ((R m).law_source (a m) hE)
    simp_rw [hEq]
    exact tendsto_joint_of_truncated_edist P hE.aemeasurable hU
      (fun m => (hS m).aemeasurable) hUlim
  have hν : Tendsto (fun m => (γ m).map (fun z => (z.1, z.2.2))) atTop (𝓝 ν) :=
    row_law_target_tendsto R hK (fun _ => rfl) hq hE hE₀ hV₀ hV₀pos hVsum
  obtain ⟨γ₀, hμ₀, hν₀, hcost⟩ :=
    coupling_limit μ ν (ENNReal.ofReal (Real.sqrt d * D)) hμ hν
      (row_law_cost_eventually R PowersStormer.proof hD hq hC hE)
  refine ⟨γ₀, hμ₀, ?_, hcost⟩
  intro ξ φ hφ ⟨C, hC⟩
  let p (z : Amb n × Amb d × Amb d) : Amb n × Amb d := (z.1, z.2.2)
  let g (z : Amb n × Amb d) := φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
  have hp : Measurable p := by fun_prop
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have he := integral_map (μ := (γ₀ : Measure (Amb n × Amb d × Amb d))) hp.aemeasurable
    hg.aestronglyMeasurable
  rw [hν₀] at he
  change (∫ z, g (p z) ∂(γ₀ : Measure (Amb n × Amb d × Amb d))) = _
  rw [← he]
  change (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
    ∂(ν : Measure (Amb n × Amb d))) = _
  rw [gaussianJoint_char hE hV₀ hV₀pos ξ hφ hC]
  apply integral_congr_ae
  filter_upwards [hVae 0] with o ho
  change V₀ o = V (E o) at ho
  rw [ho, quad_eq_coords, gaussianChar]

end SigmaModel.Bg.GaussCompletion

namespace SigmaModel.Bg

theorem GaussCompletion.proof : GaussCompletion.Stmt := by
  exact GaussCompletion.prove_completion

end SigmaModel.Bg
