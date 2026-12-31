module

public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality
public import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Bounds for the trace ratio

TraceRatioBounds at L4753, L4763 and L4778.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.FormCalc.Cost

open Bg

private theorem rotation_cost_bounds {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (pen : ℝ) (hp : 0 < pen) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    0 ≤ rotCost ν pen A ∧
      (Fintype.card ι : ℝ) * rotCost ν pen A ≤ oneFormSq ν (rotField A) := by
  have h := CostSmooth.cost_as_projection ν hc pen hp A hA
  have hform := ((LinkCosts.proof ι n ν hc).1 A hA).1
  have hn := ((LinkFields.proof ι n ν).1 _ hform).2
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  let G := extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1
  let U := oneCls ℝ ν (rotField A)
  change rotCost ν pen A = ‖minPair G U‖ ^ 2 / Fintype.card ι at h
  have hb : ‖minPair G U‖ ≤ ‖U‖ := by
    have he := G.norm_starProjection_apply_le (WithLp.toLp 2 (U, (0 : FormSp ℝ ν 2)))
    simpa [minPair] using he
  rw [h]
  refine ⟨by positivity, ?_⟩
  rw [mul_comm (Fintype.card ι : ℝ), div_mul_cancel₀ _ hcard.ne', hn]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem measurable_cond_rotation {n t w : ℕ} (hn : 0 < n)
    (β pen : ℝ) (hp : 0 < pen) (Q : Finset (Site t w)) (hc : 0 < Fintype.card Q)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    Measurable fun η : Config (Site t w) n => rotCost (condLaw β Q η) pen A := by
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n t w hn β Q
  let X := Config {x : Site t w // x ∉ Q} n
  let W : X × Config Q n → Idx Q n 1 → ℝ := fun z =>
    oneArr fun x i => rotField A z.2 x i
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro I
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
    change Measurable fun z : X × Config Q n => L (z.2 (I 0).1 : Amb n) (I 0).2
    exact (EuclideanSpace.proj (𝕜 := ℝ) (I 0).2).continuous.measurable.comp
      (L.continuous.measurable.comp
        (continuous_subtype_val.measurable.comp
          ((measurable_pi_apply (I 0).1).comp measurable_snd)))
  have hm := (FibreMeasurable.proof ℝ Q n 1 X κ (fun _ => inferInstance)
    (fun _ => (Real.sqrt pen)⁻¹) W hW).1
  have hm' : Measurable fun ξ : X =>
      minCost (fun _ => (Real.sqrt pen)⁻¹) (oneCls ℝ (κ ξ) (rotField A)) :=
    hm.pow_const 2
  have hext : Measurable (exterior Q : Config (Site t w) n → X) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have he : (fun η : Config (Site t w) n => rotCost (condLaw β Q η) pen A) =
      fun η => minCost (fun _ => (Real.sqrt pen)⁻¹)
        (oneCls ℝ (κ (exterior Q η)) (rotField A)) / Fintype.card Q := by
    funext η
    have := isProbabilityMeasure_condLaw hn β Q η
    rw [hk]
    exact CostSmooth.cost_as_projection (condLaw β Q η) hc pen hp A hA
  rw [he]
  exact (hm'.comp hext).div_const _

private theorem rotation_cost_mono {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (pen pen' : ℝ) (hp : 0 ≤ pen) (hle : pen ≤ pen') :
    rotCost ν pen A ≤ rotCost ν pen' A := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have h := ((LinkCosts.proof ι n ν hc).1 A hA).2
  apply (mul_le_mul_iff_right₀ hcard).mp
  rw [h pen hp, h pen' (hp.trans hle)]
  exact (ResidualPenaltyLimit.proof ℝ _ _ (extGraph ℝ ν (fun _ => 1) 1)).1
    (oneCls ℝ ν (rotField A)) pen pen' hp hle

private theorem square_card_pos {t w : ℕ} (a : Site t w) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    0 < Fintype.card (square a ℓ) := by
  rw [Fintype.card_coe]
  apply Finset.card_pos.mpr
  refine ⟨a, Finset.mem_image.mpr ⟨(0, 0), ?_, ?_⟩⟩
  · simp [hℓ]
  · simp

private theorem trace_norm_sum {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsProbabilityMeasure ν] :
    ∑ a ∈ planes n, oneFormSq ν (rotField (planeGen a.1 a.2)) =
      Fintype.card ι * ((n : ℝ) - 1) := by
  unfold oneFormSq
  rw [← integral_finsetSum]
  · simp_rw [Finset.sum_comm (s := planes n) (t := Finset.univ)]
    have he (q : Config ι n) :
        (∑ x : ι, ∑ a ∈ planes n, ‖rotField (planeGen a.1 a.2) q x‖ ^ 2) =
          Fintype.card ι * ((n : ℝ) - 1) := by
      simp_rw [rotField, sum_planeGen_norm_sq]
      simp [mul_sub]
    simp_rw [he]
    simp
  · intro a _
    have hcont (x : ι) : Continuous fun q : Config ι n =>
        ‖rotField (planeGen a.1 a.2) q x‖ ^ 2 := by
      let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (planeGen a.1 a.2)
      exact ((L.continuous.comp
        (continuous_subtype_val.comp (continuous_apply x))).norm).pow 2
    exact (continuous_finsetSum _ fun x _ => hcont x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem trace_bounds {n : ℕ} {ι : Type} [Fintype ι]
    (ν : Measure (Config ι n)) [IsProbabilityMeasure ν] (hc : 0 < Fintype.card ι)
    (pen : ℝ) (hp : 0 < pen) :
    0 ≤ traceCost ν pen ∧ traceCost ν pen ≤ (n : ℝ) - 1 := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have hb (a : Fin n × Fin n) := rotation_cost_bounds ν hc pen hp (planeGen a.1 a.2)
    (CostSmooth.plane_skew a.1 a.2)
  constructor
  · exact Finset.sum_nonneg fun a _ => (hb a).1
  · apply (mul_le_mul_iff_right₀ hcard).mp
    rw [traceCost, Finset.mul_sum, ← trace_norm_sum ν]
    exact Finset.sum_le_sum fun a _ => (hb a).2

end SigmaModel.FormCalc.Cost

namespace SigmaModel

open FormCalc FormCalc.Cost Bg in
theorem FormCalc.TraceRatioBounds.proof : FormCalc.TraceRatioBounds.Stmt := by
  intro n t w hn β hβ a ℓ hℓ
  let Q := square a ℓ
  have hc : 0 < Fintype.card Q := square_card_pos a ℓ hℓ
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  constructor
  · intro h hh
    have hp : 0 < β / h ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold traceRatio traceCost
      exact (Finset.measurable_sum _ fun p _ =>
        measurable_cond_rotation (by omega) β _ hp Q hc _
          (CostSmooth.plane_skew p.1 p.2)).div_const _
    · intro η
      have := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
      have hb := trace_bounds (condLaw β Q η) hc (β / h ^ 2) hp
      change 0 ≤ traceCost (condLaw β Q η) (β / h ^ 2) / ((n : ℝ) - 1) ∧
        traceCost (condLaw β Q η) (β / h ^ 2) / ((n : ℝ) - 1) ≤ 1
      exact ⟨div_nonneg hb.1 hd.le, (div_le_one hd).2 hb.2⟩
    · intro η η' he
      unfold traceRatio
      rw [CondLawLocality.proof n t w β Q η η' he]
  · intro h h' hh hle η
    have := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
    have hp : 0 ≤ β / h' ^ 2 := by positivity
    have hpen : β / h' ^ 2 ≤ β / h ^ 2 := by
      gcongr
    unfold traceRatio traceCost
    apply div_le_div_of_nonneg_right _ hd.le
    exact Finset.sum_le_sum fun p _ =>
      rotation_cost_mono (condLaw β Q η) hc _ (CostSmooth.plane_skew p.1 p.2) _ _ hp hpen

end SigmaModel
