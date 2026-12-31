module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Dual
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Pullback
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Wedge
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! Orthogonal invariance of the positive-penalty rotation trace, CostSmooth (L5869). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Simultaneous rotation as a measurable equivalence of configurations. -/
@[expose] noncomputable def rotationEquiv (g : Amb n ≃ₗᵢ[ℝ] Amb n) : Config ι n ≃ᵐ Config ι n where
  toFun := rotConfig g
  invFun := rotConfig g.symm
  left_inv q := by
    funext x
    apply Subtype.ext
    simp [rotConfig, rotSpin]
  right_inv q := by
    funext x
    apply Subtype.ext
    simp [rotConfig, rotSpin]
  measurable_toFun := (ProductRotation.proof n (fun _ : ι => g)).measurable
  measurable_invFun := (ProductRotation.proof n (fun _ : ι => g.symm)).measurable

variable {ν ν' : Measure (Config ι n)}

private theorem trial_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : MeasurePreserving (rotConfig g) ν ν') (pen : ℝ) (v z : Amb n)
    (a : SmoothForm ι n) :
    costTrial ν pen (wedgeMatrix v z) (pullTest g a) =
      costTrial ν' pen (wedgeMatrix (g v) (g z)) a := by
  have he : MeasurableEmbedding (rotConfig g : Config ι n → Config ι n) :=
    (rotationEquiv g).measurableEmbedding
  have hp : (∫ q, ∑ x, inner ℝ (rotField (wedgeMatrix v z) q x)
      ((pullTest g a).val q x) ∂ν) =
      ∫ q, ∑ x, inner ℝ (rotField (wedgeMatrix (g v) (g z)) q x) (a.val q x) ∂ν' := by
    rw [← hg.integral_comp he]
    apply integral_congr_ae
    filter_upwards with q
    apply Finset.sum_congr rfl
    intro x _
    rw [wedgeField_rotate, pullTest_val, ← g.inner_map_map (rotField _ q x)
      (g.symm (a.val (rotConfig g q) x)), g.apply_symm_apply]
  have hone : oneFormSq ν (pullTest g a).val = oneFormSq ν' a.val := by
    unfold oneFormSq
    rw [← hg.integral_comp he]
    apply integral_congr_ae
    filter_upwards with q
    simp only [pullTest_val, LinearIsometryEquiv.norm_map]
  have htwo : twoFormSq ν (pullTest g a).ext = twoFormSq ν' a.ext := by
    unfold twoFormSq
    rw [← hg.integral_comp he]
    apply integral_congr_ae
    filter_upwards with q
    simp only [pullTest_ext_sq]
  unfold costTrial
  rw [hp, hone, htwo]

theorem wedgeCost_rotate [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hcard : 0 < Fintype.card ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : MeasurePreserving (rotConfig g) ν ν') (pen : ℝ) (hp : 0 < pen) (v z : Amb n) :
    rotCost ν pen (wedgeMatrix v z) = rotCost ν' pen (wedgeMatrix (g v) (g z)) := by
  have h₁ := costTrial_isLUB ν hcard pen hp _ (wedgeMatrix_skew v z)
  have h₂ := costTrial_isLUB ν' hcard pen hp _ (wedgeMatrix_skew (g v) (g z))
  have he : Set.range (costTrial ν pen (wedgeMatrix v z)) =
      Set.range (costTrial ν' pen (wedgeMatrix (g v) (g z))) := by
    ext r
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := pullTest_surjective g a
      exact ⟨b, (trial_rotate g hg pen v z b).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨pullTest g a, trial_rotate g hg pen v z a⟩
  rw [he] at h₁
  have h := h₁.unique h₂
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  exact mul_left_cancel₀ hd h

private theorem sum_planes_double (f : Fin n × Fin n → ℝ)
    (hs : ∀ p, f p.swap = f p) (hz : ∀ i, f (i, i) = 0) :
    (∑ p : Fin n × Fin n, f p) = 2 * ∑ p ∈ planes n, f p := by
  classical
  have hsum : ∑ p with ¬p.1 < p.2, f p = ∑ p ∈ planes n, f p := by
    simp only [planes, Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
    by_cases hlt : p.2 < p.1
    · by_cases h' : p.1 < p.2
      · exact (lt_asymm hlt h').elim
      · simp [hlt, h', hs]
    · by_cases he : p.1 = p.2
      · obtain ⟨i, j⟩ := p
        change i = j at he
        subst j
        simp [hz]
      · have h' : p.1 < p.2 := lt_of_le_of_ne (le_of_not_gt hlt) he
        simp [hlt, h']
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin n × Fin n => p.1 < p.2) f
  change (∑ p ∈ planes n, f p) + (∑ p with ¬p.1 < p.2, f p) = _ at hpart
  rw [hsum] at hpart
  linarith

private theorem trace_as_sum [IsFiniteMeasure ν] (hcard : 0 < Fintype.card ι)
    (pen : ℝ) (hp : 0 < pen) :
    2 * (Fintype.card ι : ℝ) * traceCost ν pen =
      ∑ i, ∑ j, ‖rotationMinimum ν pen (wedgeMatrix (basisVec i) (basisVec j))‖ ^ 2 := by
  let f : Fin n × Fin n → ℝ := fun p =>
    ‖rotationMinimum ν pen (wedgeMatrix (basisVec p.1) (basisVec p.2))‖ ^ 2
  have hsym (p : Fin n × Fin n) : f p.swap = f p := by
    simp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [wedgeMatrix_swap, map_neg, norm_neg]
  have hz (i : Fin n) : f (i, i) = 0 := by simp [f]
  rw [← Fintype.sum_prod_type f, sum_planes_double f hsym hz]
  unfold traceCost
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [cost_as_projection ν hcard pen hp _ (plane_skew p.1 p.2)]
  simp only [f, wedgeMatrix_basis, rotationMinimum_apply]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  field_simp

/-- The full trace of the rotation cost is invariant under orthogonal pushforward. -/
theorem traceCost_rotate [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hcard : 0 < Fintype.card ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : MeasurePreserving (rotConfig g) ν ν') (pen : ℝ) (hp : 0 < pen) :
    traceCost ν' pen = traceCost ν pen := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := LinearMap.compr₂ wedgeMatrix (rotationMinimum ν' pen)
  have h := sum_norm_sq_bilinear B (b.map g) b
  have hb : (∑ i, ∑ j, ‖rotationMinimum ν' pen
      (wedgeMatrix (g (basisVec i)) (g (basisVec j)))‖ ^ 2) =
      ∑ i, ∑ j, ‖rotationMinimum ν' pen (wedgeMatrix (basisVec i) (basisVec j))‖ ^ 2 := by
    simpa [B, b, basisVec] using h
  have he : (∑ i, ∑ j, ‖rotationMinimum ν pen (wedgeMatrix (basisVec i) (basisVec j))‖ ^ 2) =
      ∑ i, ∑ j, ‖rotationMinimum ν' pen
        (wedgeMatrix (g (basisVec i)) (g (basisVec j)))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hx := wedgeCost_rotate hcard g hg pen hp (basisVec i) (basisVec j)
    rw [cost_as_projection ν hcard pen hp _ (wedgeMatrix_skew _ _),
      cost_as_projection ν' hcard pen hp _ (wedgeMatrix_skew _ _)] at hx
    have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
    simpa only [rotationMinimum_apply] using (div_left_inj' hd).1 hx
  have hf := (trace_as_sum (ν := ν) hcard pen hp).trans
    (he.trans (hb.trans (trace_as_sum (ν := ν') hcard pen hp).symm))
  have hd : 2 * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hd hf).symm

end SigmaModel.Bg.CostSmooth
