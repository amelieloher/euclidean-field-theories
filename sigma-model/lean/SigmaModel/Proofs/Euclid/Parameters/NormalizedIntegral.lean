module

public import SigmaModel.Proofs.Euclid.Parameters.WeightedIntegral

/-! # Normalized Gibbs expectations and free energy (P2:L2610–2614, L3141–3145). -/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace SigmaModel.EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {F W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    {γ b : ℝ}

private theorem mixed_const (J : List (κ ⊕ EuclidCoord ι d)) (a : ℝ) :
    euclidMixed (fun (_ : κ → ℝ) (_ : EuclidCoords ι d) => a) J =
      fun _ _ => if J = [] then a else 0 := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    cases j <;> funext t z <;> simp [euclidMixed, ih, Bg.coordDeriv]

theorem constant_test (hU : IsOpen U) (a : ℝ) :
    EuclidParamTest (ι := ι) (d := d) U (fun _ _ => a) := by
  refine ⟨hU, contDiffOn_const, fun θ hθ => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  refine ⟨ε, hε, hball, fun J => ⟨|a|, 0, abs_nonneg _, fun t ht z => ?_⟩⟩
  rw [mixed_const]
  split <;> simp

/-- Convert the real integral against the normalized measure into a Lebesgue integral. -/
theorem law_integral_eq {w : EuclidCoords ι d → ℝ}
    (hb : 0 < b) (hw : EuclidPotential w γ) (f : EuclidCoords ι d → ℝ) :
    (∫ z, f z ∂euclidLaw b w) = (euclidPartition b w)⁻¹ *
      ∫ z, f z * Real.exp (-b * w z) := by
  have hp := (EuclidNormalize.proof d γ b w hb hw).2.1
  have hm : Measurable (fun z => ENNReal.ofReal (Real.exp (-b * w z))) :=
    (Real.continuous_exp.comp (continuous_const.mul hw.2.1.1.continuous)).measurable.ennreal_ofReal
  rw [euclidLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm (by simp),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm (Real.exp _) ]

/-- The positive normalizer and its first derivative. -/
theorem partition_derivative (hb : 0 < b) (hW : EuclidFamily U W γ) :
    let Z := fun t => euclidPartition b (W t)
    ContDiffOn ℝ (⊤ : ℕ∞) Z U ∧
    ∀ θ ∈ U, 0 < Z θ ∧ ∀ k,
      Bg.coordDeriv k Z θ = -b * Z θ *
        ∫ z, euclidJet W [k] [] θ z ∂euclidLaw b (W θ) := by
  dsimp
  obtain ⟨hs, hd⟩ := weighted_integral_derivative hb hW
    (constant_test (ι := ι) (d := d) hW.1.1 1)
  simp only [one_mul] at hs hd
  refine ⟨hs, fun θ hθ => ?_⟩
  have hw := hW.2.1 θ hθ
  have hp := (EuclidNormalize.proof d γ b (W θ) hb hw).2.1
  refine ⟨hp, fun k => ?_⟩
  change Bg.coordDeriv k (fun t => ∫ z, Real.exp (-b * W t z)) θ = _
  rw [hd θ hθ k, law_integral_eq hb hw]
  simp only [euclidJet, List.map_cons, List.map_nil, List.append_nil, mixed_const,
    List.cons_ne_nil, ite_false, mul_one, zero_sub, ← neg_mul, mul_assoc, integral_const_mul]
  field_simp

end SigmaModel.EuclidParameters

namespace SigmaModel

open EuclidParameters

theorem EuclidLogDerivative.proof : EuclidLogDerivative.Stmt := by
  intro ι κ _ _ _ _ d γ b U W hb hW
  dsimp
  obtain ⟨hs, hd⟩ := partition_derivative hb hW
  refine ⟨contDiffOn_const.mul (hs.log fun t ht => (hd t ht).1.ne'), fun θ hθ k => ?_⟩
  have hp := (hd θ hθ).1
  have hdiff := (hs.contDiffAt (hW.1.1.mem_nhds hθ)).differentiableAt (by simp)
  have h := (hdiff.hasFDerivAt.log hp.ne').const_mul (-b⁻¹)
  change fderiv ℝ (fun t => -b⁻¹ * Real.log (euclidPartition b (W t))) θ
    (Pi.single k 1) = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← Bg.coordDeriv, (hd θ hθ).2 k]
  field_simp

theorem EuclidExpectationDerivative.proof : EuclidExpectationDerivative.Stmt := by
  intro ι κ _ _ _ _ d γ b U W F hb hW hF
  dsimp
  let Z := fun t => euclidPartition b (W t)
  let N := fun t => ∫ z, F t z * Real.exp (-b * W t z)
  let E := fun t => ∫ z, F t z ∂euclidLaw b (W t)
  obtain ⟨hZ, hZd⟩ := partition_derivative hb hW
  obtain ⟨hN, hNd⟩ := weighted_integral_derivative hb hW hF
  have he (t : κ → ℝ) (ht : t ∈ U) : E t = (Z t)⁻¹ * N t :=
    law_integral_eq hb (hW.2.1 t ht) (F t)
  have hE : ContDiffOn ℝ (⊤ : ℕ∞) E U :=
    ((hZ.inv fun t ht => (hZd t ht).1.ne').mul hN).congr he
  refine ⟨hE, fun θ hθ k => ?_⟩
  have hw := hW.2.1 θ hθ
  have hp : 0 < Z θ := (hZd θ hθ).1
  have hprod : (fun t => Z t * E t) =ᶠ[nhds θ] N :=
    Filter.mem_of_superset (hW.1.1.mem_nhds hθ) fun t ht => by
      change Z t * E t = N t
      rw [he t ht, ← mul_assoc, mul_inv_cancel₀ (hZd t ht).1.ne', one_mul]
  have hn : Bg.coordDeriv k N θ = Z θ * Bg.coordDeriv k E θ + E θ * Bg.coordDeriv k Z θ := by
    have hz := ((hZ.contDiffAt (hW.1.1.mem_nhds hθ)).differentiableAt (by simp)).hasFDerivAt
    have he' := ((hE.contDiffAt (hW.1.1.mem_nhds hθ)).differentiableAt (by simp)).hasFDerivAt
    unfold Bg.coordDeriv
    rw [← hprod.fderiv_eq, (hz.fun_mul he').fderiv]
    rfl
  let f := euclidJet F [k] [] θ
  let w := euclidJet W [k] [] θ
  have hfj := EuclidFamilyJets.proof d U F hF θ hθ [k] []
  have hwj := EuclidFamilyJets.proof d U W hW.1 θ hθ [k] []
  have hFj := EuclidFamilyJets.proof d U F hF θ hθ [] []
  let := (EuclidNormalize.proof d γ b (W θ) hb hw).2.2.1
  have hi (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      Integrable g (euclidLaw b (W θ)) :=
    (EuclidNormalize.proof d γ b (W θ) hb hw).2.2.2 g hg 1 |>.integrable (by simp)
  have hfi := hi f hfj
  have hwi := hi (fun z => w z * F θ z) (Bg.Homotopy.jets_mul hwj hFj)
  have hN' : Bg.coordDeriv k N θ = Z θ *
      ((∫ z, f z ∂euclidLaw b (W θ)) -
        b * ∫ z, w z * F θ z ∂euclidLaw b (W θ)) := by
    rw [hNd θ hθ k]
    change (∫ z, (f z - b * w z * F θ z) * Real.exp (-b * W θ z)) = _
    have hr := law_integral_eq hb hw (fun z => f z - b * (w z * F θ z))
    rw [integral_sub hfi (hwi.const_mul b), integral_const_mul] at hr
    rw [hr]
    have hmul : (∫ z, (f z - b * w z * F θ z) * Real.exp (-b * W θ z)) =
        ∫ z, (f z - b * (w z * F θ z)) * Real.exp (-b * W θ z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    rw [hmul]
    change _ = Z θ * ((Z θ)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [hN', hZd θ hθ |>.2 k] at hn
  change Bg.coordDeriv k E θ = _
  unfold euclidCov
  change _ = (∫ z, f z ∂euclidLaw b (W θ)) -
    b * ((∫ z, w z * F θ z ∂euclidLaw b (W θ)) -
      (∫ z, w z ∂euclidLaw b (W θ)) * E θ)
  apply (mul_right_inj' hp.ne').mp
  linear_combination -hn

end SigmaModel
