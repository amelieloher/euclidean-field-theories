module

public import SigmaModel.Proofs.Drift.FiniteConditional.Local

/-! # DriftFiniteConditional.Stmt, L2219–2236 and L2248–2300.
The conditional Gaussian identity, with one output pinned and the scalar terms retained. -/

public section

open MeasureTheory Filter Finset Matrix
open scoped Topology Matrix Kronecker

namespace SigmaModel

open DriftFiniteConditionalAux

noncomputable section

private theorem joint_path {d : ℕ} {X Y ι : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : Data d X Y)
    (u : ℝ → (ι → ℝ) → X → Amb d) (v : ℝ → (ι → ℝ) → Y → Amb d)
    (hu : ∀ x i, PolyPath 2 (fun t z => u t z x i))
    (hv : ∀ y i, PolyPath 2 (fun t z => v t z y i)) :
    PolyPath 2 (fun t z => driftFiniteJointAction D.Q (D.T t) t (u t z) (v t z)) := by
  have hK := quadratic_path D.K u D.smoothK hu
  have hA := area_path v hv
  obtain ⟨hR, hS⟩ := action_terms_path D.Q D.rows D.T D.smoothF D.smoothG
    D.multiF D.multiG u v hu hv
  have hD : PolyPath 2 (fun t z => (∑ y, ‖v t z y - ∑ x, D.Q y x • u t z x‖ ^ 2) / 2) := by
    apply PolyPath.div_const
    apply PolyPath.sum
    intro y _
    apply norm_sq_path
    intro i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact (hv y i).sub (PolyPath.sum _ _ fun x _ => (PolyPath.const (D.Q y x)).mul (hu x i))
  have ht := PolyPath.scalar (ι := ι) (n := 2) (fun t => t) contDiffAt_id
  have he (t : ℝ) (z : ι → ℝ) :
      driftFiniteJointAction D.Q (D.T t) t (u t z) (v t z) =
        driftFiniteQuadratic (D.K t) (u t z) +
        (∑ y, ‖v t z y - ∑ x, D.Q y x • u t z x‖ ^ 2) / 2 +
        t * (driftActionTerms D.Q (D.T t) (u t z) (v t z)).1 +
        t ^ 2 * (driftActionTerms D.Q (D.T t) (u t z) (v t z)).2 +
          driftFiniteAreaAction t (v t z) := by
    unfold driftFiniteJointAction driftFiniteEnergyAction driftFiniteAreaAction
      driftActionTerms Data.K
    ring
  simp_rw [he]
  exact ((((hK.add hD).add (ht.mul hR)).add ((ht.pow 2).mul hS)).add hA)

private theorem effective_coeff {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : Data d X Y) (v : Y → Amb d)
    (j : ℕ) (hj : j ≤ 2) :
    driftFiniteCoeff j (D.e v) =
      driftFiniteCoeff j (fun t => driftFiniteOutputAction D.Q (D.T t) t v) +
        (driftFiniteCoeff j D.f +
          driftFiniteCoeff j (fun t => driftFiniteEffectiveAction D.Q (D.T t) t 0)) := by
  let g (w : Y → Amb d) (t : ℝ) := driftFiniteEffectiveAction D.Q (D.T t) t w
  let a (t : ℝ) := driftFiniteAreaAction t v
  have hg (w : Y → Amb d) : ContDiffAt ℝ j (g w) 0 :=
    (D.smoothEffective w).of_le (by exact_mod_cast hj)
  have hf : ContDiffAt ℝ j D.f 0 := D.smoothf.of_le (by exact_mod_cast hj)
  have ha : ContDiffAt ℝ j a 0 := (Data.smoothArea v).of_le (by exact_mod_cast hj)
  have he : D.e v = fun t => D.f t + g v t + a t := funext (D.e_eq v)
  rw [he, coeff_add (hf.add (hg v)) ha, coeff_add hf (hg v)]
  change _ = driftFiniteCoeff j (fun t => g v t - g 0 t + a t) + _
  rw [coeff_add ((hg v).sub (hg 0)) ha, coeff_sub (hg v) (hg 0)]
  ring

theorem DriftFiniteConditional.proof : DriftFiniteConditional.Stmt := by
  intro X Y _ _ _ _ d o Q T hQ hK hF hG hsym hmF hmG H C S hH hS μ ν v W B A B' f g
  let D : Data d X Y := ⟨Q, T, hQ, hK, hF, hG, hsym, hmF, hmG, hH⟩
  let α := {y : Y // y ≠ o} × Fin d
  let κ := X × Fin d
  let V (z : (α ⊕ κ) → ℝ) := v (fun i => z (Sum.inl i))
  let U (z : (α ⊕ κ) → ℝ) := D.u 0 (V z) (fun i => z (Sum.inr i))
  have hv (y : Y) (i : Fin d) : PolyPath 2 (fun _ z => V z y i) := by
    unfold V v
    by_cases hy : y = o
    · simpa only [dite_eq_left hy, WithLp.ofLp_zero, Pi.zero_apply] using
        (PolyPath.const (ι := α ⊕ κ) (n := 2) 0)
    · simpa only [dite_eq_right hy] using
        (PolyPath.coord (n := 2) (Sum.inl (⟨y, hy⟩, i) : α ⊕ κ))
  have hu (x : X) (i : Fin d) : PolyPath 2 (fun _ z => U z x i) := by
    change PolyPath 2 (fun t z => prediction (D.P 0) (V z) x i + z (Sum.inr (x,i)))
    exact (prediction_path (fun _ => D.P 0) (fun _ z => V z)
      (fun _ _ => contDiffAt_const) hv x i).add (PolyPath.coord _)
  have hpath := joint_path D (fun _ z => U z) (fun _ z => V z) hu hv
  obtain ⟨p₁, hp₁⟩ := hpath.coeff_polynomial 1 (Or.inl rfl)
  obtain ⟨p₂, hp₂⟩ := hpath.coeff_polynomial 2 (Or.inr rfl)
  have hp₁' (z : (α → ℝ) × (κ → ℝ)) : W 1 z = p₁.eval (Sum.elim z.1 z.2) :=
    hp₁ (Sum.elim z.1 z.2)
  have hp₂' (z : (α → ℝ) × (κ → ℝ)) : W 2 z = p₂.eval (Sum.elim z.1 z.2) :=
    hp₂ (Sum.elim z.1 z.2)
  let M : Matrix α α ℝ := (Bg.pinnedMatrix S o)⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hμ : μ = Bg.gaussianCoords 0 M := rfl
  have hν : ν = Bg.gaussianCoords 0 (D.cov 0) := rfl
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hi₁ : Integrable (W 1) (μ.prod ν) := by
    rw [hμ, hν]
    exact (integrable_prod_polynomial p₁ M (D.cov 0)).congr
      (Eventually.of_forall fun z => (hp₁' z).symm)
  have hi₂ : Integrable (W 2) (μ.prod ν) := by
    rw [hμ, hν]
    exact (integrable_prod_polynomial p₂ M (D.cov 0)).congr
      (Eventually.of_forall fun z => (hp₂' z).symm)
  have hi₁₂ : Integrable (fun z => W 1 z ^ 2) (μ.prod ν) := by
    rw [hμ, hν]
    exact (integrable_prod_polynomial (p₁ ^ 2) M (D.cov 0)).congr
      (Eventually.of_forall fun z => by simp only [map_pow, hp₁'])
  obtain ⟨p, hp⟩ := DriftPlaneMap.gaussian_integral_polynomial (D.cov 0) p₁
  have hm (x : α → ℝ) : (∫ y, W 1 (x,y) ∂ν) = p.eval x := by
    simp only [hp₁', hν]
    exact hp x
  have hm₂ : Integrable (fun x => (∫ y, W 1 (x,y) ∂ν) ^ 2) μ := by
    rw [hμ]
    exact (Bg.WickStep.integrableEval M (p ^ 2)).congr
      (Eventually.of_forall fun z => by simp only [map_pow, hm])
  let c (j : ℕ) := driftFiniteCoeff j f + driftFiniteCoeff j g
  have he (j : ℕ) (hj : j ≤ 2) (x : α → ℝ) :
      driftFiniteCoeff j (D.e (v x)) = A j x + c j := effective_coeff D (v x) j hj
  have h₁ (x : α → ℝ) : (∫ y, W 1 (x,y) ∂ν) = A 1 x + c 1 :=
    ((D.conditional_at (v x)).1).trans (he 1 (by decide) x)
  have h₂ (x : α → ℝ) : (∫ y, W 2 (x,y) ∂ν) -
      ((∫ y, W 1 (x,y) ^ 2 ∂ν) - (∫ y, W 1 (x,y) ∂ν) ^ 2) / 2 = A 2 x + c 2 :=
    ((D.conditional_at (v x)).2).trans (he 2 (by decide) x)
  obtain ⟨h₁', h₂'⟩ := integrate_conditional μ ν (W 1) (W 2) (A 1) (A 2)
    (c 1) (c 2) hi₁ hi₂ hi₁₂ hm₂ h₁ h₂
  exact ⟨by simpa only [c, sub_add_eq_sub_sub] using h₁',
    by simpa only [c, sub_add_eq_sub_sub] using h₂'⟩

end

end SigmaModel
