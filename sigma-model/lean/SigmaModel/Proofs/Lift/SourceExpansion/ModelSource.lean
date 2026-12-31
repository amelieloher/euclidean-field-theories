module

public import SigmaModel.Proofs.Lift.SourceExpansion.PolynomialDerivative
public import SigmaModel.Proofs.Lift.SourceExpansion.PolynomialJets
import SigmaModel.Proofs.Bg.Process.Polynomial.LinearHeatDeriv

/-!
# Source of the polynomial model (L4028–L4035)

Differentiate the quadratic and quartic action along the three terms of the
rotation velocity, retaining degrees two and three.
-/

public section

namespace SigmaModel.LiftSource

open MvPolynomial LiftFlatScore

noncomputable section

variable {I : Type*} [Fintype I]

/-- Polynomial directional derivative with polynomial coefficients. -/
@[expose] def direction (P : MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ) :
    MvPolynomial I ℝ := ∑ i, v i * pderiv i P

theorem direction_eval (P : MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ) (z : I → ℝ) :
    (direction P v).eval z = ∑ i, (v i).eval z * (pderiv i P).eval z := by
  simp [direction]

theorem eval_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial I ℝ) (f : E → I → ℝ) (x w : E)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun t => P.eval (f t)) x w =
      ∑ i, (pderiv i P).eval (f x) * (fderiv ℝ f x w) i := by
  classical
  have h := (Bg.PolynomialHeat.hasFDerivAt_eval P (f x)).comp x hf.hasFDerivAt
  change fderiv ℝ ((fun t => P.eval t) ∘ f) x w = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply]

private theorem derivative_norm_le (P : MvPolynomial I ℝ) (i : I) :
    liftPolyNorm (fun _ => 1) (pderiv i P) ≤
      (P.totalDegree : ℝ) * liftPolyNorm (fun _ => 1) P := by
  classical
  have h := polyNorm_pderiv_sum (fun _ => (1 : ℝ)) (fun _ => zero_le_one) P
  simp only [one_mul] at h
  exact (Finset.single_le_sum (f := fun j => liftPolyNorm (fun _ => 1) (pderiv j P))
    (fun j _ => LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) (pderiv j P))
    (Finset.mem_univ i)).trans h

omit [Fintype I] in
private theorem derivative_degree_le (P : MvPolynomial I ℝ) (i : I) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases h : pderiv i P = 0
  · simp [h]
  · exact (Nat.le_succ _).trans (pderiv_degree_succ P i h)

private theorem direction_budget (P : MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ)
    (d k : ℕ) (hd : 0 < d) (hP : P.totalDegree ≤ d)
    (B M : ℝ) (hM : 0 ≤ M)
    (hPN : liftPolyNorm (fun _ => 1) P ≤ B)
    (hv : ∀ i, (v i).totalDegree ≤ k ∧ liftPolyNorm (fun _ => 1) (v i) ≤ M) :
    (direction P v).totalDegree ≤ k + (d - 1) ∧
      liftPolyNorm (fun _ => 1) (direction P v) ≤ M * d * B := by
  refine ⟨degree_direction P v d k hd hP (fun i => (hv i).1), ?_⟩
  refine (polyNorm_direction (fun _ => 1) (fun _ => zero_le_one) P v M hM
    (fun i => by simpa only [mul_one] using (hv i).2)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (show (P.totalDegree : ℝ) ≤ (d : ℝ) by exact_mod_cast hP) hPN
      (LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) _) (Nat.cast_nonneg _)) hM

/-- Exact algebraic decomposition before estimating the source. -/
theorem modelSource_identity (Q U : MvPolynomial I ℝ) (v₀ v₁ v₂ : I → MvPolynomial I ℝ)
    (g : ℝ) (z v : I → ℝ) :
    (∑ i, ((pderiv i Q).eval z + g ^ 2 * (pderiv i U).eval z) * v i) -
        g⁻¹ * (direction Q v₀).eval z =
      (direction Q v₁).eval z +
        g * (direction Q v₂ + direction U v₀).eval z +
        g ^ 2 * (direction U v₁).eval z + g ^ 3 * (direction U v₂).eval z +
        ∑ i, ((pderiv i Q).eval z + g ^ 2 * (pderiv i U).eval z) *
          (v i - (g⁻¹ * (v₀ i).eval z + (v₁ i).eval z + g * (v₂ i).eval z)) := by
  simp only [direction_eval, eval_add, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, mul_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg : g = 0
  · simp [hg]
    ring
  · field_simp
    ring

private theorem eval_jet_five {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ 5)
    (f : E → I → ℝ) (x : E) {R : ℝ} (hR : 1 ≤ R) (hf : JetAt 2 f x R) :
    JetAt 2 (fun y => P.eval (f y)) x
      (51200 * R ^ 7 * liftPolyNorm (fun _ => 1) P) := by
  have h := polynomial_comp_jet 2 5 P hP f x hR hf
  convert h using 1
  norm_num

/-- Bounds for the terms of the polynomial source containing an extra noise
factor or a remainder in the rotation velocity. -/
theorem modelSource_extra_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q U : MvPolynomial I ℝ) (v₁ v₂ : I → MvPolynomial I ℝ)
    (hQ : Q.totalDegree ≤ 2) (hU : U.totalDegree ≤ 4)
    (B M R g : ℝ) (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hQN : liftPolyNorm (fun _ => 1) Q ≤ B)
    (hUN : liftPolyNorm (fun _ => 1) U ≤ B)
    (hv₁ : ∀ i, (v₁ i).totalDegree ≤ 1 ∧ liftPolyNorm (fun _ => 1) (v₁ i) ≤ M)
    (hv₂ : ∀ i, (v₂ i).totalDegree ≤ 2 ∧ liftPolyNorm (fun _ => 1) (v₂ i) ≤ M)
    (r : E → I → ℝ) (err : E → I → ℝ) (x : E)
    (hr : JetAt 2 r x R) (he : ∀ i, JetAt 2 (fun t => err t i) x (g ^ 3 * R)) :
    JetAt 2 (fun t => g ^ 2 * (direction U v₁).eval (r t) +
      g ^ 3 * (direction U v₂).eval (r t) +
      ∑ i, ((pderiv i Q).eval (r t) + g ^ 2 * (pderiv i U).eval (r t)) * err t i) x
      (32 * 51200 * g ^ 2 * R ^ 8 * M * B * (1 + Fintype.card I)) := by
  have hB₀ := zero_le_one.trans hB
  have hM₀ := zero_le_one.trans hM
  have hR₀ := zero_le_one.trans hR
  have hpow : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg hg₁ (by decide)
  have hRpow : R ^ 7 ≤ R ^ 8 := pow_le_pow_right₀ hR (by decide)
  have hdir1 := direction_budget U v₁ 4 1 (by decide) hU B M hM₀ hUN hv₁
  have hdir2 := direction_budget U v₂ 4 2 (by decide) hU B M hM₀ hUN hv₂
  have h₁ := (eval_jet_five (direction U v₁) (hdir1.1.trans (by decide)) r x hR hr).mono
    (mul_le_mul_of_nonneg_left hdir1.2 (by positivity : 0 ≤ 51200 * R ^ 7))
  have h₂ := (eval_jet_five (direction U v₂) (hdir2.1.trans (by decide)) r x hR hr).mono
    (mul_le_mul_of_nonneg_left hdir2.2 (by positivity : 0 ≤ 51200 * R ^ 7))
  have hx (i : I) : JetAt 2 (fun t =>
      ((pderiv i Q).eval (r t) + g ^ 2 * (pderiv i U).eval (r t)) * err t i) x
      (24 * 51200 * R ^ 8 * B * g ^ 3) := by
    have hQD := derivative_degree_le Q i
    have hUD := derivative_degree_le U i
    have hQN' := (derivative_norm_le Q i).trans (show (Q.totalDegree : ℝ) *
        liftPolyNorm (fun _ => 1) Q ≤ 2 * B from
      mul_le_mul (by exact_mod_cast hQ) hQN
        (LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) _) (by norm_num))
    have hUN' := (derivative_norm_le U i).trans (show (U.totalDegree : ℝ) *
        liftPolyNorm (fun _ => 1) U ≤ 4 * B from
      mul_le_mul (by exact_mod_cast hU) hUN
        (LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) _) (by norm_num))
    have hq := (eval_jet_five (pderiv i Q) (hQD.trans (hQ.trans (by decide))) r x hR hr).mono
      (mul_le_mul_of_nonneg_left hQN' (by positivity : 0 ≤ 51200 * R ^ 7))
    have hu := (eval_jet_five (pderiv i U) (hUD.trans (hU.trans (by decide))) r x hR hr).mono
      (mul_le_mul_of_nonneg_left hUN' (by positivity : 0 ≤ 51200 * R ^ 7))
    have hh := (hq.add (hu.smul (g ^ 2))).mul (he i)
    refine hh.mono ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
    calc
      _ ≤ 2 ^ 2 * (51200 * R ^ 7 * (2 * B) + 1 * (51200 * R ^ 7 * (4 * B))) *
          (g ^ 3 * R) := by
        gcongr
        exact pow_le_one₀ hg hg₁
      _ = _ := by ring
  have hsum := JetAt.sum Finset.univ (fun i _ => hx i)
  have hj := ((h₁.smul (g ^ 2)).add (h₂.smul (g ^ 3))).add hsum
  refine hj.mono ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g),
    abs_of_nonneg (pow_nonneg hg _)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  calc
    _ ≤ g ^ 2 * (51200 * R ^ 8 * (M * 4 * B)) +
        g ^ 2 * (51200 * R ^ 8 * (M * 4 * B)) +
        Fintype.card I * (24 * 51200 * R ^ 8 * (M * B) * g ^ 2) := by
      gcongr
      exact le_mul_of_one_le_left hB₀ hM
    _ ≤ _ := by
      have hnonneg : 0 ≤ 51200 * g ^ 2 * R ^ 8 * M * B := by positivity
      nlinarith [mul_nonneg hnonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

/-- The model source after dropping its singular term agrees with the two
retained polynomials to second order in the noise. -/
theorem modelSource_jet :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (Q U : MvPolynomial I ℝ) (v₀ v₁ v₂ : I → MvPolynomial I ℝ)
        (B M R g : ℝ), 1 ≤ B → 1 ≤ M → 1 ≤ R → 0 ≤ g → g ≤ 1 →
        Q.totalDegree ≤ 2 → U.totalDegree ≤ 4 →
        liftPolyNorm (fun _ => 1) Q ≤ B → liftPolyNorm (fun _ => 1) U ≤ B →
        (∀ i, (v₀ i).totalDegree ≤ 0 ∧ liftPolyNorm (fun _ => 1) (v₀ i) ≤ M) →
        (∀ i, (v₁ i).totalDegree ≤ 1 ∧ liftPolyNorm (fun _ => 1) (v₁ i) ≤ M) →
        (∀ i, (v₂ i).totalDegree ≤ 2 ∧ liftPolyNorm (fun _ => 1) (v₂ i) ≤ M) →
        ∀ (r r₀ v : E → I → ℝ) (x : E), JetAt 2 r x R → JetAt 2 r₀ x R →
          JetAt 2 (fun t => r t - r₀ t) x (g ^ 2 * R) →
          (∀ i, JetAt 2 (fun t => v t i -
            (g⁻¹ * (v₀ i).eval (r t) + (v₁ i).eval (r t) + g * (v₂ i).eval (r t))) x
              (g ^ 3 * R)) →
          JetAt 2 (fun t =>
            (∑ i, ((pderiv i Q).eval (r t) + g ^ 2 * (pderiv i U).eval (r t)) * v t i) -
              g⁻¹ * (direction Q v₀).eval (r t) -
              (direction Q v₁).eval (r₀ t) -
              g * (direction Q v₂ + direction U v₀).eval (r₀ t)) x
            (C * g ^ 2 * R ^ 8 * M * B * (1 + Fintype.card I)) := by
  obtain ⟨C, hC, hdiff⟩ := polynomial_comp_difference 5
  refine ⟨8 * C + 32 * 51200, by positivity, ?_⟩
  intro I E _ _ _ Q U v₀ v₁ v₂ B M R g hB hM hR hg hg₁ hQ hU hQN hUN
    hv₀ hv₁ hv₂ r r₀ v x hr hr₀ hδ he
  let A := direction Q v₁
  let D := direction Q v₂ + direction U v₀
  let err : E → I → ℝ := fun t i =>
    v t i - (g⁻¹ * (v₀ i).eval (r t) + (v₁ i).eval (r t) + g * (v₂ i).eval (r t))
  have hM₀ := zero_le_one.trans hM
  have hA := direction_budget Q v₁ 2 1 (by decide) hQ B M hM₀ hQN hv₁
  have hD₁ := direction_budget Q v₂ 2 2 (by decide) hQ B M hM₀ hQN hv₂
  have hD₂ := direction_budget U v₀ 4 0 (by decide) hU B M hM₀ hUN hv₀
  have hD : D.totalDegree ≤ 5 ∧ liftPolyNorm (fun _ => 1) D ≤ 6 * M * B := by
    refine ⟨(totalDegree_add _ _).trans (max_le (hD₁.1.trans (by decide))
      (hD₂.1.trans (by decide))), ?_⟩
    refine (LiftFlat.polyNorm_add _ (fun _ => zero_le_one) _ _).trans ?_
    have h₁ := hD₁.2
    have h₂ := hD₂.2
    norm_num at h₁ h₂
    linarith
  have ha := (hdiff A (hA.1.trans (by decide)) r r₀ x R (g ^ 2 * R) hR hr hr₀ hδ).mono
    (show C * R ^ (5 + 2) * liftPolyNorm (fun _ => 1) A * (g ^ 2 * R) ≤
      2 * C * g ^ 2 * R ^ 8 * M * B by
      calc
        _ ≤ C * R ^ (5 + 2) * (M * 2 * B) * (g ^ 2 * R) := by gcongr; exact hA.2
        _ = _ := by ring)
  have hd := (hdiff D hD.1 r r₀ x R (g ^ 2 * R) hR hr hr₀ hδ).mono
    (show C * R ^ (5 + 2) * liftPolyNorm (fun _ => 1) D * (g ^ 2 * R) ≤
      6 * C * g ^ 2 * R ^ 8 * M * B by
      calc
        _ ≤ C * R ^ (5 + 2) * (6 * M * B) * (g ^ 2 * R) := by gcongr; exact hD.2
        _ = _ := by ring)
  have hd' := (hd.smul g).mono (show ‖g‖ * (6 * C * g ^ 2 * R ^ 8 * M * B) ≤
      6 * C * g ^ 2 * R ^ 8 * M * B by
    rw [Real.norm_of_nonneg hg]
    exact mul_le_of_le_one_left (by positivity) hg₁)
  have hextra := modelSource_extra_jet Q U v₁ v₂ hQ hU B M R g hB hM hR hg hg₁
    hQN hUN hv₁ hv₂ r err x hr he
  have hsum := (ha.add hd').add hextra
  refine (hsum.congr (Filter.Eventually.of_forall fun t => ?_)).mono ?_
  · rw [modelSource_identity Q U v₀ v₁ v₂ g (r t) (v t)]
    simp only [A, D, err, smul_eq_mul]
    ring
  · have hnonneg : 0 ≤ 8 * C * g ^ 2 * R ^ 8 * M * B := by positivity
    nlinarith [mul_nonneg hnonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end
end SigmaModel.LiftSource
