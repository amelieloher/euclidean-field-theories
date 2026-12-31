module

public import SigmaModel.Proofs.Exp.WeightFactor.Geometry
public import SigmaModel.Proofs.Exp.Integrands.Incoming
public import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude

/-! # Polynomial perturbations for WeightFactorContinuity (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

open LocSiteSums

/-- An absolute coefficient budget for bounded tests of polynomial displacements. -/
theorem coefficient_test_budget {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {U : ℝ}
    (ha : CoefBound a σ U) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (f : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ)
    (hf : ∀ r, |f r| ≤ 2 * displacementFactor r) :
    Summable (fun r => a p.1 p.2 r * f r) ∧
      |∑' r, a p.1 p.2 r * f r| ≤ 2 * U := by
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    |a p.1 p.2 r| * displacementFactor r ^ 3
  have hpos (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ W r := by
    have := displacement_one_le r
    dsimp [W]
    positivity
  have hle (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, W r ≤ U := by
    refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 S)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (displacement_cubed_le r (ha p hp).1.le).trans (le_add_of_nonneg_right ?_)
    split <;> positivity
  have hs := summable_of_sum_le hpos hle
  have hbound (r : Fin p.2 → Site 0 0 × Site 0 0) :
      |a p.1 p.2 r * f r| ≤ 2 * W r := by
    rw [abs_mul]
    dsimp [W]
    calc
      _ ≤ |a p.1 p.2 r| * (2 * displacementFactor r) :=
        mul_le_mul_of_nonneg_left (hf r) (abs_nonneg _)
      _ ≤ |a p.1 p.2 r| * (2 * displacementFactor r ^ 3) := by
        gcongr
        simpa only [pow_one] using
          pow_le_pow_right₀ (displacement_one_le r) (show 1 ≤ 3 by decide)
      _ = _ := by ring
  have habs := (hs.mul_left 2).of_nonneg_of_le (fun r => abs_nonneg _) hbound
  refine ⟨habs.of_norm_bounded (fun r => (Real.norm_eq_abs _).le), ?_⟩
  calc
    _ ≤ ∑' r, |a p.1 p.2 r * f r| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using habs :
          Summable fun r => ‖a p.1 p.2 r * f r‖)
    _ ≤ ∑' r, 2 * W r := habs.tsum_le_tsum hbound (hs.mul_left 2)
    _ ≤ 2 * U := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_le hle) (by norm_num)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
private noncomputable def polynomialTest (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (x : G) {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
    X.graphMask s (X.polyEdges r x) *
      polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend s.q) else 0

private theorem polynomialTest_bound (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (x : G) {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    |polynomialTest X s P x r| ≤ 2 * displacementFactor r := by
  classical
  unfold polynomialTest
  split
  · rw [abs_mul]
    have h := IntegrandBounded.graphMask_range X s.B s.m s.V (X.polyEdges r x) s.q
    rw [abs_of_nonneg h.1]
    calc
      _ ≤ 1 * (2 * displacementFactor r) :=
        mul_le_mul h.2 (polyTermOn_bound _ _ _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [abs_zero]
    linarith [displacement_one_le r]

private theorem polynomialTest_same {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (x : G) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) :
    polynomialTest X s P x r = polynomialTest Y s P x r := by
  rw [h.same]
  rfl

open Classical in
private theorem polyExp_as_test (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (j : ℕ) (o : G') (P : Finset G') :
    X.polyExp s j o P =
      -∑ h ∈ polyOrders.filter (·.1 = j), X.b ^ ((h.2 : ℤ) - h.1) *
        ∑ x ∈ X.sites {o}, ∑' r, X.poly h.1 h.2 r * polynomialTest X s P x r := by
  unfold StepOn.polyExp
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply tsum_congr
  intro r
  unfold polynomialTest
  split <;> simp [mul_assoc, *]

/-- With physical spins fixed, the polynomial term is Lipschitz in its coefficients. -/
theorem polyExp_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {σ : ℕ → ℕ → ℝ} {U t : ℝ} (ha : CoefBound X.poly σ U)
    (hb : CoefBound Y.poly σ U) (hc : CoefBound (X.poly - Y.poly) σ t)
    (s : StepState n G G') (j : ℕ) (o : G') (P : Finset G') :
    |X.polyExp s j o P - Y.polyExp s j o P| ≤
      (∑ p ∈ polyOrders.filter (·.1 = j), |X.b ^ ((p.2 : ℤ) - p.1)|) *
        (X.sites {o}).card * (2 * t) := by
  classical
  have hs : Y.sites {o} = X.sites {o} := by rw [h.same]; rfl
  have hh : Y.b = X.b := by rw [h.same]
  rw [polyExp_as_test, polyExp_as_test, hs, hh, neg_sub_neg, abs_sub_comm]
  have hsum (p : ℕ × ℕ) (hp : p ∈ polyOrders) (x : G) :
      |(∑' r, X.poly p.1 p.2 r * polynomialTest X s P x r) -
        (∑' r, Y.poly p.1 p.2 r * polynomialTest Y s P x r)| ≤ 2 * t := by
    simp_rw [← polynomialTest_same h]
    let f := polynomialTest X s P x (k := p.2)
    have htest (r : Fin p.2 → Site 0 0 × Site 0 0) := polynomialTest_bound X s P x r
    have hX := (coefficient_test_budget ha hp f htest).1
    have hY := (coefficient_test_budget hb hp f htest).1
    have hdiff := (coefficient_test_budget hc hp f htest).2
    change |(∑' r, X.poly p.1 p.2 r * f r) -
        (∑' r, Y.poly p.1 p.2 r * f r)| ≤ _
    rw [← hX.tsum_sub hY]
    simpa only [Pi.sub_apply, sub_mul] using hdiff
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ polyOrders.filter (·.1 = j),
        |X.b ^ ((p.2 : ℤ) - p.1) *
          (∑ x ∈ X.sites {o}, ∑' r, X.poly p.1 p.2 r * polynomialTest X s P x r) -
         X.b ^ ((p.2 : ℤ) - p.1) *
          (∑ x ∈ X.sites {o}, ∑' r, Y.poly p.1 p.2 r * polynomialTest Y s P x r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ polyOrders.filter (·.1 = j),
        |X.b ^ ((p.2 : ℤ) - p.1)| * ((X.sites {o}).card * (2 * t)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_sum (s := X.sites {o})
        (fun x _ => hsum p (Finset.mem_filter.mp hp).1 x)
    _ = _ := by rw [← Finset.sum_mul]; ring

end SigmaModel.WeightFactor
