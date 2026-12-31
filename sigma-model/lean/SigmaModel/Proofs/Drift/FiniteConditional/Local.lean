module

public import SigmaModel.Proofs.Drift.FiniteConditional.LocalData

/-! # DriftFiniteConditional, L2219–2236 and L2250–2263.
A fixed external field, with the varying precision integrated exactly. -/

public section

open MeasureTheory Filter Finset Matrix
open scoped Topology Matrix Kronecker

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

private theorem small_scalar {ι : Type} [Fintype ι] {a : ℝ → ℝ}
    (ha : ContinuousAt a 0) (ha₀ : a 0 = 0) (p : (ι → ℝ) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ z, |p z| ≤ B * (1 + ‖z‖) ^ 2) :
    SmallExponent (fun t z => a t * p z) := by
  intro c hc
  have hpos : 0 < B + 1 := by linarith
  have he := ha.norm.eventually_lt_const (show ‖a 0‖ < c / (B + 1) by
    rw [ha₀, norm_zero]; positivity)
  filter_upwards [he] with t ht
  intro z
  rw [abs_mul]
  refine (mul_le_mul (le_of_lt ht) (hp z) (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

private theorem small_add {ι : Type} [Fintype ι] {p q : ℝ → (ι → ℝ) → ℝ}
    (hp : SmallExponent p) (hq : SmallExponent q) :
    SmallExponent (fun t z => p t z + q t z) := by
  intro c hc
  filter_upwards [hp (c / 2) (by positivity), hq (c / 2) (by positivity)] with t ht ht'
  intro z
  exact (abs_add_le ..).trans ((add_le_add (ht z) (ht' z)).trans_eq (by ring))

private theorem small_sum {ι J : Type} [Fintype ι] (s : Finset J)
    (p : J → ℝ → (ι → ℝ) → ℝ) (hp : ∀ i ∈ s, SmallExponent (p i)) :
    SmallExponent (fun t z => ∑ i ∈ s, p i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    exact Eventually.of_forall fun _ _ => by simp; positivity
  | insert i s hi ih =>
    simpa only [sum_insert hi] using small_add (hp i (mem_insert_self ..))
      (ih fun j hj => hp j (mem_insert_of_mem hj))

private theorem quadratic_sub {d : ℕ} {X : Type} [Fintype X]
    (A B : Matrix X X ℝ) (v : X → Amb d) :
    driftFiniteQuadratic (A - B) v = driftFiniteQuadratic A v - driftFiniteQuadratic B v := by
  simp only [driftFiniteQuadratic, Matrix.sub_apply, sub_mul, sum_sub_distrib, sub_div]

namespace Data

variable {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def q (D : Data d X Y) (v : Y → Amb d) (t : ℝ) (z : X × Fin d → ℝ) : ℝ :=
  driftFiniteQuadratic (D.K t - D.K 0) (D.u 0 v z) + driftFiniteAreaAction t v

private def r (D : Data d X Y) (v : Y → Amb d) (t : ℝ) (z : X × Fin d → ℝ) : ℝ :=
  (driftActionTerms D.Q (D.T t) (D.u 0 v z) v).1

private def s (D : Data d X Y) (v : Y → Amb d) (t : ℝ) (z : X × Fin d → ℝ) : ℝ :=
  (driftActionTerms D.Q (D.T t) (D.u 0 v z) v).2

private def k (D : Data d X Y) (v : Y → Amb d) (t : ℝ) : ℝ :=
  D.f t - D.f 0 + (driftFiniteQuadratic (D.S t) v -
    driftFiniteQuadratic (D.S 0) v) + driftFiniteAreaAction t v

omit [DecidableEq Y] in
private theorem u0_path (D : Data d X Y) (v : Y → Amb d) (x : X) (i : Fin d) :
    PolyPath 2 (fun _ z => D.u 0 v z x i) :=
  (PolyPath.const (prediction (D.P 0) v x i)).add (PolyPath.coord (x,i))

omit [DecidableEq Y] in
private theorem q_path (D : Data d X Y) (v : Y → Amb d) : PolyPath 2 (D.q v) :=
  (quadratic_path (fun t => D.K t - D.K 0) (fun _ z => D.u 0 v z)
    (fun x y => (D.smoothK x y).sub contDiffAt_const) (D.u0_path v)).add
      (area_path (fun _ _ => v) (fun y i => PolyPath.const (v y i)))

private theorem rs_path (D : Data d X Y) (v : Y → Amb d) :
    PolyPath 2 (D.r v) ∧ PolyPath 2 (D.s v) :=
  action_terms_path D.Q D.rows D.T D.smoothF D.smoothG D.multiF D.multiG
    (fun _ z => D.u 0 v z) (fun _ _ => v) (D.u0_path v) (fun y i => PolyPath.const (v y i))

omit [DecidableEq Y] in
private theorem q_zero (D : Data d X Y) (v : Y → Amb d) (z : X × Fin d → ℝ) :
    D.q v 0 z = 0 := by simp [q, driftFiniteQuadratic, driftFiniteAreaAction]

private theorem k_zero (D : Data d X Y) (v : Y → Amb d) : D.k v 0 = 0 := by
  simp [k, driftFiniteAreaAction]

private theorem k_smooth (D : Data d X Y) (v : Y → Amb d) : ContDiffAt ℝ 2 (D.k v) 0 :=
  ((D.smoothf.sub contDiffAt_const).add ((D.smoothSchur v).sub contDiffAt_const)).add
    (smoothArea v)

omit [DecidableEq Y] in
private theorem u0_bound (D : Data d X Y) (v : Y → Amb d) (x : X) (i : Fin d)
    (z : X × Fin d → ℝ) :
    |D.u 0 v z x i| ≤ (1 + |prediction (D.P 0) v x i|) * (1 + ‖z‖) := by
  change |prediction (D.P 0) v x i + z (x,i)| ≤ _
  refine (abs_add_le ..).trans ?_
  have hz := norm_le_pi_norm z (x,i)
  rw [Real.norm_eq_abs] at hz
  nlinarith only [hz, mul_nonneg (abs_nonneg (prediction (D.P 0) v x i)) (norm_nonneg z),
    norm_nonneg z]

omit [DecidableEq Y] in
private theorem q_small (D : Data d X Y) (v : Y → Amb d) : SmallExponent (D.q v) := by
  have hA : SmallExponent (fun t (_ : X × Fin d → ℝ) => driftFiniteAreaAction t v) := by
    have h := small_scalar (smoothArea v).continuousAt (by simp [driftFiniteAreaAction])
      (fun _ : X × Fin d → ℝ => 1) zero_le_one
      (fun z => by
        simp only [abs_one, one_mul]
        exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))
    simpa only [mul_one] using h
  unfold q driftFiniteQuadratic
  apply small_add _ hA
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Matrix.sub_apply, Finset.mul_sum, Finset.sum_div]
  apply small_sum
  intro x _
  apply small_sum
  intro y _
  apply small_sum
  intro i _
  let a (t : ℝ) := (D.K t x y - D.K 0 x y) / 2
  let p (z : X × Fin d → ℝ) := D.u 0 v z x i * D.u 0 v z y i
  have hpa : ∀ z, |p z| ≤
      ((1 + |prediction (D.P 0) v x i|) * (1 + |prediction (D.P 0) v y i|)) *
        (1 + ‖z‖) ^ 2 := by
    intro z
    change |D.u 0 v z x i * D.u 0 v z y i| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (D.u0_bound v x i z) (D.u0_bound v y i z)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := small_scalar ((D.smoothK x y).sub contDiffAt_const |>.div_const 2).continuousAt
    (show a 0 = 0 by simp [a]) p (by positivity) hpa
  convert hh using 1
  funext t z
  change (D.K t x y - D.K 0 x y) * (D.u 0 v z y i * D.u 0 v z x i) / 2 =
    (D.K t x y - D.K 0 x y) / 2 * (D.u 0 v z x i * D.u 0 v z y i)
  ring

private def shift (D : Data d X Y) (v : Y → Amb d) (t : ℝ) : X × Fin d → ℝ :=
  coordinates (prediction (D.P t) v - prediction (D.P 0) v)

omit [DecidableEq Y] in
private theorem u_shift (D : Data d X Y) (v : Y → Amb d) (t : ℝ) (z : X × Fin d → ℝ) :
    D.u 0 v (D.shift v t + z) = D.u t v z := by
  unfold u shift
  rw [field_add, field_coordinates]
  abel

private theorem q_complete (D : Data d X Y) (v : Y → Amb d) (t : ℝ)
    (ht : (D.H t).PosDef) (z : X × Fin d → ℝ) :
    D.q v t z = quad (D.prec t) (z - D.shift v t) - quad (D.prec 0) z +
      (driftFiniteQuadratic (D.S t) v - driftFiniteQuadratic (D.S 0) v +
        driftFiniteAreaAction t v) := by
  have h₁ := complete_square_field (D.K t) D.Q (D.u 0 v z) v ht
  have h₀ := complete_square_field (D.K 0) D.Q (D.u 0 v z) v D.positive
  change driftFiniteQuadratic (D.K t) (D.u 0 v z) +
      (∑ y, ‖v y - ∑ x, D.Q y x • D.u 0 v z x‖ ^ 2) / 2 =
    driftFiniteQuadratic (D.H t) (D.u 0 v z - prediction (D.P t) v) +
      driftFiniteQuadratic (D.S t) v at h₁
  change driftFiniteQuadratic (D.K 0) (D.u 0 v z) +
      (∑ y, ‖v y - ∑ x, D.Q y x • D.u 0 v z x‖ ^ 2) / 2 =
    driftFiniteQuadratic (D.H 0) (D.u 0 v z - prediction (D.P 0) v) +
      driftFiniteQuadratic (D.S 0) v at h₀
  have he₁ : D.u 0 v z - prediction (D.P t) v = field (z - D.shift v t) := by
    unfold u shift
    rw [field_sub, field_coordinates]
    abel
  have he₀ : D.u 0 v z - prediction (D.P 0) v = field z := by
    simp only [u]
    abel
  rw [he₁, quadratic_kronecker] at h₁
  rw [he₀, quadratic_kronecker] at h₀
  unfold q quad prec
  rw [quadratic_sub]
  linarith

private theorem integral_trunc (D : Data d X Y) (v : Y → Amb d) (t : ℝ) :
    (∫ z, (1 - t * (D.R t v z).1 +
      t ^ 2 * ((D.R t v z).1 ^ 2 / 2 - (D.R t v z).2)) ∂D.ν t) =
      1 - t * D.a v t + t ^ 2 * (D.a v t ^ 2 / 2 - D.b v t) := by
  obtain ⟨p, hp⟩ := (D.R_path v).1.polynomial t
  obtain ⟨q, hq⟩ := (D.R_path v).2.polynomial t
  have hi : Integrable (fun z => (D.R t v z).1) (D.ν t) :=
    (Bg.WickStep.integrableEval (D.cov t) p).congr (Eventually.of_forall fun z => (hp z).symm)
  have hi₂ : Integrable (fun z => (D.R t v z).2) (D.ν t) :=
    (Bg.WickStep.integrableEval (D.cov t) q).congr (Eventually.of_forall fun z => (hq z).symm)
  have hi₁₂ : Integrable (fun z => (D.R t v z).1 ^ 2) (D.ν t) :=
    (Bg.WickStep.integrableEval (D.cov t) (p ^ 2)).congr (Eventually.of_forall fun z =>
      by simp only [map_pow, hp])
  have : IsProbabilityMeasure (D.ν t) := Bg.WickStep.coordsProbability _ _
  have hleft : Integrable (fun z => 1 - t * (D.R t v z).1) (D.ν t) :=
    (integrable_const _).sub (hi.const_mul _)
  have hdiff : Integrable (fun z => (D.R t v z).1 ^ 2 / 2 - (D.R t v z).2) (D.ν t) :=
    (hi₁₂.div_const 2).sub hi₂
  rw [integral_add hleft (hdiff.const_mul (t ^ 2)),
    integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub (hi₁₂.div_const 2) hi₂, integral_div]
  simp only [integral_const, probReal_univ, one_smul, a_eq, b_eq]
  ring

private theorem change_integral (D : Data d X Y) (v : Y → Amb d) :
    ∀ᶠ t in 𝓝 0,
      (∫ z, Real.exp (-D.q v t z) *
        (1 - t * D.r v t z + t ^ 2 * (D.r v t z ^ 2 / 2 - D.s v t z)) ∂D.ν 0) =
      Real.exp (-D.k v t) * (1 - t * D.a v t +
        t ^ 2 * (D.a v t ^ 2 / 2 - D.b v t)) := by
  filter_upwards [D.positive_near] with t ht
  let p (z : X × Fin d → ℝ) :=
    1 - t * D.r v t z + t ^ 2 * (D.r v t z ^ 2 / 2 - D.s v t z)
  obtain ⟨hr, hs⟩ := D.rs_path v
  have hp : Measurable p := by
    unfold p
    exact (((continuous_const.sub (continuous_const.mul (hr.continuous t))).add
      (continuous_const.mul ((((hr.continuous t).pow 2).div_const 2).sub
      (hs.continuous t))))).measurable
  change (∫ z, Real.exp (-D.q v t z) * p z ∂D.ν 0) = _
  have h := gaussian_density_change (D.prec 0) (D.prec t) (D.prec_pos D.positive)
    (D.prec_pos ht) (D.shift v t)
    (driftFiniteQuadratic (D.S t) v - driftFiniteQuadratic (D.S 0) v +
      driftFiniteAreaAction t v) p hp
  simp only [D.q_complete v t ht, ν, cov_inv]
  rw [h]
  have hdet (t : ℝ) : Real.log (D.prec t).det / 2 = D.f t :=
    logdet_kronecker d (D.H t)
  rw [hdet, hdet]
  have hshift (z : X × Fin d → ℝ) :
      p (D.shift v t + z) =
        1 - t * (D.R t v z).1 + t ^ 2 * ((D.R t v z).1 ^ 2 / 2 - (D.R t v z).2) := by
    simp only [p, r, s, D.u_shift, R]
  simp_rw [hshift, ← D.cov_inv]
  rw [show D.f t - D.f 0 +
    (driftFiniteQuadratic (D.S t) v - driftFiniteQuadratic (D.S 0) v +
      driftFiniteAreaAction t v) = D.k v t by unfold k; ring]
  rw [show (∫ z, (1 - t * (D.R t v z).1 +
      t ^ 2 * ((D.R t v z).1 ^ 2 / 2 - (D.R t v z).2)) ∂Bg.gaussianCoords 0 (D.cov t)) =
      _ from D.integral_trunc v t]

/-- The conditional cumulants at one external field include the precision determinant. -/
theorem conditional_at (D : Data d X Y) (v : Y → Amb d) :
    let W (j : ℕ) (z : X × Fin d → ℝ) :=
      driftFiniteCoeff j (fun t => driftFiniteJointAction D.Q (D.T t) t (D.u 0 v z) v)
    (∫ z, W 1 z ∂D.ν 0) = driftFiniteCoeff 1 (D.e v) ∧
      (∫ z, W 2 z ∂D.ν 0) -
        ((∫ z, W 1 z ^ 2 ∂D.ν 0) - (∫ z, W 1 z ∂D.ν 0) ^ 2) / 2 =
          driftFiniteCoeff 2 (D.e v) := by
  intro W
  obtain ⟨hr, hs⟩ := D.rs_path v
  have h := conditional_coefficients (D.cov 0) (D.q_path v) hr hs (D.q_small v)
    (D.q_zero v) (D.k_smooth v) (D.smootha v) (D.smoothb v) (D.k_zero v)
    (D.change_integral v)
  dsimp only at h
  have hW (j : ℕ) (hj : 0 < j) (z : X × Fin d → ℝ) :
      W j z = driftFiniteCoeff j (fun t => D.q v t z + t * D.r v t z + t ^ 2 * D.s v t z) := by
    let c := driftFiniteQuadratic (D.K 0) (D.u 0 v z) +
      (∑ y, ‖v y - ∑ x, D.Q y x • D.u 0 v z x‖ ^ 2) / 2
    have he (t : ℝ) : driftFiniteJointAction D.Q (D.T t) t (D.u 0 v z) v =
        c + (D.q v t z + t * D.r v t z + t ^ 2 * D.s v t z) := by
      unfold c q r s driftFiniteJointAction driftFiniteEnergyAction driftActionTerms
        driftFiniteAreaAction K
      rw [quadratic_sub]
      ring
    simp only [W, he, driftFiniteCoeff, iteratedDeriv_const_add hj]
  have hE (j : ℕ) (hj : 0 < j) : driftFiniteCoeff j (D.e v) =
      driftFiniteCoeff j (fun t => D.k v t + t * D.a v t + t ^ 2 * D.b v t) := by
    have he (t : ℝ) : D.e v t = D.f 0 + driftFiniteQuadratic (D.S 0) v +
        (D.k v t + t * D.a v t + t ^ 2 * D.b v t) := by
      unfold e k
      ring
    rw [funext he]
    simp only [driftFiniteCoeff, iteratedDeriv_const_add hj]
  simp_rw [hW 1 (by decide), hW 2 (by decide), hE 1 (by decide), hE 2 (by decide)]
  exact h

end Data

end

end SigmaModel.DriftFiniteConditionalAux

