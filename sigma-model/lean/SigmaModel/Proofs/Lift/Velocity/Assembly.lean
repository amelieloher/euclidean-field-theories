module

public import SigmaModel.Proofs.Lift.Velocity.Columns
public import SigmaModel.Proofs.Lift.Velocity.Polynomial
public import SigmaModel.Proofs.Lift.Velocity.Boundary

/-!
The polynomial products in the velocity expansion, L4022–L4026 and L4040–L4042.
-/

public section

open scoped Matrix
open MvPolynomial ContinuousLinearMap
namespace SigmaModel.LiftVelocity

open Bg LiftFlat LiftFlatScore
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Poly := MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ

@[expose] def correctionPoly₁ (e : Sph n) (P : D.InputCoord → Poly D)
    (x : LiftLabel (Fine D) n) : Poly D :=
  ∑ j : Fin n, C (columnConst e x.2 j) * P (x.1, j)

@[expose] def correctionPoly₂ (e : Sph n) (P Q : D.InputCoord → Poly D)
    (x : LiftLabel (Fine D) n) : Poly D :=
  ∑ j : Fin n, (C (columnConst e x.2 j) * Q (x.1, j) +
    columnLin D e x j * P (x.1, j))

theorem correctionPoly_degrees (e : Sph n) (P Q : D.InputCoord → Poly D)
    (h : ∀ i, (P i).totalDegree ≤ 1 ∧ (Q i).totalDegree ≤ 2) (x : LiftLabel (Fine D) n) :
    (correctionPoly₁ D e P x).totalDegree ≤ 1 ∧
      (correctionPoly₂ D e P Q x).totalDegree ≤ 2 := by
  constructor
  · apply degree_sum_le
    intro j _
    exact (degree_C_mul_le _ _).trans (h _).1
  · apply degree_sum_le
    intro j _
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (degree_C_mul_le _ _).trans (h _).2
    · exact (totalDegree_mul _ _).trans (by linarith [columnLin_degree D e x j, (h (x.1,j)).1])

/-- Fixed-degree columns multiply the inverse polynomials at half the original
spatial rate. The extra argument at the parent costs at most one side length. -/
theorem correctionPoly_weight {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A) (e : Sph n)
    (Y : (liftAux L D.strength).Grp 1) (a M B : ℝ) (ha : 0 < a) (hM : 1 ≤ M)
    (hconst : ∀ τ j, |columnConst e τ j| ≤ M)
    (hsl : ∀ τ j, ‖columnSlope e τ j‖ ≤ M)
    (P Q : D.InputCoord → Poly D)
    (h : ∑ i, Real.exp (a * (liftAux L D.strength).liftParentDist D.grid 0 i.1 Y) *
      (liftPolyNorm (D.polyWeight a Y) (P i) + liftPolyNorm (D.polyWeight a Y) (Q i)) ≤ B) :
    ∑ x, Real.exp (a / 2 * (liftAux L D.strength).liftParentDist D.grid 0 x.1 Y) *
      (liftPolyNorm (D.polyWeight (a / 2) Y) (correctionPoly₁ D e P x) +
        liftPolyNorm (D.polyWeight (a / 2) Y) (correctionPoly₂ D e P Q x)) ≤
      (Fintype.card (RotPlane n) : ℝ) * (M * (1 + 2 * n * Real.exp (a / 2 * L))) * B := by
  classical
  let d := fun x : Fine D => (liftAux L D.strength).liftParentDist D.grid 0 x Y
  let w := D.polyWeight (a / 2) Y
  let W := D.polyWeight a Y
  let H := fun i => liftPolyNorm W (P i) + liftPolyNorm W (Q i)
  let K := M * (1 + 2 * n * Real.exp (a / 2 * L))
  have hw i : 0 ≤ w i := zero_le_one.trans (weight_one_le D _ (by positivity) Y i)
  have hW i : 0 ≤ W i := zero_le_one.trans (weight_one_le D _ ha.le Y i)
  have hwW i : w i ≤ W i := weight_mono D (by linarith) Y i
  have hH i : 0 ≤ H i := add_nonneg (polyNorm_nonneg W hW _) (polyNorm_nonneg W hW _)
  have hC (x : LiftLabel (Fine D) n) (j : Fin n) (S : Poly D) :
      liftPolyNorm w (C (columnConst e x.2 j) * S) ≤ M * liftPolyNorm W S :=
    (polyNorm_C_mul_le w hw _ _).trans (mul_le_mul (hconst _ _)
      (polyNorm_mono hw hwW S) (polyNorm_nonneg w hw _) (by linarith))
  have hl (x : LiftLabel (Fine D) n) (j : Fin n) :
      liftPolyNorm w (columnLin D e x j) ≤
        2 * n * M * Real.exp (a / 2 * (d x.1 + L)) := by
    apply columnLin_norm D e x j M (by linarith) (hsl _ _) w hw _ (by positivity)
    · intro k
      change Real.exp (a / 2 * d x.1) ≤ _
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [Nat.cast_nonneg (α := ℝ) L])
        (by positivity))
    · intro k
      change Real.exp (a / 2 * L * ((liftAux L D.strength).per 1).dist (D.chart.parent x.1) Y) ≤ _
      apply Real.exp_le_exp.mpr
      have hh := parent_weight_dist D hg hr x.1 Y
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hrow (x : LiftLabel (Fine D) n) :
      liftPolyNorm w (correctionPoly₁ D e P x) + liftPolyNorm w (correctionPoly₂ D e P Q x) ≤
        ∑ j : Fin n, K * Real.exp (a / 2 * d x.1) * H (x.1, j) := by
    refine (add_le_add (polyNorm_sum w hw _ _) (polyNorm_sum w hw _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    refine (add_le_add (hC x j _) (polyNorm_add w hw _ _)).trans ?_
    refine (add_le_add le_rfl (add_le_add (hC x j _) (polyNorm_mul w hw _ _))).trans ?_
    have hh := mul_le_mul (hl x j) (polyNorm_mono hw hwW (P (x.1,j)))
      (polyNorm_nonneg w hw _) (by positivity)
    refine (add_le_add le_rfl (add_le_add le_rfl hh)).trans ?_
    have hex : 1 ≤ Real.exp (a / 2 * d x.1) :=
      Real.one_le_exp (mul_nonneg (by positivity) (Tools.parentDist_nonneg _ _ _ _ _))
    let p := liftPolyNorm W (P (x.1,j))
    let q := liftPolyNorm W (Q (x.1,j))
    let t := Real.exp (a / 2 * d x.1)
    let u := Real.exp (a / 2 * L)
    have hp : 0 ≤ p := polyNorm_nonneg W hW _
    have hq : 0 ≤ q := polyNorm_nonneg W hW _
    have htu : Real.exp (a / 2 * (d x.1 + L)) = t * u := by
      rw [mul_add, Real.exp_add]
    rw [htu]
    change M * p + (M * q + 2 * n * M * (t * u) * p) ≤ K * t * (p + q)
    calc
      _ ≤ M * (p + q) * t + 2 * n * M * (t * u) * (p + q) := by
        have h₁ := le_mul_of_one_le_right (mul_nonneg (by linarith : 0 ≤ M)
          (add_nonneg hp hq)) hex
        have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := p) hq)
          (by positivity : 0 ≤ 2 * (n : ℝ) * M * (t * u))
        linarith
      _ = _ := by dsimp [K,u]; ring
  calc
    _ ≤ ∑ x : LiftLabel (Fine D) n, Real.exp (a / 2 * d x.1) *
        ∑ j : Fin n, K * Real.exp (a / 2 * d x.1) * H (x.1,j) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (by positivity)
    _ = (Fintype.card (RotPlane n) : ℝ) * K *
        ∑ i : D.InputCoord, Real.exp (a * d i.1) * H i := by
      have he (x : Fine D) (j : Fin n) :
          Real.exp (a / 2 * d x) * (K * Real.exp (a / 2 * d x) * H (x,j)) =
            K * (Real.exp (a * d x) * H (x,j)) := by
        rw [show a * d x = a / 2 * d x + a / 2 * d x by ring, Real.exp_add]
        ring
      calc
        _ = ∑ x : LiftLabel (Fine D) n, K *
            ∑ j : Fin n, Real.exp (a * d x.1) * H (x.1,j) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Finset.mul_sum, he]
        _ = ∑ y : Fine D, ∑ τ : RotPlane n, K *
            ∑ j : Fin n, Real.exp (a * d y) * H (y,j) := Fintype.sum_prod_type _
        _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          simp only [mul_assoc, ← Finset.mul_sum]
          rw [Fintype.sum_prod_type (fun i : D.InputCoord => Real.exp (a * d i.1) * H i)]
          simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Multiplying two expansions through first order costs a second-order product
of their first-order coefficients and the two pre-existing remainders. -/
theorem column_product_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F₀ F₁ m M₀ M₁ : E → ℝ} {p : E} {g A : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hA : 0 ≤ A)
    (hM : JetAt 2 m p A) (hM₁ : JetAt 2 M₁ p A)
    (hF₀ : JetAt 2 F₀ p A) (hF₁ : JetAt 2 F₁ p A)
    (hE : JetAt 2 (fun q => f q - F₀ q - g * F₁ q) p (A * g ^ 2))
    (hR : JetAt 2 (fun q => m q - M₀ q - g * M₁ q) p (A * g ^ 2)) :
    JetAt 2 (fun q => g * (m q * f q) - g * (M₀ q * F₀ q) -
      g ^ 2 * (M₀ q * F₁ q + M₁ q * F₀ q)) p (16 * A ^ 2 * g ^ 3) := by
  have hfg := hF₁.smul g
  rw [Real.norm_of_nonneg hg] at hfg
  have hF := (hF₀.add hfg).mono (by nlinarith [mul_le_of_le_one_left hA hg1] :
    A + g * A ≤ 2 * A)
  have h₁ := hR.mul hF
  have h₂ := hM.mul hE
  have h₃ := (hM₁.mul hF₁).smul (g ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg g)] at h₃
  have h := ((h₁.add h₂).add h₃).smul g
  rw [Real.norm_of_nonneg hg] at h
  refine (h.mono ?_).congr (Filter.Eventually.of_forall fun q => ?_)
  · ring_nf
    rfl
  · simp only [smul_eq_mul]
    ring

/-- The scalar coordinates of the joint box have norm-one linear readouts. -/
theorem evalCommon_jet (P : Poly D) (hd : P.totalDegree ≤ 2) (p : D.CommonCoords)
    (R : ℝ) (hR : 1 ≤ R) (hp : ‖p‖ ≤ R) :
    JetAt 2 (D.evalCommon P) p (64 * R ^ 2 * liftPolyNorm (fun _ => 1) P) := by
  let T : D.InputCoord ⊕ D.OutputCoord → D.CommonCoords →L[ℝ] ℝ := Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (snd ℝ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (fst ℝ _ _))
  have ht (i : D.InputCoord ⊕ D.OutputCoord) : ‖T i‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro q
    cases i with
    | inl i =>
      change ‖q.2 i‖ ≤ _
      rw [one_mul]
      exact (norm_le_pi_norm q.2 i).trans (le_max_right _ _)
    | inr i =>
      change ‖q.1 i‖ ≤ _
      rw [one_mul]
      exact (norm_le_pi_norm q.1 i).trans (le_max_left _ _)
  have h := eval_jet P T ht 2 hd p hR hp
  have he (q : D.CommonCoords) : D.evalCommon P q = P.eval (fun i => T i q) := by
    unfold LiftStepData.evalCommon
    rw [show Sum.elim q.2 q.1 = fun i => T i q from funext fun i => by cases i <;> rfl]
  refine (h.mono ?_).congr (Filter.Eventually.of_forall he)
  norm_num
  ring_nf
  rfl

end
end SigmaModel.LiftVelocity
