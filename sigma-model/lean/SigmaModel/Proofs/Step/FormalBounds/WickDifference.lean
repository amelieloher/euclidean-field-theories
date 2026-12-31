module

public import SigmaModel.Proofs.Step.FormalBounds.WickNorm

/-!
# Replacement estimate for the finite heat exponential (L2050–L2055)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial

variable {X X' : Type}

private theorem legCov_sub (C C' : X → X → ℝ) (a b : Leg X X') :
    legCov (fun x y => C x y - C' x y) a b = legCov C a b - legCov C' a b := by
  cases a <;> cases b <;> simp only [legCov, sub_self]
  ring

private theorem letterTrace_sub (n : ℕ) (C C' : X → X → ℝ) (s : Sym2 (Leg X X')) :
    letterTrace n (fun x y => C x y - C' x y) s =
      letterTrace n C s - letterTrace n C' s := by
  induction s using Sym2.ind with
  | _ a b =>
    change (n : ℝ) * legCov (fun x y => C x y - C' x y) a b = _
    rw [legCov_sub]
    change (n : ℝ) * (legCov C a b - legCov C' a b) =
      (n : ℝ) * legCov C a b - (n : ℝ) * legCov C' a b
    ring

private theorem letterJoin_sub (C C' : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    letterJoin (fun x y => C x y - C' x y) s t = letterJoin C s t - letterJoin C' s t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, legCov_sub, sub_smul]
      abel

theorem heat_cov_sub (n : ℕ) (C C' : X → X → ℝ) (p : WickPolynomial X X') :
    gramHeat n C p - gramHeat n C' p = gramHeat n (fun x y => C x y - C' x y) p := by
  unfold gramHeat
  simp only [letterTrace_sub, letterJoin_sub, sub_smul, sub_mul,
    Finset.sum_sub_distrib, smul_sub]
  abel

private theorem heat_sub (n : ℕ) (C : X → X → ℝ) (p q : WickPolynomial X X') :
    gramHeat n C (p - q) = gramHeat n C p - gramHeat n C q := by
  have h : p - q + q = p := sub_add_cancel _ _
  apply eq_sub_of_add_eq
  rw [← heat_add, h]

private theorem polynomialMass_add {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (p q : WickPolynomial X X') :
    polynomialMass ω (p + q) ≤ polynomialMass ω p + polynomialMass ω q := by
  apply polynomialMass_le
  rw [coe_add]
  exact normLe_add (normLe_polynomialMass hω p) (normLe_polynomialMass hω q)

/-- The bound for replacing a heat factor in one iterate. -/
@[expose] noncomputable def heatDiffWeight (M P : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => M * heatDiffWeight M P k + P * M ^ k

private theorem heatDiffWeight_nonneg {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) (k : ℕ) :
    0 ≤ heatDiffWeight M P k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => unfold heatDiffWeight; positivity

@[expose] noncomputable def wickDiffConstant (n D : ℕ) (B : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D + 1), (k.factorial : ℝ)⁻¹ *
    heatDiffWeight (n * B * D + 2 * B * (D : ℝ) ^ 2) (n * D + 2 * (D : ℝ) ^ 2) k

theorem wickDiffConstant_nonneg (n D : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ wickDiffConstant n D B := by
  unfold wickDiffConstant
  exact Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (heatDiffWeight_nonneg (by positivity) (by positivity) k)

private theorem iterate_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) (k : ℕ) :
    polynomialMass ω ((gramHeat n C)^[k] p) ≤
      (n * B * D + 2 * B * (D : ℝ) ^ 2) ^ k * polynomialMass ω p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    let M := (n : ℝ) * B * D + 2 * B * (D : ℝ) ^ 2
    have hM : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ ≤ M * polynomialMass ω ((gramHeat n C)^[k] p) :=
        heat_norm hω hB hC n _ ((heat_iterate_degree n C k p).trans hD)
      _ ≤ M * (M ^ k * polynomialMass ω p) := mul_le_mul_of_nonneg_left ih hM
      _ = _ := by ring

private theorem iterate_diff_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C C' : X → X → ℝ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hC : ∀ x y, |C x y| ≤ B) (hC' : ∀ x y, |C' x y| ≤ B)
    (hCC' : ∀ x y, |C x y - C' x y| ≤ δ)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) (k : ℕ) :
    polynomialMass ω ((gramHeat n C)^[k] p - (gramHeat n C')^[k] p) ≤
      δ * heatDiffWeight (n * B * D + 2 * B * (D : ℝ) ^ 2) (n * D + 2 * (D : ℝ) ^ 2) k *
        polynomialMass ω p := by
  let M := (n : ℝ) * B * D + 2 * B * (D : ℝ) ^ 2
  let P := (n : ℝ) * D + 2 * (D : ℝ) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  induction k with
  | zero => simp [polynomialMass, heatDiffWeight]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let u := (gramHeat n C)^[k] p
    let v := (gramHeat n C')^[k] p
    have huv : (u - v).totalDegree ≤ D := by
      rw [sub_eq_add_neg]
      apply (totalDegree_add _ _).trans
      rw [totalDegree_neg]
      exact max_le ((heat_iterate_degree n C k p).trans hD)
        ((heat_iterate_degree n C' k p).trans hD)
    have hv : v.totalDegree ≤ D := (heat_iterate_degree n C' k p).trans hD
    have he : gramHeat n C u - gramHeat n C' v =
        gramHeat n C (u - v) + gramHeat n (fun x y => C x y - C' x y) v := by
      rw [heat_sub, ← heat_cov_sub]
      abel
    change polynomialMass ω (gramHeat n C u - gramHeat n C' v) ≤ _
    rw [he]
    have h1 := heat_norm hω hB hC n _ huv
    have h2 := heat_norm hω hδ hCC' n _ hv
    have h2' : polynomialMass ω (gramHeat n (fun x y => C x y - C' x y) v) ≤
        (δ * P) * polynomialMass ω v := by
      convert h2 using 1
      dsimp [P]
      ring
    calc
      _ ≤ polynomialMass ω (gramHeat n C (u - v)) +
          polynomialMass ω (gramHeat n (fun x y => C x y - C' x y) v) :=
        polynomialMass_add hω _ _
      _ ≤ M * polynomialMass ω (u - v) + (δ * P) * polynomialMass ω v := add_le_add h1 h2'
      _ ≤ M * (δ * heatDiffWeight M P k * polynomialMass ω p) +
          (δ * P) * (M ^ k * polynomialMass ω p) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hM)
          (mul_le_mul_of_nonneg_left (iterate_norm hω hB hC' n p hD k) (by positivity))
      _ = _ := by
        change _ = δ * (M * heatDiffWeight M P k + P * M ^ k) * polynomialMass ω p
        ring

theorem polyMean_diff_norm {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C C' : X → X → ℝ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hC : ∀ x y, |C x y| ≤ B) (hC' : ∀ x y, |C' x y| ≤ B)
    (hCC' : ∀ x y, |C x y - C' x y| ≤ δ)
    (n : ℕ) (p : WickPolynomial X X') {D : ℕ} (hD : p.totalDegree ≤ D) :
    Gram.NormLe ((polyMean n C p : Gram X X') - (polyMean n C' p : Gram X X')) ω
      (δ * wickDiffConstant n D B * polynomialMass ω p) := by
  classical
  change Gram.NormLe
    (coeToMvPowerSeries.ringHom (polyMean n C p) - coeToMvPowerSeries.ringHom (polyMean n C' p)) ω _
  rw [← map_sub, coeToMvPowerSeries.ringHom_apply]
  apply normLe_mono (normLe_polynomialMass hω _)
  rw [polyMean_fixed n C p D hD, polyMean_fixed n C' p D hD, ← map_sub]
  apply (outer_norm hω _).trans
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  apply polynomialMass_le
  unfold wickDiffConstant
  rw [Finset.mul_sum, Finset.sum_mul]
  apply normLe_poly_sum (fun a => zero_le_one.trans (hω a)) _
  intro k _
  rw [coe_smul]
  apply normLe_mono (normLe_smul (normLe_polynomialMass hω _) _)
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (iterate_diff_norm hω hB hδ hC hC' hCC' n p hD k)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by ring

end SigmaModel.FormalBoundsEstimates
