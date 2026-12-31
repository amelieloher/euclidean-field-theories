module

public import SigmaModel.Proofs.Step.FormalContraction.DotBounds
public import SigmaModel.Proofs.Step.FormalContraction.Square
public import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-!
# Weighted prediction estimates
L1787–L1795, L1972–L1984. The input from PredictionArray is used at the
same displacement weight on either side of the substitution.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

noncomputable def latticeWeight (σ : ℝ) (r : Lattice) : ℝ := polyWeight σ (toPlane r)

noncomputable def polyLegWeight (σ : ℝ) : Leg Lattice Lattice → ℝ
  | .out y => latticeWeight σ y
  | _ => 1

theorem latticeWeight_formula (σ : ℝ) (r : Lattice) :
    latticeWeight σ r = (1 + euclNorm r)^3 * Real.exp (σ * euclNorm r) := by
  rfl

theorem latticeWeight_site (σ : ℝ) (r : Site 0 0) :
    latticeWeight σ (toLattice r) = polyWeight σ r := by
  unfold latticeWeight
  have h : toPlane (toLattice r) = r := Prod.ext Int.cast_id Int.cast_id
  rw [h]

theorem latticeWeight_pos (σ : ℝ) (r : Lattice) : 0 < latticeWeight σ r := by
  rw [latticeWeight_formula]
  have h : 0 ≤ euclNorm r := Real.sqrt_nonneg _
  positivity

theorem polyLegWeight_pos (σ : ℝ) : ∀ a, 0 < polyLegWeight σ a := by
  intro a
  cases a <;> first | exact latticeWeight_pos _ _ | norm_num [polyLegWeight]

theorem latticeWeight_sym (σ : ℝ) (γ : Bool × Bool × Bool) (r : Lattice) :
    latticeWeight σ (symMap γ r) = latticeWeight σ r := by
  rw [latticeWeight_formula, latticeWeight_formula, sym_norm]

theorem latticeWeight_pow_le {σ : ℝ} (hσ : 0 ≤ σ) (r : Lattice) (j : ℕ) (hj : j ≤ 3) :
    euclNorm r ^ j ≤ latticeWeight σ r := by
  rw [latticeWeight_formula]
  have h : 0 ≤ euclNorm r := Real.sqrt_nonneg _
  have h1 : 1 ≤ 1 + euclNorm r := by linarith
  calc
    _ ≤ (1 + euclNorm r)^j := pow_le_pow_left₀ h (by linarith) _
    _ ≤ (1 + euclNorm r)^3 := pow_le_pow_right₀ h1 hj
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hσ h))

/-- The three Newton terms, regarded as rows of the prediction kernel. -/
noncomputable def predRemainder (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o r : Lattice) : Lattice → ℝ :=
  fun z => predArray g P o r z - predLinear g P o r z - predQuadratic g P o r z

theorem prediction_split (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice) :
    predArray g P o r = predLinear g P o r + predQuadratic g P o r +
      predRemainder g P o r := by
  funext z
  simp [predRemainder]

/-- The row estimates with the displacement weight included on the incoming side. -/
structure PredictionRows (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (σ K : ℝ) : Prop where
  linear_sum : ∀ o r, RowSummable (latticeWeight σ) (predLinear g P o r)
  quadratic_sum : ∀ o r, RowSummable (latticeWeight σ) (predQuadratic g P o r)
  remainder_sum : ∀ o r, RowSummable (latticeWeight σ) (predRemainder g P o r)
  linear_bound : ∀ o r,
    rowNorm (latticeWeight σ) (predLinear g P o r) ≤ K / g.side * latticeWeight σ r
  quadratic_bound : ∀ o r,
    rowNorm (latticeWeight σ) (predQuadratic g P o r) ≤ K / (g.side : ℝ)^2 * latticeWeight σ r
  remainder_bound : ∀ o r,
    rowNorm (latticeWeight σ) (predRemainder g P o r) ≤ K / (g.side : ℝ)^3 * latticeWeight σ r

theorem predictionRows_of_array (g : StepGrid) (P : Lattice → Lattice → ℝ)
    {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K) (hside : 0 < g.side)
    (hA : ∀ (o r : Lattice) (S : Finset Lattice),
      ∑ z ∈ S, latticeWeight σ z * |predLinear g P o r z| ≤ K * (euclNorm r / g.side) ∧
      ∑ z ∈ S, latticeWeight σ z * |predQuadratic g P o r z| ≤
        K * (euclNorm r / g.side)^2 ∧
      ∑ z ∈ S, latticeWeight σ z * |predRemainder g P o r z| ≤
        K * latticeWeight σ r / (g.side : ℝ)^3) :
    PredictionRows g P σ K := by
  have hsum (f : Lattice → ℝ) (A : ℝ)
      (h : ∀ S : Finset Lattice, ∑ z ∈ S, latticeWeight σ z * |f z| ≤ A) :
      RowSummable (latticeWeight σ) f ∧ rowNorm (latticeWeight σ) f ≤ A := by
    have hh (S : Finset Lattice) : ∑ z ∈ S, |f z| * latticeWeight σ z ≤ A :=
      by simpa only [mul_comm] using h S
    have hs := summable_of_sum_le (fun z => mul_nonneg (abs_nonneg _) (latticeWeight_pos σ z).le)
      hh
    exact ⟨hs,hs.tsum_le_of_sum_le hh⟩
  have hL o r := hsum _ _ (fun S => (hA o r S).1)
  have hQ o r := hsum _ _ (fun S => (hA o r S).2.1)
  have hR o r := hsum _ _ (fun S => (hA o r S).2.2)
  refine ⟨fun o r => (hL o r).1, fun o r => (hQ o r).1, fun o r => (hR o r).1, ?_,?_,?_⟩
  · intro o r
    refine (hL o r).2.trans ?_
    have h := latticeWeight_pow_le hσ r 1 (by norm_num)
    rw [pow_one] at h
    calc
      _ = K / g.side * euclNorm r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · intro o r
    refine (hQ o r).2.trans ?_
    rw [div_pow, show K * (euclNorm r^2 / (g.side : ℝ)^2) =
      K / (g.side : ℝ)^2 * euclNorm r^2 by ring]
    exact mul_le_mul_of_nonneg_left (latticeWeight_pow_le hσ r 2 (by norm_num)) (by positivity)
  · intro o r
    exact (hR o r).2.trans_eq (by ring)

theorem PredictionRows.array_sum {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {σ K : ℝ} (h : PredictionRows g P σ K) (o r : Lattice) :
    RowSummable (latticeWeight σ) (predArray g P o r) := by
  rw [prediction_split]
  exact rowSummable_add (fun y => (latticeWeight_pos σ y).le)
    (rowSummable_add (fun y => (latticeWeight_pos σ y).le) (h.linear_sum o r)
      (h.quadratic_sum o r)) (h.remainder_sum o r)

theorem PredictionRows.array_bound {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {σ K : ℝ} (h : PredictionRows g P σ K) (hside : 1 ≤ g.side) (hK : 0 ≤ K)
    (o r : Lattice) :
    rowNorm (latticeWeight σ) (predArray g P o r) ≤
      3*K / g.side * latticeWeight σ r := by
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hside
  have hc (j : ℕ) (hj : 1 ≤ j) : K / (g.side : ℝ)^j ≤ K / g.side := by
    apply div_le_div_of_nonneg_left hK (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ h1 hj
  rw [prediction_split]
  refine (rowNorm_add (fun y => (latticeWeight_pos σ y).le)
    (rowSummable_add (fun y => (latticeWeight_pos σ y).le) (h.linear_sum o r)
      (h.quadratic_sum o r)) (h.remainder_sum o r)).trans ?_
  have hL := h.linear_bound o r
  have hQ := (h.quadratic_bound o r).trans
    (mul_le_mul_of_nonneg_right (hc 2 (by norm_num)) (latticeWeight_pos _ _).le)
  have hR := (h.remainder_bound o r).trans
    (mul_le_mul_of_nonneg_right (hc 3 (by norm_num)) (latticeWeight_pos _ _).le)
  have hA := rowNorm_add (fun y => (latticeWeight_pos σ y).le) (h.linear_sum o r)
    (h.quadratic_sum o r)
  calc
    _ ≤ (K/g.side*latticeWeight σ r + K/g.side*latticeWeight σ r) +
      K/g.side*latticeWeight σ r := by linarith
    _ = _ := by ring

/-! ### Pointwise cancellations of the two Newton terms -/

theorem dot_sum (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {ι : Type} (S : Finset ι) (f g : ι → Lattice → ℝ)
    (hf : ∀ i ∈ S, RowSummable (fun y => ω (.out y)) (f i))
    (hg : ∀ i ∈ S, RowSummable (fun y => ω (.out y)) (g i)) :
    ∑ i ∈ S, dotSeries (f i) (g i) =
      gramSum fun p : Lattice × Lattice => (∑ i ∈ S, f i p.1 * g i p.2) •
        (letter (.out p.1) (.out p.2) : Gram Lattice Lattice) := by
  unfold dotSeries
  rw [gramSum_sum S _ (fun i hi => dot_family_summable ω hω (hf i hi) (hg i hi))]
  congr 1
  funext p
  rw [Finset.sum_smul]

theorem dot_sum_sym (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {ι : Type} (S : Finset ι) (f g : ι → Lattice → ℝ)
    (hf : ∀ i ∈ S, RowSummable (fun y => ω (.out y)) (f i))
    (hg : ∀ i ∈ S, RowSummable (fun y => ω (.out y)) (g i)) :
    ∑ i ∈ S, dotSeries (f i) (g i) = gramSum fun p : Lattice × Lattice =>
      (∑ i ∈ S, (f i p.1 * g i p.2 + g i p.1 * f i p.2)/2) •
        (letter (.out p.1) (.out p.2) : Gram Lattice Lattice) := by
  have he : ∑ i ∈ S, dotSeries (f i) (g i) = ∑ i ∈ S,
      gramSum (fun p : Lattice × Lattice =>
        ((f i p.1 * g i p.2 + g i p.1 * f i p.2)/2) •
          (letter (.out p.1) (.out p.2) : Gram Lattice Lattice)) :=
    Finset.sum_congr rfl fun i hi => dot_sym_expression ω hω (hf i hi) (hg i hi)
  rw [he, gramSum_sum S]
  · congr 1
    funext p
    rw [Finset.sum_smul]
  · intro i hi m
    have h1 := (dot_family_summable ω hω (hf i hi) (hg i hi) m).of_abs
    have h2 := (dot_family_summable ω hω (hg i hi) (hf i hi) m).of_abs
    refine ((h1.add h2).mul_left (1/2 : ℝ)).abs.congr fun p => ?_
    congr 1
    simp only [MvPowerSeries.coeff_smul]
    ring

theorem predLinear_as_part (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r z : Lattice) :
    predLinear g P o r z = linearPart (fun μ =>
      latticeDiff [μ] (fun x => P x (g.index o + z)) o -
        latticeDiff [μ,μ] (fun x => P x (g.index o + z)) o / 2) r := by
  simp [predLinear, linearPart, Fin.sum_univ_two]

theorem predQuadratic_as_part (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o r z : Lattice) :
    predQuadratic g P o r z =
      quadraticPart (latticeDiff [0,0] (fun x => P x (g.index o + z)) o / 2)
        (latticeDiff [1,1] (fun x => P x (g.index o + z)) o / 2)
        (latticeDiff [0,1] (fun x => P x (g.index o + z)) o) r := by
  simp [predQuadratic, quadraticPart, Fin.sum_univ_two]
  ring

def signedUnit (μ : Fin 2 × Bool) : Lattice :=
  if μ.2 then unitStep μ.1 else -unitStep μ.1

theorem signedUnit_norm (μ : Fin 2 × Bool) : euclNorm (signedUnit μ) = 1 := by
  rcases μ with ⟨μ,b⟩
  fin_cases μ <;> cases b <;> simp [signedUnit, euclNorm, unitStep]

theorem linear_dot_cancel {sym : Finset (Bool × Bool × Bool)}
    (hs : sym = turnCodes ∨ sym = Finset.univ) {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {σ K : ℝ} (h : PredictionRows g P σ K) (o r s : Lattice) :
    ((sym.card : ℝ)⁻¹) • (∑ γ ∈ sym,
      dotSeries (predLinear g P o (symMap γ r)) (predLinear g P o (symMap γ s))) =
      (((r 0 : ℝ) * s 0 + (r 1 : ℝ) * s 1) / 4) •
        ∑ i : Fin 2 × Bool, dotSeries (predLinear g P o (signedUnit i))
          (predLinear g P o (signedUnit i)) := by
  rw [dot_sum_sym (polyLegWeight σ) (polyLegWeight_pos σ) sym _ _
    (fun _ _ => h.linear_sum _ _) (fun _ _ => h.linear_sum _ _),
    dot_sum (polyLegWeight σ) (polyLegWeight_pos σ) Finset.univ _ _
    (fun _ _ => h.linear_sum _ _) (fun _ _ => h.linear_sum _ _),
    gramSum_smul, gramSum_smul]
  congr 1
  funext p
  rw [smul_smul, smul_smul]
  congr 1
  let A := fun μ => latticeDiff [μ] (fun x => P x (g.index o + p.1)) o -
    latticeDiff [μ,μ] (fun x => P x (g.index o + p.1)) o / 2
  let B := fun μ => latticeDiff [μ] (fun x => P x (g.index o + p.2)) o -
    latticeDiff [μ,μ] (fun x => P x (g.index o + p.2)) o / 2
  simp only [predLinear_as_part]
  change (sym.card : ℝ)⁻¹ * ∑ γ ∈ sym,
    (linearPart A (symMap γ r) * linearPart B (symMap γ s) +
      linearPart A (symMap γ s) * linearPart B (symMap γ r))/2 = _
  have hscalar := linear_cancel hs A B r s
  calc
    _ = (sym.card : ℝ)⁻¹ * ∑ γ ∈ sym,
        (linearPart A (symMap γ r) * linearPart B (symMap γ s) +
          linearPart B (symMap γ r) * linearPart A (symMap γ s))/2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro γ _
      ring
    _ = _ := by
      rw [hscalar, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signedUnit, Bool.false_eq_true, ite_false, ite_true]
      change _ / 4 = _ / 4 * ∑ i : Fin 2,
        (linearPart A (unitStep i) * linearPart B (unitStep i) +
          linearPart A (-unitStep i) * linearPart B (-unitStep i))
      ring

theorem mixed_dot_cancel {sym : Finset (Bool × Bool × Bool)}
    (hs : sym = turnCodes ∨ sym = Finset.univ) {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {σ K : ℝ} (h : PredictionRows g P σ K) (o r s : Lattice) :
    (∑ γ ∈ sym,
      dotSeries (predLinear g P o (symMap γ r)) (predQuadratic g P o (symMap γ s))) = 0 := by
  rw [dot_sum (polyLegWeight σ) (polyLegWeight_pos σ) sym _ _
    (fun _ _ => h.linear_sum _ _) (fun _ _ => h.quadratic_sum _ _)]
  simp only [predLinear_as_part, predQuadratic_as_part, mixed_cancel hs, zero_smul, gramSum_zero]

theorem mixed_unit_dot_cancel {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {σ K : ℝ} (h : PredictionRows g P σ K) (o : Lattice) :
    (∑ i : Fin 2 × Bool,
      dotSeries (predLinear g P o (signedUnit i)) (predQuadratic g P o (signedUnit i))) = 0 := by
  rw [dot_sum (polyLegWeight σ) (polyLegWeight_pos σ) Finset.univ _ _
    (fun _ _ => h.linear_sum _ _) (fun _ _ => h.quadratic_sum _ _)]
  have he (p : Lattice × Lattice) :
      (∑ i : Fin 2 × Bool, predLinear g P o (signedUnit i) p.1 *
        predQuadratic g P o (signedUnit i) p.2) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, signedUnit, Bool.false_eq_true, ite_false, ite_true]
    simp only [predLinear_as_part, predQuadratic_as_part, mixed_unit_cancel]
  simp only [he, zero_smul, gramSum_zero]

noncomputable def dotRemainder (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r s : Lattice) :
    Gram Lattice Lattice :=
  dotSeries (predQuadratic g P o r) (predQuadratic g P o s) +
    dotSeries (predArray g P o r) (predRemainder g P o s) +
    dotSeries (predRemainder g P o r) (predLinear g P o s + predQuadratic g P o s)

theorem dot_split {g : StepGrid} {P : Lattice → Lattice → ℝ} {σ K : ℝ}
    (h : PredictionRows g P σ K) (o r s : Lattice) :
    dotSeries (predArray g P o r) (predArray g P o s) =
      dotSeries (predLinear g P o r) (predLinear g P o s) +
      dotSeries (predLinear g P o r) (predQuadratic g P o s) +
      dotSeries (predQuadratic g P o r) (predLinear g P o s) +
      dotRemainder g P o r s := by
  let ω := polyLegWeight σ
  have hω := polyLegWeight_pos σ
  have hw : ∀ y, 0 ≤ latticeWeight σ y := fun y => (latticeWeight_pos σ y).le
  have hLQ t := rowSummable_add hw (h.linear_sum o t) (h.quadratic_sum o t)
  have h1 : dotSeries (predArray g P o r) (predArray g P o s) =
      dotSeries (predArray g P o r) (predLinear g P o s + predQuadratic g P o s) +
        dotSeries (predArray g P o r) (predRemainder g P o s) := by
    nth_rewrite 1 [prediction_split g P o s]
    exact dot_add_right ω hω (h.array_sum o r) (hLQ s) (h.remainder_sum o s)
  have h2 : dotSeries (predArray g P o r) (predLinear g P o s + predQuadratic g P o s) =
      dotSeries (predLinear g P o r + predQuadratic g P o r)
        (predLinear g P o s + predQuadratic g P o s) +
      dotSeries (predRemainder g P o r) (predLinear g P o s + predQuadratic g P o s) := by
    nth_rewrite 1 [prediction_split g P o r]
    exact dot_add_left ω hω (hLQ r) (h.remainder_sum o r) (hLQ s)
  rw [h1,h2, dot_add_right ω hω (hLQ r) (h.linear_sum o s) (h.quadratic_sum o s),
    dot_add_left ω hω (h.linear_sum o r) (h.quadratic_sum o r) (h.linear_sum o s),
    dot_add_left ω hω (h.linear_sum o r) (h.quadratic_sum o r) (h.quadratic_sum o s)]
  unfold dotRemainder
  abel

theorem norm_dotRemainder {g : StepGrid} {P : Lattice → Lattice → ℝ} {σ K : ℝ}
    (h : PredictionRows g P σ K) (hside : 1 ≤ g.side) (hK : 0 ≤ K) (o r s : Lattice) :
    (dotRemainder g P o r s).NormLe (polyLegWeight σ)
      (6*K^2 / (g.side : ℝ)^4 * (latticeWeight σ r * latticeWeight σ s)) := by
  let ω := polyLegWeight σ
  have hω := polyLegWeight_pos σ
  have hw : ∀ y, 0 ≤ latticeWeight σ y := fun y => (latticeWeight_pos σ y).le
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hside
  have hc : K / (g.side : ℝ)^2 ≤ K / g.side := by
    apply div_le_div_of_nonneg_left hK (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide)
  have hLQ : rowNorm (latticeWeight σ) (predLinear g P o s + predQuadratic g P o s) ≤
      2*K / g.side * latticeWeight σ s := by
    refine (rowNorm_add hw (h.linear_sum o s) (h.quadratic_sum o s)).trans ?_
    have hq := (h.quadratic_bound o s).trans
      (mul_le_mul_of_nonneg_right hc (hw s))
    have hl := h.linear_bound o s
    exact (add_le_add hl hq).trans_eq (by ring)
  have hA := norm_dot ω hω (h.quadratic_sum o r) (h.quadratic_sum o s)
  have hB := norm_dot ω hω (h.array_sum o r) (h.remainder_sum o s)
  have hC := norm_dot ω hω (h.remainder_sum o r)
    (rowSummable_add hw (h.linear_sum o s) (h.quadratic_sum o s))
  have ha' := mul_le_mul (h.quadratic_bound o r) (h.quadratic_bound o s)
    (rowNorm_nonneg hw) (mul_nonneg (by positivity) (hw r))
  have hb' := mul_le_mul (h.array_bound hside hK o r) (h.remainder_bound o s)
    (rowNorm_nonneg hw) (mul_nonneg (by positivity) (hw r))
  have hc' := mul_le_mul (h.remainder_bound o r) hLQ (rowNorm_nonneg hw)
    (mul_nonneg (by positivity) (hw r))
  refine norm_mono (norm_add (norm_add hA hB) hC) ?_
  refine (add_le_add (add_le_add ha' hb') hc').trans_eq ?_
  ring

noncomputable def quadraticDot (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (sym : Finset (Bool × Bool × Bool)) (o r s : Lattice) : Gram Lattice Lattice :=
  ((sym.card : ℝ)⁻¹) • (∑ γ ∈ sym,
    dotSeries (predArray g P o (symMap γ r)) (predArray g P o (symMap γ s))) -
  (((r 0 : ℝ) * s 0 + (r 1 : ℝ) * s 1)/4) •
    (∑ i : Fin 2 × Bool, dotSeries (predArray g P o (signedUnit i))
      (predArray g P o (signedUnit i)))

theorem quadraticDot_eq {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {sym : Finset (Bool × Bool × Bool)} (hs : sym = turnCodes ∨ sym = Finset.univ)
    {σ K : ℝ} (h : PredictionRows g P σ K) (o r s : Lattice) :
    quadraticDot g P sym o r s =
      ((sym.card : ℝ)⁻¹) • (∑ γ ∈ sym, dotRemainder g P o (symMap γ r) (symMap γ s)) -
      (((r 0 : ℝ) * s 0 + (r 1 : ℝ) * s 1)/4) •
        ∑ i : Fin 2 × Bool, dotRemainder g P o (signedUnit i) (signedUnit i) := by
  unfold quadraticDot
  simp only [dot_split h, Finset.sum_add_distrib]
  have hm : ∑ γ ∈ sym, dotSeries (predQuadratic g P o (symMap γ r))
      (predLinear g P o (symMap γ s)) = 0 := by
    simpa only [dot_comm (predLinear g P o _) (predQuadratic g P o _)] using
      mixed_dot_cancel hs h o s r
  have hu : ∑ i : Fin 2 × Bool, dotSeries (predQuadratic g P o (signedUnit i))
      (predLinear g P o (signedUnit i)) = 0 := by
    simpa only [dot_comm (predLinear g P o _) (predQuadratic g P o _)] using
      mixed_unit_dot_cancel h o
  rw [mixed_dot_cancel hs h o r s, hm, mixed_unit_dot_cancel h o, hu]
  simp only [add_zero, smul_add]
  rw [linear_dot_cancel hs h o r s]
  abel

theorem norm_average {ι : Type} {ω : Leg Lattice Lattice → ℝ} {B : ℝ}
    (hω : ∀ a, 0 ≤ ω a) (S : Finset ι) (hS : 0 < S.card)
    (F : ι → Gram Lattice Lattice) (hF : ∀ i ∈ S, (F i).NormLe ω B) :
    (((S.card : ℝ)⁻¹) • ∑ i ∈ S, F i).NormLe ω B := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS
  have h := norm_smul (norm_sum hω S hF) (S.card : ℝ)⁻¹
  rwa [abs_of_nonneg (inv_nonneg.mpr hc.le), Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h

private theorem weight_unit (σ : ℝ) (μ : Fin 2 × Bool) :
    latticeWeight σ (signedUnit μ) = polyWeight σ (1,0) := by
  rw [latticeWeight_formula, signedUnit_norm]
  unfold polyWeight
  have h : sqNorm ((1,0) : Site 0 0) = 1 := by
    change ((1 : ℤ) : ℝ)^2 + ((0 : ℤ) : ℝ)^2 = 1
    norm_num
  rw [h, Real.sqrt_one]

theorem norm_quadraticDot {g : StepGrid} {P : Lattice → Lattice → ℝ}
    {sym : Finset (Bool × Bool × Bool)} (hs : sym = turnCodes ∨ sym = Finset.univ)
    {σ K : ℝ} (h : PredictionRows g P σ K) (hside : 1 ≤ g.side) (hK : 0 ≤ K)
    (o r s : Lattice) :
    (quadraticDot g P sym o r s).NormLe (polyLegWeight σ)
      (6*K^2 / (g.side : ℝ)^4 * (latticeWeight σ r * latticeWeight σ s +
        |(r 0 : ℝ) * s 0 + (r 1 : ℝ) * s 1| * polyWeight σ (1,0)^2)) := by
  rw [quadraticDot_eq hs h]
  have hω := fun a => (polyLegWeight_pos σ a).le
  have hcard : 0 < sym.card := by
    have hh := sym_card_pos hs
    exact_mod_cast hh
  have hn := norm_average hω sym hcard _ fun γ _ => by
    simpa only [latticeWeight_sym] using norm_dotRemainder h hside hK o
      (symMap γ r) (symMap γ s)
  have hu := norm_sum hω (Finset.univ : Finset (Fin 2 × Bool))
    (fun i _ => by simpa only [weight_unit, pow_two] using
      norm_dotRemainder h hside hK o (signedUnit i) (signedUnit i))
  refine norm_mono (norm_sub hn (norm_smul hu _)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  ring_nf
  rfl

theorem toLattice_step_eq (i : Fin 2) : toLattice (step 0 0 i) = unitStep i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem toLattice_neg_step_eq (i : Fin 2) :
    toLattice (-step 0 0 i) = -unitStep i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem predictionDot_eq (I : FormalInput Lattice Lattice) (hf : I.fine = Periods.plane)
    (o : Lattice) (ho : I.grid.index o = 0) (r s : Site 0 0) :
    predictionDot I o r s =
      dotSeries (predArray I.grid I.ops.pred o (toLattice r))
        (predArray I.grid I.ops.pred o (toLattice s)) := by
  unfold predictionDot relativePred dotSeries predArray
  rw [hf, ho]
  simp only [zero_add]
  rfl

theorem predictionPoly_one_eq (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (o : Lattice) (ho : I.grid.index o = 0)
    (r : Fin 1 → Site 0 0 × Site 0 0) :
    predictionPoly I o r =
      quadraticDot I.grid I.ops.pred I.sym o (toLattice (r 0).1) (toLattice (r 0).2) := by
  unfold predictionPoly predictionSquare quadraticDot
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, ite_true, predictionDot_eq I hf o ho,
    ← symMap_toLattice, Fintype.sum_prod_type, Fintype.sum_bool, signedUnit,
    Bool.false_eq_true, ite_false, ite_true, toLattice_step_eq, toLattice_neg_step_eq,
    smul_smul]
  congr 1
  change (dispInner (r 0).1 (r 0).2 * (1/4 : ℝ)) • _ =
    (((toLattice (r 0).1 0 : ℝ) * toLattice (r 0).2 0 +
      (toLattice (r 0).1 1 : ℝ) * toLattice (r 0).2 1)/4) • _
  congr 1
  change (dispInner (r 0).1 (r 0).2) * (1/4 : ℝ) = dispInner (r 0).1 (r 0).2 / 4
  ring

theorem norm_predictionDot (I : FormalInput Lattice Lattice) (hf : I.fine = Periods.plane)
    {σ K : ℝ} (h : PredictionRows I.grid I.ops.pred σ K)
    (hside : 1 ≤ I.grid.side) (hK : 0 ≤ K)
    (o : Lattice) (ho : I.grid.index o = 0) (r s : Site 0 0) :
    (predictionDot I o r s).NormLe (polyLegWeight σ)
      ((3*K / I.grid.side)^2 * (polyWeight σ r * polyWeight σ s)) := by
  rw [predictionDot_eq I hf o ho]
  have hn := norm_dot (polyLegWeight σ) (polyLegWeight_pos σ)
    (h.array_sum o (toLattice r)) (h.array_sum o (toLattice s))
  refine norm_mono hn ?_
  have hr := h.array_bound hside hK o (toLattice r)
  have hs := h.array_bound hside hK o (toLattice s)
  refine (mul_le_mul hr hs (rowNorm_nonneg (fun y => (latticeWeight_pos σ y).le))
    (mul_nonneg (by positivity) (latticeWeight_pos σ _).le)).trans_eq ?_
  rw [latticeWeight_site, latticeWeight_site]
  ring

noncomputable def diagonalGain (g : StepGrid) (K : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then 6*K^2 / (g.side : ℝ)^4 else (3*K / g.side)^(2*h)

theorem norm_predictionPoly (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane)
    (hs : I.sym = turnCodes ∨ I.sym = Finset.univ) {σ K : ℝ}
    (h : PredictionRows I.grid I.ops.pred σ K) (hside : 1 ≤ I.grid.side) (hK : 0 ≤ K)
    (o : Lattice) (ho : I.grid.index o = 0) {j : ℕ}
    (r : Fin j → Site 0 0 × Site 0 0) :
    (predictionPoly I o r).NormLe (polyLegWeight σ)
      (diagonalGain I.grid K j * pairWeight σ r) := by
  by_cases hj : j = 1
  · subst j
    rw [predictionPoly_one_eq I hf o ho, diagonalGain, ite_eq_left rfl]
    have hn := norm_quadraticDot hs h hside hK o (toLattice (r 0).1) (toLattice (r 0).2)
    simpa [pairWeight, latticeWeight_site, show ((toLattice (r 0).1 0 : ℝ) *
        toLattice (r 0).2 0 + (toLattice (r 0).1 1 : ℝ) * toLattice (r 0).2 1) =
        dispInner (r 0).1 (r 0).2 from rfl] using hn
  · simp only [predictionPoly, diagonalGain, ite_eq_right hj, sub_zero, pairWeight, add_zero]
    have hcard : 0 < I.sym.card := by
      have hh := sym_card_pos hs
      exact_mod_cast hh
    apply norm_average (fun a => (polyLegWeight_pos σ a).le) I.sym hcard
    intro γ _
    have hprod := norm_prod (fun a => (polyLegWeight_pos σ a).le) Finset.univ
      (fun i _ => norm_predictionDot I hf h hside hK o ho
        (sqMap γ (r i).1) (sqMap γ (r i).2))
    refine norm_mono hprod (le_of_eq ?_)
    simp only [← latticeWeight_site σ (sqMap γ _), ← symMap_toLattice, latticeWeight_sym,
      latticeWeight_site, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]

theorem siteWeight_block (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg : I.grid.IsLawful) (o : Lattice) :
    I.siteWeight 0 o = if o ∈ I.grid.block then 1 else 0 := by
  simp [FormalInput.siteWeight, FormalInput.parent, hf, hc, Periods.blockOf,
    Periods.plane, ObsGrid.mem_block_iff_index hg]

theorem norm_predictionSlot (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hs : I.sym = turnCodes ∨ I.sym = Finset.univ) (hg : I.grid.IsLawful)
    {σ K t : ℝ} (h : PredictionRows I.grid I.ops.pred σ K) (hK : 0 ≤ K) (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ t a) :
    (predictionSlot I 0 p a).NormLe (polyLegWeight σ)
      (I.grid.block.card * (diagonalGain I.grid K p.2 * t)) := by
  let G := diagonalGain I.grid K p.2
  have hG : 0 ≤ G := by unfold G diagonalGain; split_ifs <;> positivity
  have hsum : Summable fun r => |a r| * pairWeight σ r :=
    summable_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _)) ha
  have hslot : ∀ o ∈ I.grid.block,
      (gramSum fun r => a r • predictionPoly I o r).NormLe (polyLegWeight σ) (G*t) := by
    intro o ho
    have ho' := (ObsGrid.mem_block_iff_index hg o).mp ho
    have hnorm r := norm_smul (norm_predictionPoly I hf hs h hg.side_pos hK o ho' r) (a r)
    have hnorm' r : (a r • predictionPoly I o r).NormLe (polyLegWeight σ)
        (G * (|a r| * pairWeight σ r)) := by
      exact norm_mono (hnorm r) (le_of_eq (by dsimp [G]; ring))
    exact norm_gramSum (polyLegWeight_pos σ) hnorm' (hsum.mul_left G) (by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hsum.tsum_le_of_sum_le ha) hG)
  unfold predictionSlot
  rw [gramSum_finset _ I.grid.block (fun o ho => by
    rw [siteWeight_block I hf hc hg, ite_eq_right ho, zero_smul])]
  refine norm_mono (norm_sum (fun a => (polyLegWeight_pos σ a).le) I.grid.block
    (B := fun _ => G*t) fun o ho => ?_) ?_
  · rw [siteWeight_block I hf hc hg, ite_eq_left ho, one_smul]
    exact hslot o ho
  · simp [G]

theorem predictionSlot_family (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hs : I.sym = turnCodes ∨ I.sym = Finset.univ) (hg : I.grid.IsLawful)
    {σ K t : ℝ} (hσ : 0 ≤ σ) (h : PredictionRows I.grid I.ops.pred σ K)
    (hK : 0 ≤ K) (p : ℕ × ℕ) (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ)
    (ha : FamilyLe σ t a) :
    FamilyLe σ ((1 + 2*polyWeight σ (1,0)^2) *
      (I.grid.block.card * (diagonalGain I.grid K p.2 * t)))
      (coefFamily p.2 (predictionSlot I 0 p a)) := by
  apply family_of_norm (by linarith [sq_nonneg (polyWeight σ (1,0))])
    (norm_predictionSlot I hf hc hs hg h hK p a ha)
  intro r
  rw [monomialWeight_pairs]
  simp only [polyLegWeight, latticeWeight_site]
  exact pairWeight_le_product hσ r

end SigmaModel.FormalContraction

