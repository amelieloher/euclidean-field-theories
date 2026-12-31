module

public import SigmaModel.Proofs.Step.Taylor.PolyRestore
public import SigmaModel.Proofs.Step.Taylor.OriginJets
public import SigmaModel.Proofs.Step.Taylor.Prefactors

/-! Sixth-order strength changes and truncated polynomial families in ModelTaylor (L2081–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical Tools LowExpansionAux StepEvaluation

@[expose] noncomputable def polyRead {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (p : ℕ × ℕ) (V : Config Lattice n) : ℝ :=
  (polySeries R.sym (R.poly p.1 p.2)).eval (originLegs X Y V)

/-- The polynomial part of the two matched formal orders. -/
@[expose] noncomputable def matchedPoly {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (α : ℝ) (V : Config Lattice n) : ℝ :=
  X.eps ^ 2 * (polyRead R X Y (1, 1) V + polyRead R X Y (1, 2) V) +
    X.eps ^ 4 * (polyRead R X Y (2, 1) V + polyRead R X Y (2, 2) V +
      α * polyRead R X Y (1, 2) V + polyRead R X Y (2, 3) V)

private noncomputable def droppedRead {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (p : ℕ × ℕ) (V : Config Lattice n) : ℝ :=
  (polySeries R.sym (fun r => @ite ℝ (¬ R.graph Y r ⊆
      Periods.plane.bondsIn (Periods.plane.ball R.M Y)) (Classical.propDecidable _)
        (R.poly p.1 p.2 r) 0)).eval
    (originLegs X Y V)

private theorem eps_sq_inv (X : StepData) (hb : 0 < X.b) :
    X.eps ^ 2 = X.b⁻¹ := by
  unfold StepData.eps
  rw [inv_pow, Real.sq_sqrt hb.le]

private theorem prefactor_sizes (X : StepData) {a z K : ℝ} (hb : 1 ≤ X.b) (hK : 0 ≤ K)
    (ha : |a| ≤ K) (hz : |z| ≤ K) (hlarge : 4 * K ≤ X.b) :
    let Δ := a + z / X.b
    let b₁ := X.b + Δ
    |z / X.b * X.eps ^ 4| ≤ K * X.eps ^ 6 ∧
      |(b₁⁻¹ - X.b⁻¹) * X.eps ^ 2| ≤ 4 * K * X.eps ^ 6 ∧
      |Δ * X.eps ^ 6| ≤ 2 * K * X.eps ^ 6 ∧
      (∀ p ∈ polyOrders, |b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)| ≤ 2) := by
  obtain ⟨hB, hz', hΔ, hInv⟩ := prefactor_bounds hb hK ha hz hlarge
  dsimp only at hB hz' hΔ hInv ⊢
  have hb' := zero_lt_one.trans_le hb
  have hg : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hg₂ := eps_sq_inv X hb'
  have hg₁ : X.eps ≤ 1 := by
    have hh := inv_le_one_of_one_le₀ hb
    nlinarith [hg₂]
  have hg₆ : 0 ≤ X.eps ^ 6 := pow_nonneg hg _
  have hE : X.eps ^ 2 * X.b = 1 := by rw [hg₂, inv_mul_cancel₀ hb'.ne']
  have hB₁ : X.b + (a + z / X.b) ≤ 2 * X.b := by linarith [(abs_le.mp hΔ).2]
  have hB₂ : X.b / 2 ≤ X.b + (a + z / X.b) := by linarith [(abs_le.mp hΔ).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
    calc
      _ ≤ (K / X.b) * X.eps ^ 4 := mul_le_mul_of_nonneg_right hz' (by positivity)
      _ = _ := by rw [div_eq_mul_inv, ← hg₂]; ring
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
    calc
      _ ≤ (4 * K / X.b ^ 2) * X.eps ^ 2 := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow, ← hg₂]; ring
  · rw [abs_mul, abs_of_nonneg hg₆]
    exact mul_le_mul_of_nonneg_right hΔ hg₆
  · intro p hp
    have hBmul : (X.b + (a + z / X.b)) * X.eps ^ 2 ≤ 2 := by
      calc
        _ ≤ (2 * X.b) * X.eps ^ 2 := mul_le_mul_of_nonneg_right hB₁ (by positivity)
        _ = 2 := by rw [mul_assoc, mul_comm X.b, hE, mul_one]
    have hBinv : (X.b + (a + z / X.b))⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ hB).mpr
      linarith
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [abs_mul, abs_of_nonneg hg, abs_of_pos hB, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    · calc
        _ = ((X.b + (a + z / X.b)) * X.eps ^ 2) * X.eps ^ 2 := by ring
        _ ≤ 2 * 1 := mul_le_mul hBmul (by simpa using pow_le_pow_left₀ hg hg₁ 2)
          (by positivity) (by norm_num)
        _ = _ := by ring
    · nlinarith [pow_le_pow_left₀ hg hg₁ 2]
    · calc
        _ = ((X.b + (a + z / X.b)) * X.eps ^ 2) * X.eps ^ 4 := by ring
        _ ≤ 2 * 1 := mul_le_mul hBmul (by simpa using pow_le_pow_left₀ hg hg₁ 4)
          (by positivity) (by norm_num)
        _ = _ := by ring
    · nlinarith [pow_le_pow_left₀ hg hg₁ 4]
    · have hg₂₁ : X.eps ^ 2 ≤ 1 := by rw [hg₂]; exact inv_le_one_of_one_le₀ hb
      exact (mul_le_mul hBinv hg₂₁ (by positivity) (by norm_num)).trans_eq (mul_one 2)

private theorem poly_order_bounds (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 1 ≤ p.2 ∧ p.2 ≤ 3 := by
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide


private theorem read_jet_bounds (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
      (V : Config Lattice n) (u B A σ K : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → 1 ≤ A → X.eps⁻¹ * B ≤ A →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      0 ≤ σ → 8 ≤ (R.M : ℝ) → InBox (fun _ => σ) (fun _ => K) R.poly →
      ∀ p ∈ polyOrders,
        JetAt 8 u (polyRead R X Y p) V (D * (3 * K) * A ^ 12) ∧
        JetAt 8 u (droppedRead R X Y p) V
          (D * (3 * Real.exp (-σ * ((R.M : ℝ) / 8)) * K) * A ^ 12) := by
  obtain ⟨D, hD, hjet⟩ := origin_eval_jet n 3
  refine ⟨D, hD, ?_⟩
  intro R X Y V u B A σ K hu hu₁ huB hA hscale hch hσ hM hcoef p hp
  have hd := poly_order_bounds p hp
  have hdeg (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) :
      LetterDegree 3 (polySeries R.sym a) :=
    (polySeries_degree hd.1 _ _).mono hd.2
  refine ⟨?_, ?_⟩
  · exact hjet X Y V u B A hu hu₁ huB hA hscale hch _ (3 * K)
      (hdeg _) (polySeries_norm hσ _ _ (hcoef p hp))
  · let drop (r : Fin p.2 → Site 0 0 × Site 0 0) :=
      ¬ R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
    let a := fun r => @ite ℝ (drop r) (Classical.propDecidable _) (R.poly p.1 p.2 r) 0
    have hNorm := polySeries_tail_norm hσ R.sym (R.poly p.1 p.2) (hcoef p hp) drop
      (t := (R.M : ℝ) / 8) (fun r hr => graph_outside_length R Y r R.M hM hr)
    exact hjet X Y V u B A hu hu₁ huB hA hscale hch (polySeries R.sym a)
      (3 * Real.exp (-σ * ((R.M : ℝ) / 8)) * K) (hdeg a) hNorm

private theorem gathered_poly_partition {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (v : Config Lattice n) (b₁ : ℝ)
    (hMR : R.M = X.M') (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (hg : 0 < X.eps) {σ K : ℝ} (hσ : 0 ≤ σ)
    (hcoef : InBox (fun _ => σ) (fun _ => K) R.poly) :
    let c (p : ℕ × ℕ) := b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)
    (R.polyRaw b₁).gather Periods.plane R.M Y
      (Periods.plane.ball R.M Y) (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) v =
        (∑ p ∈ polyOrders, c p * polyRead R X Y p v) -
          ∑ p ∈ polyOrders, c p * droppedRead R X Y p v := by
  let c (p : ℕ × ℕ) := b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)
  dsimp only
  rw [gathered_poly_eval R X b₁ Y v hMR hs hg hσ hcoef, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  let keep (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
  let a₁ := fun r => @ite ℝ (keep r) (Classical.propDecidable _) (R.poly p.1 p.2 r) 0
  let a₂ := fun r => @ite ℝ (¬ keep r) (Classical.propDecidable _) (R.poly p.1 p.2 r) 0
  have hkeep : retainedFamily R Y (R.poly p.1 p.2) = a₁ := by
    funext r
    by_cases hr : R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y) <;>
      simp [a₁, keep, retainedFamily, hr]
  have h₁ := (polySeries_eval_sum R.sym a₁ hσ (family_restrict (hcoef p hp) keep)
    (le_max_left 1 X.eps⁻¹) _ (originLegs_bounded X Y v hg)).1
  have h₂ := (polySeries_eval_sum R.sym a₂ hσ (family_restrict (hcoef p hp) (fun r => ¬ keep r))
    (le_max_left 1 X.eps⁻¹) _ (originLegs_bounded X Y v hg)).1
  have he : polyRead R X Y p v =
      (polySeries R.sym a₁).eval (originLegs X Y v) +
        (polySeries R.sym a₂).eval (originLegs X Y v) := by
    unfold polyRead
    rw [polySeries_partition hσ R.sym _ (hcoef p hp) keep]
    convert (hasEval_add h₁ h₂).2 using 2
    congr 1
    apply congrArg (polySeries R.sym)
    funext r
    by_cases hr : keep r <;> simp [a₂, hr]
  rw [he, hkeep]
  change _ = c p * (_ + _) - c p * (polySeries R.sym a₂).eval (originLegs X Y v)
  dsimp [c]
  ring

private theorem polynomial_prefactor_difference {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (Y : Lattice) (v : Config Lattice n) (α ζ : ℝ) (hb' : 0 < X.b) :
    let b₁ := X.b + (α + ζ / X.b)
    let c (p : ℕ × ℕ) := b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)
    (∑ p ∈ polyOrders, c p * polyRead R X Y p v) - matchedPoly R X Y α v =
      (ζ / X.b * X.eps ^ 4) * polyRead R X Y (1, 2) v +
      ((b₁⁻¹ - X.b⁻¹) * X.eps ^ 2) * polyRead R X Y (2, 1) v +
      ((α + ζ / X.b) * X.eps ^ 6) * polyRead R X Y (2, 3) v := by
  let b₁ := X.b + (α + ζ / X.b)
  let c (p : ℕ × ℕ) := b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)
  have hE : X.b * X.eps ^ 2 = 1 := by rw [eps_sq_inv X hb', mul_inv_cancel₀ hb'.ne']
  have hg4 : X.b * X.eps ^ 4 = X.eps ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, ← mul_assoc, hE, one_mul]
  have hg6 : X.b * X.eps ^ 6 = X.eps ^ 4 := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add, ← mul_assoc, hE, one_mul]
  have hx₁ : (X.b + α) * X.eps ^ 4 = X.eps ^ 2 + α * X.eps ^ 4 := by
    rw [add_mul, hg4]
  have hx₂ : X.b⁻¹ * X.eps ^ 2 = X.eps ^ 4 := by rw [← eps_sq_inv X hb']; ring
  have h := poly_prefactor_identity X.b α ζ
    (X.eps ^ 2 * polyRead R X Y (1, 1) v) (X.eps ^ 4 * polyRead R X Y (1, 2) v)
    (X.eps ^ 2 * polyRead R X Y (2, 1) v) (X.eps ^ 4 * polyRead R X Y (2, 2) v)
    (X.eps ^ 6 * polyRead R X Y (2, 3) v)
  let P := fun p => polyRead R X Y p v
  have hfull : (∑ p ∈ polyOrders, c p * P p) =
      X.eps ^ 2 * P (1, 1) + b₁ * (X.eps ^ 4 * P (1, 2)) +
      b₁⁻¹ * (X.eps ^ 2 * P (2, 1)) + X.eps ^ 4 * P (2, 2) +
      b₁ * (X.eps ^ 6 * P (2, 3)) := by
    norm_num [polyOrders, c]
    ring
  have hlead : matchedPoly R X Y α v =
      X.eps ^ 2 * P (1, 1) + (X.b + α) * (X.eps ^ 4 * P (1, 2)) +
      X.b⁻¹ * (X.eps ^ 2 * P (2, 1)) + X.eps ^ 4 * P (2, 2) +
      X.b * (X.eps ^ 6 * P (2, 3)) := by
    unfold matchedPoly
    rw [← mul_assoc (X.b + α), hx₁, ← mul_assoc X.b⁻¹, hx₂,
      ← mul_assoc X.b, hg6]
    dsimp [P]
    ring
  change (∑ p ∈ polyOrders, c p * P p) - matchedPoly R X Y α v = _
  rw [hfull, hlead]
  dsimp only [P, b₁] at *
  convert h using 1
  ring

/-- The gathered polynomial agrees with the matched formal polynomial up to the
sixth-order prefactor error and the exponentially small tail. -/
theorem poly_error_jets (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
      (V : Config Lattice n) (u B A σ K α ζ : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → 1 ≤ A → X.eps⁻¹ * B ≤ A →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      1 ≤ X.b → 1 ≤ K → 4 * K ≤ X.b → |α| ≤ K → |ζ| ≤ K →
      0 ≤ σ → 8 ≤ (R.M : ℝ) → R.M = X.M' →
      (R.sym = Finset.univ ∨ R.sym = turnCodes) →
      InBox (fun _ => σ) (fun _ => K) R.poly →
      JetAt 8 u (fun v => matchedPoly R X Y α v -
        (R.polyRaw (X.b + (α + ζ / X.b))).gather Periods.plane R.M Y
          (Periods.plane.ball R.M Y) (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) v) V
        (C * (K ^ 2 * X.eps ^ 6 + K * Real.exp (-σ * ((R.M : ℝ) / 8))) * A ^ 12) := by
  obtain ⟨D, hD, hjet⟩ := read_jet_bounds n
  let C := 30 * D
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro R X Y V u B A σ K α ζ hu hu₁ huB hA hscale hch hb hK hlarge hα hζ hσ hM hMR hs hcoef
  let b₁ := X.b + (α + ζ / X.b)
  let c (p : ℕ × ℕ) := b₁ ^ ((p.2 : ℤ) - p.1) * X.eps ^ (2 * p.2)
  have hK₀ : 0 ≤ K := by linarith
  have hb' := zero_lt_one.trans_le hb
  have hg : 0 < X.eps := by unfold StepData.eps; positivity
  let T := Real.exp (-σ * ((R.M : ℝ) / 8))
  have hJ := hjet R X Y V u B A σ K hu hu₁ huB hA hscale hch hσ hM hcoef
  have hP (p : ℕ × ℕ) (hp : p ∈ polyOrders) := (hJ p hp).1
  have hTail (p : ℕ × ℕ) (hp : p ∈ polyOrders) := (hJ p hp).2
  obtain ⟨hz, hi, hΔ, hc⟩ := prefactor_sizes X hb hK₀ hα hζ hlarge
  let q₁ := ζ / X.b * X.eps ^ 4
  let q₂ := (b₁⁻¹ - X.b⁻¹) * X.eps ^ 2
  let q₃ := (α + ζ / X.b) * X.eps ^ 6
  let E := fun v => q₁ * polyRead R X Y (1, 2) v +
    q₂ * polyRead R X Y (2, 1) v + q₃ * polyRead R X Y (2, 3) v
  have hEjet : JetAt 8 u E V (21 * D * K ^ 2 * X.eps ^ 6 * A ^ 12) := by
    apply jetAt_mono (jetAt_add (jetAt_add (jetAt_smul (hP (1, 2) (by decide)) q₁)
      (jetAt_smul (hP (2, 1) (by decide)) q₂)) (jetAt_smul (hP (2, 3) (by decide)) q₃))
    calc
      _ ≤ (K * X.eps ^ 6) * (D * (3 * K) * A ^ 12) +
          (4 * K * X.eps ^ 6) * (D * (3 * K) * A ^ 12) +
          (2 * K * X.eps ^ 6) * (D * (3 * K) * A ^ 12) := by gcongr
      _ = _ := by ring
  have hCsum : ∑ p ∈ polyOrders, |c p| ≤ 10 := by
    calc
      _ ≤ ∑ _ ∈ polyOrders, (2 : ℝ) := Finset.sum_le_sum fun p hp => hc p hp
      _ = _ := by norm_num [polyOrders]
  have hTjet := jetAt_weighted_sum polyOrders c (droppedRead R X Y) (by positivity :
    0 ≤ D * (3 * T * K) * A ^ 12) hCsum (fun p hp _ => hTail p hp)
  have hEq (v : Config Lattice n) :=
    gathered_poly_partition R X Y v b₁ hMR hs hg hσ hcoef
  have hFull (v : Config Lattice n) :
      (∑ p ∈ polyOrders, c p * polyRead R X Y p v) - matchedPoly R X Y α v = E v :=
    polynomial_prefactor_difference R X Y v α ζ hb'
  have he : (fun v => matchedPoly R X Y α v -
      (R.polyRaw b₁).gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
        (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) v) =
      fun v => -E v + ∑ p ∈ polyOrders, c p * droppedRead R X Y p v := by
    funext v
    rw [hEq v]
    linarith [hFull v]
  rw [he]
  have hj := jetAt_add (jetAt_smul hEjet (-1)) hTjet
  simp only [abs_neg, abs_one, one_mul, smul_eq_mul, neg_mul] at hj
  apply jetAt_mono hj
  dsimp [C, T]
  have hpos : 0 ≤ D * K ^ 2 * X.eps ^ 6 * A ^ 12 := by positivity
  nlinarith only [hpos]

end SigmaModel.ModelTaylorAux




