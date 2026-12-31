module

public import SigmaModel.Proofs.Step.FormalContraction.Jets
public import SigmaModel.Proofs.Step.FormalContraction.Wick

/-!
# Leading old-polynomial coefficient
L1970–L1972. Every relative spin starts at order one, so the leading homogeneous
coefficient is a product of the predicted differences, with the noise set to zero.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']

noncomputable def relFirst (I : FormalInput X X') (o : X) (r : Site 0 0)
    (a : Leg X X') : Gram X X' :=
  spinFirst I (o + I.fine.proj (toLattice r)) a - spinFirst I o a

noncomputable def relativePred (I : FormalInput X X') (o : X) (r : Site 0 0)
    (Y : X') : ℝ :=
  I.ops.pred (o + I.fine.proj (toLattice r)) Y - I.ops.pred o Y

noncomputable def leadingDot (I : FormalInput X X') (o : X) (r s : Site 0 0) : Gram X X' :=
  gramSum fun p : Leg X X' × Leg X X' =>
    relFirst I o r p.1 * relFirst I o s p.2 * letter p.1 p.2

noncomputable def predictionDot (I : FormalInput X X') (o : X) (r s : Site 0 0) : Gram X X' :=
  gramSum fun p : X' × X' =>
    (relativePred I o r p.1 * relativePred I o s p.2) •
      letter (.out p.1) (.out p.2)

private theorem spinFirst_degree (I : FormalInput X X') (x : X) (a : Leg X X') :
    DegreeLe (spinFirst I x a) (1 - legCount a) := by
  cases a with
  | pole =>
    simp [spinFirst, outerCoeff, projectedNoise, legCount]
    have h := degree_letter (.pole : Leg X X') (.noise x)
    simpa [legCount, neg_one_smul] using degree_smul h (-1)
  | out Y => simpa [spinFirst, outerCoeff, projectedNoise, legCount] using
      degree_const (X := X) (X' := X') (I.ops.pred x Y)
  | noise y =>
    by_cases h : y = x
    · simp [spinFirst, outerCoeff, projectedNoise, legCount, h]
      exact degree_const 1
    · simp [spinFirst, outerCoeff, projectedNoise, legCount, h]
      exact degree_zero 0

theorem relFirst_degree (I : FormalInput X X') (o : X) (r : Site 0 0) (a : Leg X X') :
    DegreeLe (relFirst I o r a) (1 - legCount a) :=
  degree_sub (spinFirst_degree I _ a) (spinFirst_degree I _ a)

theorem leadingDot_degree (I : FormalInput X X') (o : X) (r s : Site 0 0) :
    DegreeLe (leadingDot I o r s) 2 := by
  apply degree_gramSum
  rintro ⟨a,b⟩
  have h := degree_mul (degree_mul (relFirst_degree I o r a) (relFirst_degree I o s b))
    (degree_letter a b)
  have ha : legCount a ≤ 1 := by cases a <;> simp [legCount]
  have hb : legCount b ≤ 1 := by cases b <;> simp [legCount]
  exact degree_mono h (by omega)

private theorem outerPart_relFirst_out (I : FormalInput X X') (o : X) (r : Site 0 0)
    (Y : X') :
    outerPart (relFirst I o r (.out Y)) = MvPowerSeries.C (relativePred I o r Y) := by
  simp [relFirst, spinFirst, outerCoeff, projectedNoise, outerPart_const, relativePred, map_sub]

private theorem outerPart_relFirst_pole (I : FormalInput X X') (o : X) (r : Site 0 0) :
    outerPart (relFirst I o r .pole) = 0 := by
  simp [relFirst, spinFirst, outerCoeff, projectedNoise, outerPart_letter, IsOuter]

theorem leadingDot_outer (I : FormalInput X X') (o : X) (r s : Site 0 0) :
    outerPart (leadingDot I o r s) = predictionDot I o r s := by
  unfold leadingDot predictionDot
  rw [outerPart_gramSum]
  simp only [map_mul]
  have e (p : X' × X') :
      outerPart (relFirst I o r (.out p.1)) * outerPart (relFirst I o s (.out p.2)) *
        outerPart (letter (.out p.1) (.out p.2)) =
        (relativePred I o r p.1 * relativePred I o s p.2) •
          (letter (.out p.1) (.out p.2) : Gram X X') := by
    rw [outerPart_relFirst_out, outerPart_relFirst_out, outerPart_letter,
      ite_eq_left (by simp [IsOuter]), ← map_mul, Algebra.smul_def]
    rfl
  ext m
  let f : Leg X X' × Leg X X' → ℝ := fun p =>
    MvPowerSeries.coeff m (outerPart (relFirst I o r p.1) *
      outerPart (relFirst I o s p.2) * outerPart (letter p.1 p.2))
  let j : X' × X' → Leg X X' × Leg X X' := fun p => (.out p.1,.out p.2)
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases h1
    cases h2
    rfl
  have hf : Function.support f ⊆ Set.range j := by
    rintro ⟨a,b⟩ hp
    change f (a,b) ≠ 0 at hp
    cases a <;> cases b <;> first
      | exact ⟨(_, _), rfl⟩
      | exfalso; apply hp; simp [f, outerPart_relFirst_pole, outerPart_letter, IsOuter]
  change (∑' p, f p) = _
  rw [← hj.tsum_eq hf]
  exact tsum_congr fun p => congrArg (MvPowerSeries.coeff m) (e p)

omit [AddCommGroup X] [AddCommGroup X'] in
theorem coeff_two_mul_of_zero (F G : Formal X X')
    (hF : PowerSeries.coeff 0 F = 0) (hG : PowerSeries.coeff 0 G = 0) :
    PowerSeries.coeff 2 (F * G) = PowerSeries.coeff 1 F * PowerSeries.coeff 1 G := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
  simp [hF, hG]

omit [AddCommGroup X] [AddCommGroup X'] in
theorem dot_coeff_two (U V : FormalVec X X')
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = 0)
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = 0) :
    PowerSeries.coeff 2 (formalDot U V) =
      gramSum fun p : Leg X X' × Leg X X' =>
        PowerSeries.coeff 1 (U p.1) * PowerSeries.coeff 1 (V p.2) * letter p.1 p.2 := by
  simp only [formalDot, coeff_formalSum, PowerSeries.coeff_mul_C, coeff_two_mul_of_zero,
    hU, hV]

theorem relative_dot_jet (I : FormalInput X X')
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (o : X) (r s : Site 0 0) :
    let F := formalDot (I.relative o r) (I.relative o s)
    PowerSeries.coeff 0 F = 0 ∧ PowerSeries.coeff 1 F = 0 ∧
      PowerSeries.coeff 2 F = leadingDot I o r s := by
  have hr a := relative_jet I hSpin0 hSpin1 o r a
  have hs a := relative_jet I hSpin0 hSpin1 o s a
  refine ⟨dot_zero_right (fun a => (hs a).1),
    dot_one_zero _ _ (fun a => (hr a).1) (fun a => (hs a).1), ?_⟩
  rw [dot_coeff_two _ _ (fun a => (hr a).1) (fun a => (hs a).1)]
  simp only [(hr _).2, (hs _).2, leadingDot, relFirst]

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem prod_jet {h : ℕ} (F : Fin h → Formal X X')
    (hF0 : ∀ i, PowerSeries.coeff 0 (F i) = 0)
    (hF1 : ∀ i, PowerSeries.coeff 1 (F i) = 0) :
    (∀ j < 2*h, PowerSeries.coeff j (∏ i,F i) = 0) ∧
      PowerSeries.coeff (2*h) (∏ i,F i) = ∏ i, PowerSeries.coeff 2 (F i) := by
  have hd (i : Fin h) : (formalG : Formal X X')^2 ∣ F i := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    interval_cases j
    · exact hF0 i
    · exact hF1 i
  choose G hG using hd
  have hprod : (∏ i,F i) = (formalG : Formal X X')^(2*h) * ∏ i,G i := by
    simp only [hG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_mul]
  constructor
  · intro j hj
    rw [hprod, formalG, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  · rw [hprod, formalG, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hcoeff (i : Fin h) : PowerSeries.coeff 2 (F i) = PowerSeries.coeff 0 (G i) := by
      rw [hG i, formalG]
      exact PowerSeries.coeff_X_pow_mul (G i) 2 0
    simp only [hcoeff, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]

noncomputable def leadingSquare (I : FormalInput X X') (o : X) : Gram X X' :=
  (1 / 4 : ℝ) • ∑ i : Fin 2, (leadingDot I o (step 0 0 i) (step 0 0 i) +
    leadingDot I o (-step 0 0 i) (-step 0 0 i))

noncomputable def leadingPoly (I : FormalInput X X') (o : X) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : Gram X X' :=
  ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
      leadingDot I o (sqMap γ (r i).1) (sqMap γ (r i).2)) -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • leadingSquare I o else 0

theorem square_jet (I : FormalInput X X')
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (o : X) :
    PowerSeries.coeff 0 (I.square o) = 0 ∧ PowerSeries.coeff 1 (I.square o) = 0 ∧
      PowerSeries.coeff 2 (I.square o) = leadingSquare I o := by
  have h (r s : Site 0 0) := relative_dot_jet I hSpin0 hSpin1 o r s
  unfold FormalInput.square leadingSquare
  simp only [PowerSeries.coeff_smul, map_sum, map_add, (h _ _).1, (h _ _).2.1,
    (h _ _).2.2, add_zero, Finset.sum_const_zero, smul_zero, and_self]

theorem polyAt_jet (I : FormalInput X X')
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    (∀ j < 2*h, PowerSeries.coeff j (I.polyAt o r) = 0) ∧
      PowerSeries.coeff (2*h) (I.polyAt o r) = leadingPoly I o r := by
  have hd (r s : Site 0 0) := relative_dot_jet I hSpin0 hSpin1 o r s
  have hp (γ : Bool × Bool × Bool) := prod_jet
    (fun i => formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2)))
    (fun i => (hd _ _).1) (fun i => (hd _ _).2.1)
  have hs := square_jet I hSpin0 hSpin1 o
  constructor
  · intro j hj
    unfold FormalInput.polyAt
    simp only [map_sub, PowerSeries.coeff_smul, map_sum, (hp _).1 j hj,
      Finset.sum_const_zero, smul_zero, zero_sub, neg_eq_zero]
    split_ifs with he
    · subst h
      interval_cases j <;> simp [hs.1, hs.2.1]
    · exact map_zero _
  · unfold FormalInput.polyAt leadingPoly
    simp only [map_sub, PowerSeries.coeff_smul, map_sum, (hp _).2, (hd _ _).2.2]
    congr 1
    split_ifs with he
    · subst h
      simp [hs.2.2]
    · exact map_zero _

theorem leadingPoly_degree (I : FormalInput X X') (o : X) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    DegreeLe (leadingPoly I o r) (2*h) := by
  unfold leadingPoly
  apply degree_sub
  · apply degree_smul
    apply degree_sum
    intro γ _
    have hG := degree_prod (d := fun _ : Fin h => 2) Finset.univ
      (fun i _ => leadingDot_degree I o (sqMap γ (r i).1) (sqMap γ (r i).2))
    simpa [mul_comm] using hG
  · split_ifs with he
    · subst h
      apply degree_smul
      unfold leadingSquare
      apply degree_smul
      apply degree_sum
      intro i _
      exact degree_add (leadingDot_degree I o (step 0 0 i) (step 0 0 i))
        (leadingDot_degree I o (-step 0 0 i) (-step 0 0 i))
    · exact degree_zero _

noncomputable def predictionSquare (I : FormalInput X X') (o : X) : Gram X X' :=
  (1 / 4 : ℝ) • ∑ i : Fin 2, (predictionDot I o (step 0 0 i) (step 0 0 i) +
    predictionDot I o (-step 0 0 i) (-step 0 0 i))

noncomputable def predictionPoly (I : FormalInput X X') (o : X) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : Gram X X' :=
  ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
      predictionDot I o (sqMap γ (r i).1) (sqMap γ (r i).2)) -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • predictionSquare I o else 0

theorem leadingPoly_outer (I : FormalInput X X') (o : X) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    outerPart (leadingPoly I o r) = predictionPoly I o r := by
  unfold leadingPoly predictionPoly
  simp only [map_sub, map_sum, map_prod, outerPart_smul, leadingDot_outer]
  congr 1
  split_ifs
  · simp [leadingSquare, predictionSquare, outerPart_smul, leadingDot_outer]
  · exact map_zero _

end SigmaModel.FormalContraction
