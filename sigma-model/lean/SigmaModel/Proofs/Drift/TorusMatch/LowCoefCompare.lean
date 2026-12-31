module

public import SigmaModel.Proofs.Drift.TorusMatch.WindowMatch
import SigmaModel.Proofs.Step.WindowRetained.WickWindow
import SigmaModel.Proofs.Step.WindowPolynomial.Polynomial
import SigmaModel.Proofs.Tools.GramNorm.Evaluation
import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-!
# Removing the matched retained windows, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient
open FormalBoundsEstimates StepEvaluation LowExpansionAux

private theorem polynomial_hasEval {X Y : Type} {n : ℕ}
    (p : MvPolynomial (Sym2 (Leg X Y)) ℝ) (φ : Leg X Y → Amb n) :
    Gram.HasEval (p : Gram X Y) φ := by
  unfold Gram.HasEval
  apply summable_of_ne_finset_zero (s := p.support)
  intro m hm
  have hz := MvPolynomial.notMem_support_iff.mp hm
  simp [Gram.evalSummand, MvPolynomial.coeff_coe, hz]

private theorem moment_hasEval {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (I : FormalInput X Y) (W : Finset (Leg X Y)) (S : Finset Y)
    (y : Y) (j : ℕ) (hj : j ≤ 5) {n : ℕ} (φ : Leg X Y → Amb n) :
    (I.windowMoment W S y j).HasEval φ := by
  have hp (o : Y) (k : ℕ) : ∃ p : MvPolynomial (Sym2 (Leg X Y)) ℝ,
      k ≤ j → (p : Gram X Y) = (I.term k o).inWindow W := by
    by_cases hk : k ≤ j
    · obtain ⟨p,hp⟩ := FormalWindowPolynomial.proof X Y I o k W (hk.trans hj)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose p hp using hp
  rw [WindowRetained.windowMoment_polynomial I W S y j p (fun o k hk => hp o k hk)]
  exact polynomial_hasEval _ φ

/-- The connected tail estimate bounds the change in evaluation for any
unit-budget leg field. -/
theorem moment_eval_error {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {I : FormalInput X Y} {d : ℕ} {q c B N : ℝ}
    (h : WindowTail.TailBounds I d q c B N) {y : Y} {R : ℝ}
    {W : Finset (Leg X Y)} {S : Finset Y} (hw : WindowTail.WindowBuffer I y R W S)
    {j : ℕ} (hj : j ≤ 5) {n : ℕ} (φ : Leg X Y → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ 1) :
    let s := min (q/8) (c/4)
    |(I.windowMoment W S y j).eval φ - (I.lowCoef j y).eval φ| ≤
      (wickConstant I.n d B * N + 6 * WindowTail.connectedConstant I.n d d B * N^2 *
        DriftHighPrediction.latticeExpSum s) * Real.exp (-s*R) := by
  dsimp only
  have ht := WindowTail.moment_error h hw hj
  have hd := Tools.normLe_eval ht φ hφ
  have hW := moment_hasEval I W S y j hj φ
  have hneg := hasEval_smul (-1 : ℝ) hd.1
  have hadd := hasEval_add hW hneg.1
  have he : I.windowMoment W S y j + (-1 : ℝ) •
        (I.windowMoment W S y j - I.lowCoef j y) = I.lowCoef j y := by
    simp
  rw [he,hneg.2] at hadd
  rw [show (I.windowMoment W S y j).eval φ - (I.lowCoef j y).eval φ =
      (I.windowMoment W S y j - I.lowCoef j y).eval φ by linarith [hadd.2]]
  exact (Tools.abs_gramEval_le hd.1).trans hd.2

namespace WindowMatchData

variable {Γ : Type} [AddGroup Γ] {sf s : ℕ} [NeZero sf] [NeZero s]
    {P : PeriodQuotient Γ Lattice (Site sf sf)} {Q : PeriodQuotient Γ Lattice (Site s s)}
    {I : FormalInput Lattice Lattice} {J : FormalInput (Site sf sf) (Site s s)}
    {n D : ℕ} {q c B N r : ℝ} (h : WindowMatchData P Q I J n D q c B N r)

include h in
/-- The short-range low coefficients agree up to the two connected tail
errors and the finite common-carrier error. -/
theorem low_coef_bound (y : Lattice) {R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hshort : 2*((I.grid.side+1)*R)+r < sf) (hQ : 2*R < s)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (hV : ∀ z, ‖v z‖ ≤ 1)
    (j : ℕ) (hj : j ≤ 5) :
    let ρ := min (q/8) (c/4)
    let M₁ := wickConstant n (2*D) B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^(2*D)
    let M₂ := wickConstant n ((2*D)*2) B *
      (1+Fintype.card (Carrier (I := I) y R) : ℝ)^((2*D)*2)
    |(I.lowCoef j y).eval (legValue e (v ∘ Q.proj) 0) -
      (J.lowCoef j (Q.proj y)).eval (legValue e v 0)| ≤
      2*(wickConstant n D B * N + 6 * WindowTail.connectedConstant n D D B * N^2 *
        DriftHighPrediction.latticeExpSum ρ)*Real.exp (-ρ*R) +
      Real.exp (-(q/2)*R)*N * (M₁ + 6*(planeBall y R).card*N*(M₂+M₁^2)) := by
  dsimp only
  have hw := plane_window_buffer I h.tailI.lawful h.planeFine h.planeCoarse y hR
  have hw' := quotient_window_buffer J h.tailJ.lawful h.tailJ.coarse y hR
  rw [h.grid, ← h.projCoarse] at hw'
  have hφ (a : Leg Lattice Lattice) : ‖legValue e (v ∘ Q.proj) 0 a‖ ≤ 1 := by
    cases a with
    | pole => simp [legValue,he]
    | out w => exact hV (Q.proj w)
    | noise x => simp [legValue]
  have hφ' (a : Leg (Site sf sf) (Site s s)) : ‖legValue e v 0 a‖ ≤ 1 := by
    cases a with
    | pole => simp [legValue,he]
    | out w => exact hV w
    | noise x => simp [legValue]
  have ht := moment_eval_error h.tailI hw hj _ hφ
  have ht' := moment_eval_error h.tailJ hw' hj _ hφ'
  dsimp only at ht ht'
  rw [h.dimI] at ht
  rw [h.dimJ] at ht'
  have hc := window_cumulant_bound h y R hr hR hshort hQ e he v hv hV j hj
  dsimp only at hc
  let a := (I.lowCoef j y).eval (legValue e (v ∘ Q.proj) 0)
  let b := (J.lowCoef j (Q.proj y)).eval (legValue e v 0)
  let x := (I.windowMoment (windowLegs I.grid y R) (planeBall y R) y j).eval
    (legValue e (v ∘ Q.proj) 0)
  let z := (J.windowMoment ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
    ((planeBall y R).image Q.proj) (Q.proj y) j).eval (legValue e v 0)
  change |a-b| ≤ _
  rw [show a-b = (a-x)+(x-z)+(z-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  rw [abs_sub_comm a x]
  let L := (wickConstant n D B * N + 6 * WindowTail.connectedConstant n D D B * N^2 *
    DriftHighPrediction.latticeExpSum (min (q/8) (c/4))) * Real.exp (-min (q/8) (c/4)*R)
  let M := Real.exp (-(q/2)*R)*N *
    (wickConstant n (2*D) B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^(2*D) +
      6*(planeBall y R).card*N*
        (wickConstant n ((2*D)*2) B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^((2*D)*2) +
          (wickConstant n (2*D) B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^(2*D))^2))
  have h₁ : |x-a| ≤ L := ht
  have h₂ : |x-z| ≤ M := hc
  have h₃ : |z-b| ≤ L := by
    convert ht' using 1
    unfold z b
    congr 3
    congr 1
    all_goals ext w; simp
  have hsum : |x-a| + |x-z| + |z-b| ≤ L+M+L :=
    add_le_add (add_le_add h₁ h₂) h₃
  have heq : L+M+L = 2*L+M := by ring
  rw [heq] at hsum
  rw [mul_assoc (2 : ℝ)]
  exact hsum

end WindowMatchData

end SigmaModel.DriftTorusMatch

