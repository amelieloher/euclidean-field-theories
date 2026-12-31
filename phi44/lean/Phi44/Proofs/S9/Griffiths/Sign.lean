module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

/-! Ginibre's sign averages and the symmetries of one and two copies.
The polynomial sign average and replica symmetries are adapted from the
Griffiths proofs in an earlier `φ⁴` formalization. -/

public section

open MeasureTheory MvPolynomial
open scoped Classical NNReal

namespace Phi44.Proofs.Griffiths

@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

variable {I : Type*}
/-- Change the signs of the coordinates independently. -/
@[expose] noncomputable def signAction (e : I → Bool) (z : I → ℝ) : I → ℝ :=
  fun i => boolSign (e i) * z i

theorem signAction_even (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t)
    (e : I → Bool) (z : I → ℝ) (i : I) : f (signAction e z i) = f (z i) := by
  cases h : e i <;> simp [signAction, boolSign, h, hf]

/-- Evaluate a polynomial with nonnegative real coefficients at real arguments. -/
@[expose] noncomputable def evalPos (z : I → ℝ) : MvPolynomial I ℝ≥0 →+* ℝ :=
  eval₂Hom NNReal.toRealHom z

private theorem sum_sign_pow_nonneg (t : ℝ) (n : ℕ) :
    0 ≤ ∑ b : Bool, (boolSign b * t) ^ n := by
  rw [Fintype.sum_bool]
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_pow]
    exact add_nonneg (h.pow_nonneg t) (h.pow_nonneg t)
  · rw [h.neg_pow]
    linarith

variable [Fintype I]

private theorem sum_sign_monomial_nonneg (z : I → ℝ) (n : I →₀ ℕ) (c : ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) (monomial n c) := by
  classical
  simp only [evalPos, coe_eval₂Hom, eval₂_monomial, NNReal.coe_toRealHom,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), signAction, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (boolSign b * z i) ^ n i)]
  exact mul_nonneg c.coe_nonneg
    (Finset.prod_nonneg fun i _ => sum_sign_pow_nonneg (z i) (n i))

/-- Averaging a polynomial with nonnegative coefficients over all coordinate signs is
nonnegative. -/
theorem sum_sign_eval_nonneg (z : I → ℝ) (p : MvPolynomial I ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) p := by
  classical
  have h : (∑ e : I → Bool, evalPos (signAction e z) p) =
      ∑ e : I → Bool, ∑ n ∈ p.support, evalPos (signAction e z) (monomial n (p.coeff n)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← map_sum, ← p.as_sum]
  rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun n _ => sum_sign_monomial_nonneg z n (p.coeff n)

/-- Multiplication by the exponential of another such polynomial preserves sign-average
positivity. -/
theorem sum_sign_eval_mul_exp_nonneg (z : I → ℝ) (p q : MvPolynomial I ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) p *
      Real.exp (evalPos (signAction e z) q) := by
  classical
  rw [Real.exp_eq_exp_ℝ]
  have h e := (NormedSpace.expSeries_div_hasSum_exp (evalPos (signAction e z) q)).mul_left
    (evalPos (signAction e z) p)
  have hs := hasSum_sum (s := (Finset.univ : Finset (I → Bool))) (fun e _ => h e)
  apply hs.nonneg
  intro n
  have hn := sum_sign_eval_nonneg z (p * q ^ n)
  simp only [map_mul, map_pow] at hn
  simpa only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] using
    mul_nonneg hn (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n.factorial))

/-- Integrate a nonnegative sign average using the symmetries of the reference measure. -/
theorem integral_nonneg_of_sign_symmetry {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} (T : (I → Bool) → Ω → Ω)
    (hT : ∀ e, MeasurePreserving (T e) μ μ)
    (z : Ω → I → ℝ) (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p q : MvPolynomial I ℝ≥0)
    (hf : Integrable f μ)
    (h : ∀ e x, f (T e x) =
      w x * (evalPos (signAction e (z x)) p * Real.exp (evalPos (signAction e (z x)) q))) :
    0 ≤ ∫ x, f x ∂μ := by
  have hsum : 0 ≤ ∫ x, (∑ e : I → Bool, f (T e x)) ∂μ := by
    apply integral_nonneg
    intro x
    simp only [h, ← Finset.mul_sum]
    exact mul_nonneg (hw x) (sum_sign_eval_mul_exp_nonneg (z x) p q)
  rw [integral_finsetSum _ (f := fun e x => f (T e x))
    (fun e _ => (hT e).integrable_comp_of_integrable hf)] at hsum
  have he (e : I → Bool) : (∫ x, f (T e x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hT e).aemeasurable, (hT e).map_eq]
    rw [(hT e).map_eq]
    exact hf.aestronglyMeasurable
  simp only [he, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : 0 < ((Finset.univ : Finset (I → Bool)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨fun _ => true, Finset.mem_univ _⟩
  exact nonneg_of_mul_nonneg_right hsum hcard

variable {V : Type*}

/-- The two replica coordinates at each site are the sum and difference of the spins. -/
@[expose] def replicaCoords (x y : V → ℝ) : V ⊕ V → ℝ :=
  Sum.elim (fun i => x i + y i) (fun i => x i - y i)


private def HasReplicaParts (p : MvPolynomial V ℝ≥0) : Prop :=
  ∃ E O : MvPolynomial (V ⊕ V) ℝ≥0, ∀ x y,
    evalPos x p = evalPos (replicaCoords x y) E + evalPos (replicaCoords x y) O ∧
    evalPos y p = evalPos (replicaCoords x y) E - evalPos (replicaCoords x y) O

private theorem hasReplicaParts (p : MvPolynomial V ℝ≥0) : HasReplicaParts p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨C a, 0, fun x y => ?_⟩
      simp [evalPos]
  | add p q hp hq =>
      obtain ⟨E, O, h⟩ := hp
      obtain ⟨E', O', h'⟩ := hq
      refine ⟨E + E', O + O', fun x y => ?_⟩
      simp only [map_add, (h x y).1, (h x y).2, (h' x y).1, (h' x y).2]
      constructor <;> ring
  | mul_X p i hp =>
      obtain ⟨E, O, h⟩ := hp
      let S : MvPolynomial (V ⊕ V) ℝ≥0 := C (1 / 2) * X (.inl i)
      let T : MvPolynomial (V ⊕ V) ℝ≥0 := C (1 / 2) * X (.inr i)
      have hs (x y : V → ℝ) : evalPos (replicaCoords x y) S = (x i + y i) / 2 := by
        simp [S, evalPos, replicaCoords, div_eq_mul_inv, mul_comm]
      have ht (x y : V → ℝ) : evalPos (replicaCoords x y) T = (x i - y i) / 2 := by
        simp [T, evalPos, replicaCoords, div_eq_mul_inv, mul_comm]
      refine ⟨E * S + O * T, E * T + O * S, fun x y => ?_⟩
      simp only [map_add, map_mul, (h x y).1, (h x y).2, hs, ht]
      have hx (z : V → ℝ) : evalPos z (X i) = z i := by simp [evalPos]
      rw [hx, hx]
      constructor <;> ring

/-- The sum and difference between the two replica evaluations have nonnegative
coefficients in the sum and difference coordinates. -/
theorem exists_replica_polynomials (p : MvPolynomial V ℝ≥0) :
    ∃ S T : MvPolynomial (V ⊕ V) ℝ≥0, ∀ x y,
      evalPos x p + evalPos y p = evalPos (replicaCoords x y) S ∧
      evalPos x p - evalPos y p = evalPos (replicaCoords x y) T := by
  obtain ⟨E, O, h⟩ := hasReplicaParts p
  refine ⟨E + E, O + O, fun x y => ?_⟩
  simp only [map_add, (h x y).1, (h x y).2]
  constructor <;> ring

/-- Evaluation of a fixed polynomial is continuous in the configuration. -/
theorem continuous_evalPos (p : MvPolynomial V ℝ≥0) :
    Continuous (fun z => evalPos z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [evalPos] using (continuous_const : Continuous (fun _ : V → ℝ => (a : ℝ)))
  | add p q hp hq =>
      convert hp.add hq using 1
      ext z
      rw [Pi.add_apply, map_add]
  | mul_X p i hp =>
      have hx (z : V → ℝ) : evalPos z (X i) = z i := by simp [evalPos]
      convert hp.mul (continuous_apply i) using 1
      ext z
      rw [Pi.mul_apply, map_mul, hx]

variable [Fintype V]
variable (ν : Measure ℝ) [SigmaFinite ν]

/-- The single-site sign operation preserves any reference measure invariant under negation. -/
theorem measurePreserving_signAction
    (hν : MeasurePreserving (fun t : ℝ => -t) ν ν) (e : V → Bool) :
    MeasurePreserving (signAction e) (Measure.pi fun _ : V => ν) (Measure.pi fun _ : V => ν) := by
  apply measurePreserving_pi
  intro i
  change MeasurePreserving (fun t : ℝ => boolSign (e i) * t) ν ν
  cases h : e i with
  | false => simpa only [h, boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] using hν
  | true =>
    simp only [boolSign, ↓reduceIte, one_mul]
    exact MeasurePreserving.id ν

/-- Two copies at one site. A swap changes the sign of the difference, while a joint
negation changes both signs. -/
@[expose] def replicaSiteAction (b c : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  let u := if b = c then v else v.swap
  if b then u else (-u.1, -u.2)

private theorem measurePreserving_replicaSiteAction
    (hν : MeasurePreserving (fun t : ℝ => -t) ν ν) (b c : Bool) :
    MeasurePreserving (replicaSiteAction b c) (ν.prod ν) (ν.prod ν) := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  have hn : MeasurePreserving (fun v : ℝ × ℝ => (-v.1, -v.2)) (ν.prod ν) (ν.prod ν) :=
    hν.prod hν
  cases b <;> cases c
  · exact hn
  · exact hn.comp hs
  · exact hs
  · exact MeasurePreserving.id _

/-- Independently change the signs of the sum and difference at every site. -/
@[expose] def replicaAction (e : V ⊕ V → Bool)
    (z : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i => (replicaSiteAction (e (.inl i)) (e (.inr i)) (z.1 i, z.2 i)).1,
   fun i => (replicaSiteAction (e (.inl i)) (e (.inr i)) (z.1 i, z.2 i)).2)

theorem measurePreserving_replicaAction
    (hν : MeasurePreserving (fun t : ℝ => -t) ν ν) (e : V ⊕ V → Bool) :
    MeasurePreserving (replicaAction e)
      ((Measure.pi fun _ : V => ν).prod (Measure.pi fun _ : V => ν))
      ((Measure.pi fun _ : V => ν).prod (Measure.pi fun _ : V => ν)) := by
  let h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ V (fun _ => ν) (fun _ => ν)
  have ht := measurePreserving_pi (fun _ : V => ν.prod ν) (fun _ : V => ν.prod ν)
    (fun i => measurePreserving_replicaSiteAction ν hν (e (.inl i)) (e (.inr i)))
  exact h.comp (ht.comp h.symm)

omit [Fintype V] in
theorem replicaCoords_action (e : V ⊕ V → Bool) (z : (V → ℝ) × (V → ℝ)) :
    replicaCoords (replicaAction e z).1 (replicaAction e z).2 =
      signAction e (replicaCoords z.1 z.2) := by
  funext j
  rcases j with i | i
  all_goals
    cases h₁ : e (.inl i) <;> cases h₂ : e (.inr i) <;>
      simp [replicaAction, replicaSiteAction, replicaCoords, signAction, boolSign, h₁, h₂] <;>
      ring

omit [Fintype V] in
theorem replicaAction_even_pair (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t)
    (e : V ⊕ V → Bool) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    f ((replicaAction e z).1 i) + f ((replicaAction e z).2 i) = f (z.1 i) + f (z.2 i) := by
  cases h₁ : e (.inl i) <;> cases h₂ : e (.inr i) <;>
    simp [replicaAction, replicaSiteAction, h₁, h₂, hf, add_comm]

end Phi44.Proofs.Griffiths
