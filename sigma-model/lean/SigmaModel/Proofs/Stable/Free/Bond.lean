module

public import SigmaModel.Proofs.Stable.Free.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Factorial cancellation and bond insertions for `RotorTransformConvergence`, L6493–L6497. -/

@[expose] public section

open Filter Finset MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel.RotorFree

noncomputable section

/-- A Taylor coefficient multiplied by its coordinate factorials. -/
def normalizedCoeff {σ : Type*} (p : MvPolynomial σ ℝ) (a : σ →₀ ℕ) : ℂ :=
  (p.coeff a : ℂ) * (factorialWeight a : ℂ)

theorem normalizedCoeff_zero_iff {σ : Type*} (p : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    normalizedCoeff p a = 0 ↔ p.coeff a = 0 := by
  simp [normalizedCoeff, mul_eq_zero,
    Complex.ofReal_ne_zero.mpr (factorialWeight_pos a).ne']

private theorem factorialWeight_add_single {σ : Type*} [Fintype σ] (a : σ →₀ ℕ) (j : σ) :
    factorialWeight (a + Finsupp.single j 1) = ((a j : ℝ) + 1) * factorialWeight a := by
  classical
  simp only [factorialWeight_eq_prod]
  let f (i : σ) : ℝ := ((a i).factorial : ℝ)
  let g (i : σ) : ℝ := (((a + Finsupp.single j 1 : σ →₀ ℕ) i).factorial : ℝ)
  change (∏ i, g i) = _ * ∏ i, f i
  rw [← mul_prod_erase univ g (mem_univ j), ← mul_prod_erase univ f (mem_univ j)]
  have hj : g j = ((a j : ℝ) + 1) * f j := by
    simp [f, g, Nat.factorial_succ]
  have hh : (∏ i ∈ univ.erase j, g i) = ∏ i ∈ univ.erase j, f i :=
    prod_congr rfl fun i hi => by simp [g, f, Finsupp.single_eq_of_ne (ne_of_mem_erase hi)]
  rw [hj, hh, mul_assoc]

private theorem normalizedCoeff_partial {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (a : σ →₀ ℕ) (j : σ) :
    normalizedCoeff (pderiv j p) a = normalizedCoeff p (a + Finsupp.single j 1) := by
  rw [normalizedCoeff, coeff_pderiv, normalizedCoeff, factorialWeight_add_single]
  push_cast
  ring

private def shift {V : Type*} {d : ℕ} (a : V × Fin (d + 1) →₀ ℕ)
    (e : V × V) (j : Fin (d + 1)) : V × Fin (d + 1) →₀ ℕ :=
  a + Finsupp.single (e.1, j) 1 + Finsupp.single (e.2, j) 1

private def bondWeight {V : Type*} {d : ℕ} (g : SpinGraph V) (e : V × V)
    (j : Fin (d + 1)) : ℝ :=
  g.weight e * (if j = 0 then -1 else 1)

private theorem norm_bondWeight {V : Type*} {d : ℕ} (g : SpinGraph V) (e : V × V)
    (j : Fin (d + 1)) : ‖(bondWeight g e j : ℂ)‖ = ‖g.weight e‖ := by
  by_cases hj : j = 0 <;> simp [bondWeight, hj]

private theorem normalizedCoeff_negBond {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (p : RotorPoly V d) (a : V × Fin (d + 1) →₀ ℕ) :
    normalizedCoeff ((-g.bondOp d) p) a =
      ∑ e ∈ g.edges, ∑ j, (bondWeight g e j : ℂ) * normalizedCoeff p (shift a e j) := by
  classical
  have h (e : V × V) (j : Fin (d + 1)) :
      normalizedCoeff (rotorPartial (e.1, j) (rotorPartial (e.2, j) p)) a =
        normalizedCoeff p (shift a e j) := by
    change normalizedCoeff (pderiv _ (pderiv _ p)) a = _
    rw [normalizedCoeff_partial, normalizedCoeff_partial]
    rfl
  have hs (e : V × V) :
      normalizedCoeff (rotorBondDeriv d e.1 e.2 p) a =
        normalizedCoeff p (shift a e 0) - ∑ j : Fin d, normalizedCoeff p (shift a e j.succ) := by
    rw [rotorBondDeriv, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
    simp only [Module.End.mul_apply]
    simp_rw [← h]
    simp only [normalizedCoeff, coeff_sub, Complex.ofReal_sub, coeff_sum, Complex.ofReal_sum,
      sub_mul, sum_mul]
  simp only [LinearMap.neg_apply, SpinGraph.bondOp, LinearMap.sum_apply, LinearMap.smul_apply]
  have hlin : normalizedCoeff (-(∑ e ∈ g.edges, g.weight e • rotorBondDeriv d e.1 e.2 p)) a =
      ∑ e ∈ g.edges, -(g.weight e : ℂ) * normalizedCoeff (rotorBondDeriv d e.1 e.2 p) a := by
    simp only [normalizedCoeff, coeff_neg, coeff_sum, coeff_smul, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, neg_mul, sum_mul, sum_neg_distrib,
      mul_assoc]
  rw [hlin]
  refine sum_congr rfl fun e _ => ?_
  rw [hs, Fin.sum_univ_succ]
  simp [bondWeight, mul_sub, mul_sum]

/-- A bound for the sum of the absolute bond derivative weights in L6495. -/
def bondBound {V : Type*} (g : SpinGraph V) (d : ℕ) : ℝ :=
  ∑ e ∈ g.edges, ∑ _ : Fin (d + 1), ‖g.weight e‖

theorem bondBound_nonneg {V : Type*} (g : SpinGraph V) (d : ℕ) : 0 ≤ bondBound g d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem norm_interaction_le_bondBound {V : Type*} {d : ℕ} (g : SpinGraph V)
    (q : Config V (d + 1)) : ‖(g.interaction q : ℂ)‖ ≤ bondBound g d := by
  have h (e : V × V) :
      ‖inner ℝ (q e.1 : Amb (d + 1)) (q e.2 : Amb (d + 1))‖ ≤ (d + 1 : ℕ) := by
    exact (norm_inner_le_norm _ _).trans (by simp)
  rw [Complex.norm_real, SpinGraph.interaction, bondBound]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (↑(d + 1) : ℝ)]
  exact mul_le_mul_of_nonneg_left (h e) (norm_nonneg _)

private theorem signedMonomial_single {V : Type*} {n : ℕ} (q : Config V n)
    (j : V × Fin n) :
    signedMonomial (Finsupp.single j 1) q = signedCoordinate (q j.1) j.2 := by
  simp [signedMonomial, Finsupp.prod_single_index]

private theorem signedMonomial_add {V : Type*} {n : ℕ} (q : Config V n)
    (a b : V × Fin n →₀ ℕ) :
    signedMonomial (a + b) q = signedMonomial a q * signedMonomial b q := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem interaction_insert {V : Type*} {d : ℕ} (g : SpinGraph V)
    (q : Config V (d + 1)) (a : V × Fin (d + 1) →₀ ℕ) :
    ∑ e ∈ g.edges, ∑ j, (bondWeight g e j : ℂ) * signedMonomial (shift a e j) q =
      signedMonomial a q * (g.interaction q : ℂ) := by
  simp only [shift, signedMonomial_add, signedMonomial_single, SpinGraph.interaction,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  refine sum_congr rfl fun e _ => ?_
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases h : j = 0
  · subst j
    simp only [bondWeight, signedCoordinate, Fin.val_zero, ite_true, mul_neg, mul_one,
      Complex.ofReal_neg]
    linear_combination
      -((g.weight e : ℂ) * signedMonomial a q *
        ((q e.1 : Amb (d + 1)) 0 : ℂ) * ((q e.2 : Amb (d + 1)) 0 : ℂ)) * Complex.I_sq
  · simp only [bondWeight, signedCoordinate, hj, h, ite_false, mul_one, one_mul]
    ring

/-- The (k)-th moment after inserting the graph interaction (k) times. -/
def interactionMoment {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V) (k : ℕ)
    (a : V × Fin (d + 1) →₀ ℕ) : ℂ :=
  ∫ q, signedMonomial a q * (g.interaction q : ℂ) ^ k ∂productUnif V (d + 1)

private theorem integrable_interactionMoment {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (k : ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    Integrable (fun q => signedMonomial a q * (g.interaction q : ℂ) ^ k)
      (productUnif V (d + 1)) := by
  have := probability_productUnif V d
  exact ((continuous_signedMonomial a).mul
      ((Complex.continuous_ofReal.comp g.continuous_interaction).pow k))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem interactionMoment_succ {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (k : ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    interactionMoment g (k + 1) a =
      ∑ e ∈ g.edges, ∑ j, (bondWeight g e j : ℂ) * interactionMoment g k (shift a e j) := by
  unfold interactionMoment
  simp only [← integral_const_mul]
  have hi (e : V × V) (j : Fin (d + 1)) :
      Integrable (fun q => (bondWeight g e j : ℂ) *
        (signedMonomial (shift a e j) q * (g.interaction q : ℂ) ^ k))
        (productUnif V (d + 1)) := (integrable_interactionMoment g k _).const_mul _
  simp_rw [← integral_finsetSum univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun j _ => hi e j)]
  congr 1
  funext q
  simp only [← mul_assoc, ← sum_mul, interaction_insert]
  rw [mul_assoc, pow_succ']

/-- The power of the signed bond operator that appears in the deformation. -/
def bondPower {V : Type*} {d : ℕ} (g : SpinGraph V) (p : RotorPoly V d) (k : ℕ) :
    RotorPoly V d := ((-g.bondOp d) ^ k) p

private theorem bondPower_succ {V : Type*} {d : ℕ} (g : SpinGraph V)
    (p : RotorPoly V d) (k : ℕ) :
    bondPower g p (k + 1) = (-g.bondOp d) (bondPower g p k) := by
  rw [bondPower, pow_succ', Module.End.mul_apply]
  rfl

private theorem norm_normalizedCoeff_free_le {V : Type} [Fintype V] {d : ℕ}
    (N : V → ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    ‖normalizedCoeff (rotorProduct N) a‖ ≤ 1 := by
  have h : ‖(rotorProduct N).coeff a‖ ≤ (factorialWeight a)⁻¹ :=
    (RotorFreeCoefficients.proof d V a).1 N
  rw [normalizedCoeff, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (factorialWeight_pos a).le]
  exact (mul_le_mul_of_nonneg_right h (factorialWeight_pos a).le).trans_eq
    (inv_mul_cancel₀ (factorialWeight_pos a).ne')

private theorem tendsto_normalizedCoeff_free {V : Type} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (a : V × Fin (d + 1) →₀ ℕ) :
    Tendsto (fun N : V → ℕ => normalizedCoeff (rotorProduct N) a) atTop
      (𝓝 (interactionMoment g 0 a)) := by
  have h := (RotorFreeCoefficients.proof d V a).2
  have hm (q : Config V (d + 1)) :
      (∏ j ∈ a.support, ((if j.2 = 0 then Complex.I else 1) *
        ((q j.1 : Amb (d + 1)) j.2 : ℂ)) ^ a j) = signedMonomial a q := by
    apply prod_congr rfl
    intro j _
    have hj : j.2.val = 0 ↔ j.2 = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [signedCoordinate, hj]
  dsimp only at h
  simp_rw [hm] at h
  have hw : (factorialWeight a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (factorialWeight_pos a).ne'
  change Tendsto (fun N : V → ℕ => ((rotorProduct N).coeff a : ℂ)) atTop
    (𝓝 ((∫ q, signedMonomial a q ∂productUnif V (d + 1)) / (factorialWeight a : ℂ))) at h
  have hh := h.mul_const (factorialWeight a : ℂ)
  rw [div_mul_cancel₀ _ hw] at hh
  simpa [normalizedCoeff, interactionMoment] using hh

theorem norm_normalizedCoeff_bondPower_le {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (N : V → ℕ) (k : ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    ‖normalizedCoeff (bondPower g (rotorProduct N) k) a‖ ≤ bondBound g d ^ k := by
  induction k generalizing a with
  | zero => simpa [bondPower] using norm_normalizedCoeff_free_le N a
  | succ k ih =>
    rw [bondPower_succ, normalizedCoeff_negBond, pow_succ', bondBound, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_bondWeight]
    exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

theorem tendsto_normalizedCoeff_bondPower {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (k : ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    Tendsto (fun N : V → ℕ => normalizedCoeff (bondPower g (rotorProduct N) k) a) atTop
      (𝓝 (interactionMoment g k a)) := by
  induction k generalizing a with
  | zero => simpa [bondPower] using tendsto_normalizedCoeff_free g a
  | succ k ih =>
    simp_rw [bondPower_succ, normalizedCoeff_negBond, interactionMoment_succ]
    exact tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun j _ => (ih _).const_mul _

private theorem normalizedCoeff_bondPower_eq_zero {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (p : RotorPoly V d) (k : ℕ) (a : V × Fin (d + 1) →₀ ℕ)
    (h : p.totalDegree < a.degree + 2 * k) : normalizedCoeff (bondPower g p k) a = 0 := by
  induction k generalizing a with
  | zero =>
    rw [bondPower, pow_zero, Module.End.one_apply, normalizedCoeff_zero_iff]
    have hh : p.totalDegree < a.degree := by omega
    exact notMem_support_iff.mp fun ha => (not_le_of_gt hh) (le_totalDegree ha)
  | succ k ih =>
    rw [bondPower_succ, normalizedCoeff_negBond]
    refine sum_eq_zero fun e _ => sum_eq_zero fun j _ => ?_
    rw [ih _ ?_, mul_zero]
    simp only [shift, map_add, Finsupp.degree_single]
    omega

theorem bondPower_eq_zero_of_totalDegree_lt {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (p : RotorPoly V d) (k : ℕ) (h : p.totalDegree < k) :
    bondPower g p k = 0 := by
  ext a
  have hz : (0 : RotorPoly V d).coeff a = 0 := by simp
  rw [hz]
  exact (normalizedCoeff_zero_iff _ _).mp
    (normalizedCoeff_bondPower_eq_zero g p k a (by omega))

end

end SigmaModel.RotorFree
