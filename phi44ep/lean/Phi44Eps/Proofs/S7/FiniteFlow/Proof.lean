module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S7.FiniteFlow.PairCumulant
import Phi44Eps.Statements.Foundations.FndA.GeneralSpin

/-!
# The equation of the flow in finite volume

Paper `paper/phi44eps.tex`, line 1726, Step 1 of the proof of Proposition 7.1. The paper differentiates the heat equation of the partition function in the source. Here the
source stays zero, and the derivatives in the source are cumulants:

* the derivative of a moment along the path of matrices is its covariance with `W = ½⟨φ,Qφ⟩` (`ferroLawDerivative`), so the derivative of `cum(φ_I)` is `cum(φ_I, W)`
  (`jointCumulantFamilyDerivative`);
* `cum(φ_I, W) = ½ ∑_{a,b} Q(a,b) cum(φ_I, φ(a)φ(b))` (`jointCumulant_sum_entry`);
* `cum(φ_I, φ(a)φ(b)) = cum(φ_I, φ(a), φ(b)) + ∑_{B ⊂ I} cum(φ_B, φ(a)) cum(φ_{I∖B}, φ(b))` (`jointCumulant_mul`);
* at zero field the cumulants of odd order vanish, so only the sets `B` with an odd number of elements remain, and the signs are those of the paper.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FiniteFlow

variable {X : Type*} [Fintype X]

private theorem expBounded_site (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

private theorem expBounded_sites {κ : Type*} (Q : Finset κ) (x : κ → X) : ExpBounded fun φ : X → ℝ => ∏ i ∈ Q, φ (x i) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using expBounded_const (X := X) 1
  | insert i Q hi ih =>
    simp only [prod_insert hi]
    exact expBounded_mul (expBounded_site _) ih

/-- All joint moments of the spins exist. -/
theorem hasJointMoments_ferroLaw {κ : Type*} {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x : κ → X) :
    HasJointMoments (ferroLaw g b J h) fun i φ => φ (x i) := fun Q =>
  integrable_ferroLaw hg b J h (by fun_prop) (expBounded_sites Q x)

/-! ### The symmetry `φ ↦ -φ` -/

private theorem measurePreserving_neg_ferroRef (g : ℝ≥0∞) (b : ℝ) : MeasurePreserving (fun φ : X → ℝ => -φ) (ferroRef g b X) (ferroRef g b X) :=
  measurePreserving_pi _ _ fun x => ⟨measurable_neg, isEvenSpin_singleSpin (X := X) g b x⟩

/-- At zero field the moments of odd order vanish, for every matrix. -/
theorem integral_prod_eq_zero_of_odd {κ : Type*} {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (x : κ → X) (Q : Finset κ) (hQ : Odd #Q) :
    ∫ φ, ∏ i ∈ Q, φ (x i) ∂ferroLaw g b J 0 = 0 := by
  have h1 := (measurePreserving_neg_ferroRef (X := X) g b).integral_comp (MeasurableEquiv.neg (X → ℝ)).measurableEmbedding
    fun φ => (∏ i ∈ Q, φ (x i)) * Real.exp (ferroExponent J 0 φ)
  have h2 : ∀ φ : X → ℝ, (∏ i ∈ Q, (-φ) (x i)) * Real.exp (ferroExponent J 0 (-φ)) = -((∏ i ∈ Q, φ (x i)) * Real.exp (ferroExponent J 0 φ)) := fun φ => by
    have h3 : ferroExponent J 0 (-φ) = ferroExponent J 0 φ := by simp [ferroExponent]
    simp only [h3, Pi.neg_apply, prod_neg, hQ.neg_one_pow, neg_mul, one_mul]
  simp only [h2, integral_neg] at h1
  rw [integral_ferroLaw hg, show ∫ φ : X → ℝ, (∏ i ∈ Q, φ (x i)) * Real.exp (ferroExponent J 0 φ) ∂ferroRef g b X = 0 by linarith, zero_div]

/-- At zero field the cumulants of odd order vanish, for every matrix. -/
theorem jointCumulant_ferroLaw_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (x : κ → X)
    (hκ : Odd (Fintype.card κ)) : jointCumulant (ferroLaw g b J 0) (fun i φ => φ (x i)) = 0 :=
  jointCumulant_eq_zero_of_odd _ _ (fun Q hQ => integral_prod_eq_zero_of_odd hg b J x Q hQ) hκ

/-! ### The equation -/

/-- The derivative of a joint cumulant of spins along a path of matrices is the cumulant with the entry `½⟨φ,Qφ⟩` added. -/
theorem hasDerivAt_jointCumulant {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : ℝ → Matrix X X ℝ} {Q : Matrix X X ℝ}
    {t₀ : ℝ} (hJ : ∀ x y, HasDerivAt (fun t => J t x y) (Q x y) t₀) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : ι → X) :
    HasDerivAt (fun t => jointCumulant (ferroLaw g b (J t) 0) fun i φ => φ (x i))
      (jointCumulant (ferroLaw g b (J t₀) 0) fun o : Option ι => o.elim (ferroExponent Q 0) fun i φ => φ (x i)) t₀ := by
  have key := jointCumulantFamilyDerivative (X → ℝ) (fun t => ferroLaw g b (J t) 0) ι (fun i φ => φ (x i)) (ferroExponent Q 0) Set.univ t₀
    fun B _ => by
      have hc : Continuous fun φ : X → ℝ => ∏ i ∈ B, φ (x i) := by fun_prop
      have h1 := ferroLawDerivative X g b J (fun _ => 0) Q 0 t₀ hgb hJ (fun _ => hasDerivAt_const _ _) _ hc (expBounded_sites B x)
      rw [covariance_ferroLaw hgb.1 b _ _ hc (expBounded_sites B x) (continuous_ferroExponent Q 0) (expBounded_ferroExponent Q 0)] at h1
      exact h1.hasDerivWithinAt
  rwa [hasDerivWithinAt_univ] at key

/-- The entry `½⟨φ,Qφ⟩`, written with the products `φ(a)φ(b)`. -/
theorem jointCumulant_ferroExponent {X ι : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J Q : Matrix X X ℝ) [Fintype ι] [DecidableEq ι]
    (x : ι → X) :
    jointCumulant (ferroLaw g b J 0) (fun o : Option ι => o.elim (ferroExponent Q 0) fun i φ => φ (x i)) =
      ∑ p : X × X, Q p.1 p.2 / 2 * (jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (attachSite x p.1) p.2 o)) +
        ∑ B : Finset ι, jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (fun i : B => x i) p.1 o)) *
          jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2 o))) := by
  have := isProbabilityMeasure_ferroLaw hg b J 0
  have hW : ferroExponent Q 0 = fun φ : X → ℝ => ∑ p : X × X, Q p.1 p.2 / 2 * (φ p.1 * φ p.2) := by
    funext φ
    rw [Fintype.sum_prod_type]
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  rw [hW, jointCumulant_sum_entry]
  · refine sum_congr rfl fun p _ => congrArg _ ?_
    have hfam : (fun (o : Option (Option ι)) => (o.elim (fun φ : X → ℝ => φ p.2) fun o' => o'.elim (fun φ => φ p.1) fun i φ => φ (x i))) =
        fun o φ => φ (attachSite (attachSite x p.1) p.2 o) := by
      funext o
      rcases o with _ | _ | i <;> rfl
    have hsub : ∀ (S : Finset ι) (a : X), (fun (o : Option S) => (o.elim (fun φ : X → ℝ => φ a) fun i φ => φ (x i))) =
        fun o φ => φ (attachSite (fun i : S => x i) a o) := fun S a => by
      funext o
      rcases o with _ | i <;> rfl
    have h := jointCumulant_mul (ferroLaw g b J 0) (fun i φ => φ (x i)) (fun φ => φ p.1) (fun φ => φ p.2)
      (by rw [hfam]; exact hasJointMoments_ferroLaw hg b J 0 _)
    simp only [hfam, hsub] at h
    exact h
  · intro p B
    refine integrable_ferroLaw hg b J 0 (continuous_finsetProd _ fun o _ => ?_) ?_
    · rcases o with _ | i
      · exact (continuous_apply p.1).mul (continuous_apply p.2)
      · exact continuous_apply (x i)
    · induction B using Finset.induction_on with
      | empty => simpa using expBounded_const (X := X) 1
      | insert o B ho ih =>
        simp only [prod_insert ho]
        refine expBounded_mul ?_ ih
        rcases o with _ | i
        · exact expBounded_mul (expBounded_site p.1) (expBounded_site p.2)
        · exact expBounded_site (x i)

/-- The signs: the sum over all sets `B` is the sum of the paper over the sets with an odd number of elements. -/
theorem sign_mul_pairs {X ι : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) [Fintype ι] [DecidableEq ι]
    (x : ι → X) (hι : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (a c : X) :
    (-1 : ℝ) ^ (Fintype.card ι / 2 - 1) * (jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (attachSite x a) c o)) +
        ∑ B : Finset ι, jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (fun i : B => x i) a o)) *
          jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (fun i : (Bᶜ : Finset ι) => x i) c o))) =
      insertionPairs (ferroLaw g b J 0) x a c - signedCumulant (ferroLaw g b J 0) (attachSite (attachSite x a) c) := by
  obtain ⟨n, hn⟩ := hι
  have hn0 : 0 < n := by omega
  have hloop : signedCumulant (ferroLaw g b J 0) (attachSite (attachSite x a) c) =
      -((-1 : ℝ) ^ (Fintype.card ι / 2 - 1) * jointCumulant (ferroLaw g b J 0) (fun o φ => φ (attachSite (attachSite x a) c o))) := by
    rw [signedCumulant, Fintype.card_option, Fintype.card_option, show (Fintype.card ι + 1 + 1) / 2 - 1 = Fintype.card ι / 2 - 1 + 1 by omega, pow_succ]
    ring
  rw [hloop, sub_neg_eq_add, mul_add, add_comm, insertionPairs, sum_filter, mul_sum]
  refine congrArg (· + _) (sum_congr rfl fun B _ => ?_)
  split_ifs with hB
  · have hc : #Bᶜ = Fintype.card ι - #B := card_compl B
    have hle : #B ≤ Fintype.card ι := card_le_univ B
    obtain ⟨r, hr⟩ := hB
    rw [signedCumulant, signedCumulant, Fintype.card_option, Fintype.card_option, Fintype.card_coe, Fintype.card_coe, hc,
      show Fintype.card ι / 2 - 1 = ((#B + 1) / 2 - 1) + ((Fintype.card ι - #B + 1) / 2 - 1) by omega, pow_add]
    ring
  · rw [jointCumulant_ferroLaw_eq_zero hg b J (attachSite (fun i : B => x i) a), zero_mul, mul_zero]
    rw [Fintype.card_option, Fintype.card_coe]
    exact (Nat.not_odd_iff_even.mp hB).add_one

end FiniteFlow

open FiniteFlow in
/-- **The equation of the flow in finite volume** (line 1726). -/
theorem finiteInsertionFlow : Phi44Eps.FiniteInsertionFlow.Stmt := by
  intro X _ g b hgb J Q t₀ hJ ι _ _ x heven hpos
  refine ⟨fun t => hasExpMoments_ferroLaw hgb.1 b (J t) 0, ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp hpos
  refine ((hasDerivAt_jointCumulant hgb hJ x).const_mul ((-1 : ℝ) ^ (Fintype.card ι / 2 - 1))).congr_deriv ?_
  unfold insertionDeriv
  rw [jointCumulant_ferroExponent hgb.1, tsum_fintype, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sign_mul_pairs hgb.1 b (J t₀) x heven hpos]
  ring

end Phi44Eps.Proofs
