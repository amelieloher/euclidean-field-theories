module

public import Phi44Eps.Proofs.S5.CumulantSigns.Fields
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Inserting an interaction entry

The derivative in a coupling of the normalised negative log partition function
is the negative change in the corresponding pair moment. An additional
Laplace variable for that pair gives its signed field derivatives.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.CumulantSigns

open Signs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The derivative in a coupling between two sites, with the value at zero field subtracted. -/
@[expose] public noncomputable def chi (J : Matrix X X ℝ) (x y : X) (h : X → ℝ) : ℂ :=
  (pairMoment (ferroLaw ⊤ 1 J 0) x y : ℂ) - (pairMoment (ferroLaw ⊤ 1 J h) x y : ℂ)

omit [DecidableEq X] in
public theorem chi_zero (J : Matrix X X ℝ) (x y : X) : chi J x y 0 = 0 := sub_self _

@[expose] public def pairObservable (x y : X) (o : Option X) (φ : X → ℝ) : ℝ :=
  o.elim (φ x * φ y) φ

private def incl : (X → ℝ) →L[ℝ] (Option X → ℝ) :=
  ContinuousLinearMap.pi fun o => o.elim 0 ContinuousLinearMap.proj

omit [Fintype X] in
private theorem incl_basis (x : X) : (incl : (X → ℝ) →L[ℝ] _) (basis x) = basis (some x) := by
  funext o
  cases o <;> simp [incl, basis, Pi.single_apply]

private noncomputable def psiExtra (J : Matrix X X ℝ) (x y : X) (h : Option X → ℝ) : ℂ :=
  -(logLaplace (ferroLaw ⊤ 1 J 0) (pairObservable x y) h : ℂ)

omit [Fintype X] [DecidableEq X] in
private theorem extra_measurable (x y : X) (o : Option X) : Measurable (pairObservable x y o) := by
  cases o with
  | none => exact (measurable_pi_apply x).mul (measurable_pi_apply y)
  | some z => exact measurable_pi_apply z

private theorem psiExtra_smooth (J : Matrix X X ℝ) (x y : X) :
    ContDiff ℝ ∞ (psiExtra J x y) := by
  have instExtraProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 J 0) := isProbabilityMeasure_ferroLaw_top 1 J 0
  have hd := (jointCumulantDerivative (X → ℝ) (ferroLaw ⊤ 1 J 0) (Option X) (pairObservable x y)
    (fun o => (extra_measurable x y o).aemeasurable) (fun _ => integrable_ferroLaw_top 1 J 0 _)).1
  exact ((Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ)).comp hd).neg

private theorem psiExtra_jet (J : Matrix X X ℝ) (x y : X) (h : X → ℝ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Option X) :
    jet (List.ofFn fun i => basis (w i)).reverse (psiExtra J x y) (incl h) =
      -Complex.I ^ n * (jointCumulant (ferroLaw ⊤ 1 J h) (fun i => pairObservable x y (w i)) : ℂ) := by
  have instExtraJetProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 J 0) := isProbabilityMeasure_ferroLaw_top 1 J 0
  have he := negLogLaplace_jet (μ := ferroLaw ⊤ 1 J 0) (pairObservable x y)
    (fun o => (extra_measurable x y o).aemeasurable) (fun _ => integrable_ferroLaw_top 1 J 0 _) (incl h) hn w
  have hs : (fun φ => ∑ i, incl h i * pairObservable x y i φ) = fun φ => ∑ i, h i * φ i := by
    funext φ
    simp [Fintype.sum_option, incl, pairObservable]
  rwa [hs, tilt_field] at he

private theorem chi_eq (J : Matrix X X ℝ) (x y : X) :
    chi J x y = (fun _ => (pairMoment (ferroLaw ⊤ 1 J 0) x y : ℂ)) +
      (fun _ => -Complex.I) * (direction (basis none) (psiExtra J x y) ∘ incl) := by
  funext h
  have he := psiExtra_jet J x y h (n := 1) le_rfl (fun _ => none)
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, jet,
    pow_one, jointCumulant_fin_one, pairObservable, Option.elim_none] at he
  simp only [chi, Pi.add_apply, Pi.mul_apply, Function.comp_apply, he, pairMoment, sub_eq_add_neg]
  rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]

/-- The mixed derivatives of a centred pair moment insert the product of the
two spins as a single cumulant slot. -/
public theorem chi_jet (J : Matrix X X ℝ) (x y : X) (h : X → ℝ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → X) :
    jet (List.ofFn fun i => basis (w i)).reverse (chi J x y) h =
      -Complex.I ^ n * (jointCumulant (ferroLaw ⊤ 1 J h)
        (fun i => pairObservable x y (Fin.snoc (α := fun _ => Option X) (fun j => some (w j)) none i)) : ℂ) := by
  let l := (List.ofFn fun i => basis (w i)).reverse
  have hl : l ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [l] at hh
    omega
  let g : (X → ℝ) → ℂ := direction (basis none) (psiExtra J x y) ∘ incl
  have hg : ContDiff ℝ ∞ g :=
    (direction_smooth _ (psiExtra_smooth J x y)).comp (incl : (X → ℝ) →L[ℝ] (Option X → ℝ)).contDiff
  have hcg : ContDiff ℝ ∞ ((fun _ => -Complex.I) * g) := contDiff_const.mul hg
  rw [chi_eq]
  change jet l ((fun _ => _) + ((fun _ => -Complex.I) * g)) h = _
  rw [jet_add l contDiff_const hcg, jet_const_of_ne_nil hl, zero_add, jet_const_mul l _ hg]
  dsimp only [g]
  rw [jet_comp l incl (direction_smooth _ (psiExtra_smooth J x y))]
  have hl' : l.map incl = (List.ofFn fun i => basis (some (w i))).reverse := by
    simp only [l, List.map_reverse, List.map_ofFn]
    exact congrArg (fun f : Fin n → Option X → ℝ => (List.ofFn f).reverse) (funext fun i => incl_basis (w i))
  have hw :
      (List.ofFn fun i => basis (Fin.snoc (α := fun _ => Option X) (fun j => some (w j)) none i)).reverse =
        basis none :: l.map incl := by
    simp only [hl', List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.reverse_concat]
  have he := psiExtra_jet J x y h (n := n + 1) (by omega) (Fin.snoc (α := fun _ => Option X) (fun j => some (w j)) none)
  rw [hw, jet] at he
  simp only [Pi.mul_apply, Function.comp_apply, he, pow_succ]
  calc
    _ = (Complex.I * Complex.I) * Complex.I ^ n *
        (jointCumulant (ferroLaw ⊤ 1 J h)
          (fun i => pairObservable x y (Fin.snoc (α := fun _ => Option X) (fun j => some (w j)) none i)) : ℂ) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_one_mul]

end Phi44Eps.Proofs.CumulantSigns
