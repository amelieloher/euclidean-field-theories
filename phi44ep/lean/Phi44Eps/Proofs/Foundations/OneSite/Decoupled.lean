module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability

/-!
# Parts without couplings are independent

Paper `paper/phi44eps.tex`, lines 758, 983, 1209, 1420, 1459. The target is `ferroLawDecoupled`: if no entry of `J` joins `{p}` to its complement, then the law is the product of
the laws on the two parts (`map_ferroLaw_eq_prod`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]

/-- The exponent of a decoupled ferromagnet is the sum of the exponents of the parts. -/
private theorem ferroExponent_split {J : Matrix X X ℝ} (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) (h φ : X → ℝ) :
    ferroExponent J h φ =
      ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) (fun x => φ x) +
        ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // ¬p x} => h x) (fun x => φ x) := by
  have split : ∀ f : X → ℝ, ∑ x, f x = ∑ x : {x // p x}, f x + ∑ x : {x // ¬p x}, f x := fun f =>
    (Fintype.sum_subtype_add_sum_subtype p f).symm
  have h1 : ∀ x : {x // p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_left]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ x y x.2 y.2).1]; ring
  have h2 : ∀ x : {x // ¬p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // ¬p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_right]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ y x y.2 x.2).2]; ring
  unfold ferroExponent
  rw [split fun x => ∑ y, J x y * φ x * φ y, split fun x => h x * φ x, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x]
  simp only [Matrix.submatrix_apply]
  ring

private theorem map_ferroMeasure_eq_prod (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ} (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0)
    (h : X → ℝ) :
    (ferroMeasure g b J h).map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p) =
      (ferroMeasure g b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x).prod
        (ferroMeasure g b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x) := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : X => singleSpin g b) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => ℝ) p with he
  unfold ferroMeasure
  rw [prod_withDensity (by fun_prop) (by fun_prop), ← hp.map_eq]
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs, setLIntegral_map hs (by fun_prop) e.measurable]
  refine lintegral_congr fun φ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ferroExponent_split p hJ]
  rfl

private theorem sFinite_ferroMeasure (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : SFinite (ferroMeasure g b J h) := by
  unfold ferroMeasure
  infer_instance

/-- The law of a decoupled ferromagnet is the product of the laws of the parts. -/
private theorem map_ferroLaw_eq_prod {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0)
    (h : X → ℝ) :
    (ferroLaw g b J h).map (fun φ => ((fun x : {x // p x} => φ x), fun x : {x // ¬p x} => φ x)) =
      (ferroLaw g b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x).prod
        (ferroLaw g b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x) := by
  have hm := map_ferroMeasure_eq_prod p g b hJ h
  have s1 := sFinite_ferroMeasure g b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x
  have s2 := sFinite_ferroMeasure g b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x
  have hZ : ferroPartition g b J h = ferroPartition g b (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) *
      ferroPartition g b (J.submatrix Subtype.val Subtype.val) (fun x : {x // ¬p x} => h x) := by
    have := congrArg (fun μ => μ Set.univ) hm
    simp only [MeasurableEquiv.map_apply, Set.preimage_univ] at this
    unfold ferroPartition
    rw [this, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1 := ferroPartition_pos hg b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x
  have h1' := ferroPartition_lt_top hg b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x
  change Measure.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p) _ = _
  unfold ferroLaw
  rw [Measure.map_smul, hm, hZ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.mul_inv (Or.inl h1.ne') (Or.inl h1'.ne)]
  exact (MeasurableEquiv.measurable _).aemeasurable

/-- Parts without couplings are independent, and each has the law of the ferromagnet on it. -/
theorem ferroLawDecoupled : Phi44Eps.FerroLawDecoupled.Stmt := by
  intro X _ p _ g b J h hg hJ
  have hm := map_ferroLaw_eq_prod p hg b hJ h
  have i0 := isProbabilityMeasure_ferroLaw hg b J h
  have i1 := isProbabilityMeasure_ferroLaw hg b (J.submatrix Subtype.val Subtype.val) fun x : {x // p x} => h x
  have i2 := isProbabilityMeasure_ferroLaw hg b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x
  have m1 : Measurable fun (φ : X → ℝ) (x : {x // p x}) => φ x := by fun_prop
  have m2 : Measurable fun (φ : X → ℝ) (x : {x // ¬p x}) => φ x := by fun_prop
  have e1 : (ferroLaw g b J h).map (fun φ (x : {x // p x}) => φ x) = ferroLaw g b (J.submatrix Subtype.val Subtype.val) fun x => h x := by
    have := congrArg (Measure.map Prod.fst) hm
    rwa [Measure.map_map measurable_fst (m1.prodMk m2), Measure.map_fst_prod, measure_univ, one_smul] at this
  have e2 : (ferroLaw g b J h).map (fun φ (x : {x // ¬p x}) => φ x) = ferroLaw g b (J.submatrix Subtype.val Subtype.val) fun x => h x := by
    have := congrArg (Measure.map Prod.snd) hm
    rwa [Measure.map_map measurable_snd (m1.prodMk m2), Measure.map_snd_prod, measure_univ, one_smul] at this
  refine ⟨e1, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable, e1, e2]
  exact hm

end Phi44Eps.Proofs
