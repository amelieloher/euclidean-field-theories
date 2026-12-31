module

public import SigmaModel.Proofs.Exp.Invariant.MeasurableEnergy

/-!
# WeightInvariant: joint measurability of the scalar exponents (L1749–L1750)
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.ExpInvariant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
variable (B : Finset G') (m : Finset (Mark G G'))
variable {V : Ω → Config G' n} {q : Ω → Config G n}

local notation "st" => (fun p => StepState.mk B m (V p) (q p))

theorem measurable_beyond (t : ℝ) (a : Lattice) {z : Ω → ℝ} (hz : Measurable z) :
    Measurable (fun p => X.beyond m t a (z p)) := by
  classical
  by_cases h : X.Near m t a <;> simp [StepOn.beyond, h, hz]

theorem measurable_rowRest (hV : Measurable V) (hq : Measurable q) (r : RowOf G ⊕ G') :
    Measurable (fun p => X.rowRest (st p) r) := by
  unfold StepOn.rowRest
  exact (((measurable_phys X B hq hV r).norm.pow_const 2).sub
    ((measurable_affineAt X B m hq hV
      (Measurable.of_eval fun x => measurable_coord X hV hq x) r).norm.pow_const 2)).div_const 2

theorem measurable_rowStat (hV : Measurable V) (hq : Measurable q) (r : RowOf G ⊕ G') :
    Measurable (fun p => X.rowStat (st p) r) := by
  unfold StepOn.rowStat StepOn.resid
  exact ((measurable_affineAt X B m hq hV
    (Measurable.of_eval fun x => measurable_mu X B m hq hV x) r).norm.pow_const 2).div_const 2

theorem measurable_rowFar (hV : Measurable V) (hq : Measurable q) (r : RowOf G ⊕ G') :
    Measurable (fun p => X.rowFar (st p) r) := by
  unfold StepOn.rowFar
  exact (measurable_beyond X m _ _ (measurable_rowRest X B m hV hq r)).add
    (measurable_beyond X m _ _ (measurable_rowStat X B m hV hq r))

theorem measurable_bondFar (hV : Measurable V) (hq : Measurable q) (f : X.T'.bondsIn B) :
    Measurable (fun p => X.bondFar (st p) f) := by
  let a (p : Ω) := X.chosen (fun _ => none) (q p)
  have ha : Measurable a := Measurable.of_eval fun Y => measurable_chosen X _ hq Y
  let D (p : Ω) := X.energyIn B false (q p) (V p) (a p)
  change Measurable (fun p => X.beyond m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
    ((D p).U f + (D p).Z f + ∑ i, (D p).N (Sum.inl (i,f))))
  have hU : Measurable (fun p => (D p).U f) := measurable_energy_U X B false hq hV ha f
  have hZ : Measurable (fun p => (D p).Z f) :=
    measurable_energy_Z X B false (q := q) (a := a) hV f
  have hN : Measurable (fun p => ∑ i : Fin 2, (D p).N (Sum.inl (i,f))) :=
    Finset.measurable_sum _ fun i _ =>
      measurable_energy_N X B false (q := q) (a := a) hV (Sum.inl (i,f))
  exact measurable_beyond X m _ _ ((hU.add hZ).add hN)

theorem measurable_plaquetteFar (hV : Measurable V) (Y : X.T'.plaquettesIn B) :
    Measurable (fun p => X.plaquetteFar (st p) Y) := by
  let a (p : Ω) := X.chosen (fun _ => none) (q p)
  let D (p : Ω) := X.energyIn B false (q p) (V p) (a p)
  change Measurable (fun p => X.beyond m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
    ((D p).N (Sum.inr Y)))
  exact measurable_beyond X m _ _
    (measurable_energy_N X B false (q := q) (a := a) hV (Sum.inr Y))

theorem measurable_locExp (hV : Measurable V) (hq : Measurable q) (o : G') :
    Measurable (fun p => X.locExp (st p) o) := by
  classical
  have h1 : Measurable (fun p => ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
      ∑ i, X.rowFar (st p) (Sum.inl (i,e))) :=
    Finset.measurable_sum _ fun e _ =>
      (Finset.measurable_sum _ fun i _ => measurable_rowFar X B m hV hq _).const_mul _
  have h2 : Measurable (fun p => ∑ Y ∈ B.filter (· = o), X.rowFar (st p) (Sum.inr Y)) :=
    Finset.measurable_sum _ fun Y _ => measurable_rowFar X B m hV hq _
  have h3 : Measurable (fun p => ∑ f : X.T'.bondsIn B,
      coarseEndWeight X.T' f.1 o * X.bondFar (st p) f) :=
    Finset.measurable_sum _ fun f _ => (measurable_bondFar X B m hV hq f).const_mul _
  have h4 : Measurable (fun p => ∑ Y : X.T'.plaquettesIn B,
      cornerWeight X.T' Y.1 o * X.plaquetteFar (st p) Y) :=
    Finset.measurable_sum _ fun Y _ => (measurable_plaquetteFar X B m (q := q) hV Y).const_mul _
  have h5 : Measurable (fun p => ∑ x ∈ (X.free B m).filter
        (fun x => X.T.blockOf X.g X.T' x = o),
      X.beyond m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent (V p) x : Amb n) (q p x)))) :=
    Finset.measurable_sum _ fun x _ => measurable_beyond X m _ _
      (Real.measurable_log.comp
        (measurable_inner (measurable_subtype_coe.comp (measurable_parent X hV x))
          (measurable_spin hq x)))
  exact ((((h1.add h2).add h3).add h4).const_mul (-X.b)).sub h5

section MatrixTerms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem measurable_matrix_mul {A C : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, Measurable (fun p => A p i j)) (hC : ∀ i j, Measurable (fun p => C p i j))
    (i j : ι) : Measurable (fun p => (A p * C p) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hC k j)

private theorem measurable_matrix_pow {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, Measurable (fun p => A p i j)) (k : ℕ) (i j : ι) :
    Measurable (fun p => (A p ^ k) i j) := by
  induction k generalizing i j with
  | zero => simpa only [pow_zero] using measurable_const (a := (1 : Matrix ι ι ℝ) i j)
  | succ k ih =>
    simp only [pow_succ]
    exact measurable_matrix_mul ih hA i j

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_chordMat (A : Matrix ι ι ℝ) {T : Ω → Config ι n}
    (hT : Measurable T) (i j : ι) : Measurable (fun p => chordMat A (T p) i j) := by
  unfold chordMat
  exact (((measurable_spin hT i).sub (measurable_spin hT j)).norm.pow_const 2).const_mul _

private theorem measurable_traceTerm (C : Matrix ι ι ℝ) {N : Ω → Matrix ι ι ℝ}
    (hN : ∀ i j, Measurable (fun p => N p i j)) (j : ℕ) (x : ι) :
    Measurable (fun p => traceTerm C (N p) j x) := by
  unfold traceTerm
  exact (measurable_matrix_pow
    (measurable_matrix_mul (fun i j => measurable_const (a := C i j)) hN) _ x x).const_mul _

private theorem measurable_tangentTerm (b : ℝ) (H C : Matrix ι ι ℝ)
    {N : Ω → Matrix ι ι ℝ} (hN : ∀ i j, Measurable (fun p => N p i j))
    {T : Ω → Config ι n} (hT : Measurable T) {z : Ω → ι → Amb n}
    (hz : Measurable z) (j : ℕ) (x : ι) :
    Measurable (fun p => tangentTerm b H C (N p) (T p) (z p) j x) := by
  unfold tangentTerm
  refine (Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun w _ =>
    Finset.measurable_sum _ fun w' _ => ?_).const_mul _
  have hM := measurable_matrix_mul (measurable_matrix_pow
    (fun i j => (measurable_matrix_mul (fun i j => measurable_const (a := C i j)) hN i j).neg) j)
    (fun i j => measurable_const (a := C i j)) w w'
  have h (i k : ι) := measurable_inner
    ((measurable_tang (measurable_spin hT i) (measurable_spin hT k)).const_smul (H i k))
    ((measurable_pi_apply i).comp hz)
  exact (hM.mul (h x w)).mul (h y w')

end MatrixTerms

theorem measurable_matAt (hV : Measurable V) (hq : Measurable q) (p₀ : Ω) (R : Finset G') (j : ℕ)
    (x : X.freeIn (st p₀) R) :
    Measurable (fun p => X.matAt (st p) R j x) := by
  classical
  let s : StepState n G G' := st p₀
  let A := X.walkA s R
  let C := X.walkC s R
  let T (p : Ω) : Config (X.freeIn s R) n := X.walkT (st p) R
  have hT : Measurable T := Measurable.of_eval fun y => measurable_parent X hV y
  have hN := measurable_chordMat A hT
  have hz : Measurable (fun p (y : X.freeIn s R) => X.coord (V p) (q p) y) :=
    Measurable.of_eval fun y => measurable_coord X hV hq y
  have hμ : Measurable (fun p (y : X.freeIn s R) => X.mu (st p) y) :=
    Measurable.of_eval fun y => measurable_mu X B m hq hV y
  exact (measurable_traceTerm C hN j x).add
    ((measurable_tangentTerm X.b A C hN hT hz j x).sub
      (measurable_tangentTerm X.b A C hN hT hμ j x))

theorem measurable_resAt (hV : Measurable V) (hq : Measurable q) (p₀ : Ω) (R : Finset G')
    (x : X.freeIn (st p₀) R) : Measurable (fun p => X.resAt (st p) R x) := by
  classical
  let s : StepState n G G' := st p₀
  let A := X.walkA s R
  let H := X.walkH s R
  let C := X.walkC s R
  let T (p : Ω) : Config (X.freeIn s R) n := X.walkT (st p) R
  have hT : Measurable T := Measurable.of_eval fun y => measurable_parent X hV y
  have hn := measurable_chordMat H hT
  have hn' := measurable_chordMat A hT
  let N (p : Ω) := chordMat H (T p)
  let N' (p : Ω) := chordMat A (T p)
  let t (z : Ω → X.freeIn s R → Amb n) (p : Ω) :=
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (z p x) (z p y) +
      ∑' j, (tangentTerm X.b H C (N p) (T p) (z p) j x -
        tangentTerm X.b A C (N' p) (T p) (z p) j x)
  have ht (z : Ω → X.freeIn s R → Amb n) (hz : Measurable z) : Measurable (t z) := by
    have h1 : Measurable (fun p => X.b / 2 *
        ∑ y, (H - A) x y * inner ℝ (z p x) (z p y)) :=
      (Finset.measurable_sum _ fun y _ => (measurable_inner
        ((measurable_pi_apply x).comp hz)
        ((measurable_pi_apply y).comp hz)).const_mul _).const_mul _
    have h2 : Measurable (fun p => ∑' j,
        (tangentTerm X.b H C (N p) (T p) (z p) j x -
          tangentTerm X.b A C (N' p) (T p) (z p) j x)) :=
      Measurable.tsum fun j => (measurable_tangentTerm X.b H C hn hT hz j x).sub
        (measurable_tangentTerm X.b A C hn' hT hz j x)
    exact h1.add h2
  have hz : Measurable (fun p (y : X.freeIn s R) => X.coord (V p) (q p) y) :=
    Measurable.of_eval fun y => measurable_coord X hV hq y
  have hμ : Measurable (fun p (y : X.freeIn s R) => X.mu (st p) y) :=
    Measurable.of_eval fun y => measurable_mu X B m hq hV y
  let E := X.free B m
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  let K := ((n : ℝ) - 1) / 2 *
    ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag (X.freeIn s R) kerOne (U 0) (j + 1) x) +
      ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag (X.freeIn s R)
        (windowCov X.prec X.T.dist E X.range v) (fun x y => -U v x y) (j + 1) x)
  have htr : Measurable (fun p => ∑' j, (traceTerm C (N p) j x - traceTerm C (N' p) j x)) :=
    Measurable.tsum fun j => (measurable_traceTerm C hn j x).sub
      (measurable_traceTerm C hn' j x)
  change Measurable (fun p => K + (∑' j, (traceTerm C (N p) j x - traceTerm C (N' p) j x)) +
    (t (fun p y => X.coord (V p) (q p) y) p - t (fun p y => X.mu (st p) y) p))
  exact (htr.const_add K).add ((ht _ hz).sub (ht _ hμ))

theorem measurable_matExp (hV : Measurable V) (hq : Measurable q) (p₀ : Ω)
    (j : Fin 3) (o : G') (P : Finset G') : Measurable (fun p => X.matExp (st p) j o P) := by
  classical
  change Measurable (fun p => ∑ R ∈ P.powerset, (-1) ^ (P \ R).card *
    ∑ x : X.freeIn (st p₀) R, if X.T.blockOf X.g X.T' x = o then
      if j = 2 then ∑' l, X.matAt (st p) R (l+2) x else X.matAt (st p) R j x else 0)
  refine Finset.measurable_sum _ fun R _ => (Finset.measurable_sum _ fun x _ => ?_).const_mul _
  by_cases hx : X.T.blockOf X.g X.T' x = o
  · by_cases hj : j = 2
    · simp only [hx, hj, ite_true]
      exact Measurable.tsum fun l => measurable_matAt X B m hV hq p₀ R (l+2) x
    · simp only [hx, hj, ite_true, ite_false]
      exact measurable_matAt X B m hV hq p₀ R j x
  · simp [hx]

theorem measurable_resExp (hV : Measurable V) (hq : Measurable q) (p₀ : Ω)
    (o : G') (P : Finset G') : Measurable (fun p => X.resExp (st p) o P) := by
  classical
  change Measurable (fun p => ∑ R ∈ P.powerset, (-1) ^ (P \ R).card *
    ∑ x : X.freeIn (st p₀) R, if X.T.blockOf X.g X.T' x = o then
      X.resAt (st p) R x else 0)
  refine Finset.measurable_sum _ fun R _ => (Finset.measurable_sum _ fun x _ => ?_).const_mul _
  by_cases hx : X.T.blockOf X.g X.T' x = o
  · simpa only [hx, ite_true] using measurable_resAt X B m hV hq p₀ R x
  · simp [hx]

end SigmaModel.ExpInvariant


