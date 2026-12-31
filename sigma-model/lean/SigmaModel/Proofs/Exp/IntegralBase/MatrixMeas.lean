module

public import SigmaModel.Proofs.Exp.IntegralBase.MeasEnergy
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Measurable matrix-walk exponents of SelectionIntegralBase, L1458–L1463. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open MeasureTheory
open scoped Matrix

section MatrixFields

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem mulEntries {A B : Ω → Matrix I I ℝ}
    (hA : ∀ x y, Measurable fun z => A z x y) (hB : ∀ x y, Measurable fun z => B z x y)
    (x y : I) : Measurable fun z => (A z * B z) x y := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun i _ => (hA x i).mul (hB i y)

private theorem powEntries {A : Ω → Matrix I I ℝ}
    (hA : ∀ x y, Measurable fun z => A z x y) (j : ℕ) (x y : I) :
    Measurable fun z => (A z ^ j) x y := by
  induction j generalizing x y with
  | zero => simp [pow_zero]
  | succ j ih =>
    simp only [pow_succ]
    exact mulEntries ih hA x y

omit [Fintype I] [DecidableEq I] in
private theorem chordEntries {n : ℕ} (H : Matrix I I ℝ) (T : Ω → I → Sph n)
    (hT : ∀ x, Measurable fun z => (T z x : Amb n)) (x y : I) :
    Measurable fun z => chordMat H (T z) x y :=
  (measurable_const (a := -H x y / 2)).mul (((hT x).sub (hT y)).norm.pow_const 2)

private theorem traceMeas (C : Matrix I I ℝ) (N : Ω → Matrix I I ℝ)
    (hN : ∀ x y, Measurable fun z => N z x y) (j : ℕ) (x : I) :
    Measurable fun z => traceTerm C (N z) j x :=
by
  have hmul (x y : I) : Measurable fun z => (C * N z) x y :=
    mulEntries (A := fun _ => C) (fun _ _ => measurable_const) hN x y
  exact (measurable_const (a := (-1 : ℝ)^j/(2*(j+1 : ℝ)))).mul
    (powEntries hmul (j+1) x x)

private theorem tangentMeas {n : ℕ} (b : ℝ) (H C : Matrix I I ℝ)
    (N : Ω → Matrix I I ℝ) (T : Ω → I → Sph n) (v : Ω → I → Amb n)
    (hN : ∀ x y, Measurable fun z => N z x y)
    (hT : ∀ x, Measurable fun z => (T z x : Amb n))
    (hv : ∀ x, Measurable fun z => v z x) (j : ℕ) (x : I) :
    Measurable fun z => tangentTerm b H C (N z) (T z) (v z) j x := by
  have hM (w w' : I) :
      Measurable fun z => ((-(C * N z)) ^ j * C) w w' :=
    by
      have hmul (x y : I) : Measurable fun z => (C * N z) x y :=
        mulEntries (A := fun _ => C) (fun _ _ => measurable_const) hN x y
      have hneg (x y : I) : Measurable fun z => (-(C * N z)) x y := (hmul x y).neg
      exact mulEntries (B := fun _ => C) (powEntries hneg j)
        (fun _ _ => measurable_const) w w'
  have hi (a b : I) : Measurable fun z =>
      inner ℝ (H a b • tang (T z a : Amb n) (T z b)) (v z a) := by
    unfold tang
    exact ((measurable_const (a := H a b)).smul ((hT b).sub
      (((hT a).inner (𝕜 := ℝ) (hT b)).smul (hT a)))).inner (𝕜 := ℝ) (hv a)
  unfold tangentTerm
  apply (measurable_const (a := -(b/2))).mul
  apply Finset.measurable_sum
  intro y hy
  apply Finset.measurable_sum
  intro w hw
  exact Finset.measurable_sum _ fun w' _ => ((hM w w').mul (hi x w)).mul (hi y w')

end MatrixFields

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)
    (B : Finset G') (m : Finset (Mark G G')) (hu : 0 < X.u) (hK : 0 < X.Kc)
    (R : Finset G')

local notation "s" => state V q B m
local notation "s₀" => fun z => state V q B m z

include hV hq hu hK in
theorem matAt (z₀ : Ω) (j : ℕ) (x : X.freeIn (s₀ z₀) R) :
    Measurable fun z => X.matAt (s z) R j x := by
  classical
  let s₁ := s₀ z₀
  let A := X.walkA s₁ R
  let C := X.walkC s₁ R
  let T := fun z (x : X.freeIn s₁ R) => X.parent (V z) x
  let N := fun z => chordMat A (T z)
  have hT (x : X.freeIn s₁ R) : Measurable fun z => (T z x : Amb n) := parent X V hV x
  have hN := chordEntries A T hT
  have hcoord (x : X.freeIn s₁ R) := coord X V q hV hq x
  have hmu (x : X.freeIn s₁ R) := meanField X V q hV hq B m hu hK x
  exact (traceMeas C N hN j x).add
    ((tangentMeas X.b A C N T _ hN hT hcoord j x).sub
      (tangentMeas X.b A C N T _ hN hT hmu j x))

include hV hq hu hK in
theorem resAt (z₀ : Ω) (x : X.freeIn (s₀ z₀) R) :
    Measurable fun z => X.resAt (s z) R x := by
  classical
  let s₁ := s₀ z₀
  let H := X.walkH s₁ R
  let A := X.walkA s₁ R
  let C := X.walkC s₁ R
  let T := fun z (x : X.freeIn s₁ R) => X.parent (V z) x
  let N := fun z => chordMat H (T z)
  let N' := fun z => chordMat A (T z)
  have hT (x : X.freeIn s₁ R) : Measurable fun z => (T z x : Amb n) := parent X V hV x
  have hN := chordEntries H T hT
  have hN' := chordEntries A T hT
  have ht (v : Ω → X.freeIn s₁ R → Amb n) (hv : ∀ x, Measurable fun z => v z x) :
      Measurable fun z => X.b/2 * ∑ y, (H-A) x y * inner ℝ (v z x) (v z y) +
        ∑' j, (tangentTerm X.b H C (N z) (T z) (v z) j x -
          tangentTerm X.b A C (N' z) (T z) (v z) j x) := by
    apply Measurable.add
    · exact (measurable_const (a := X.b/2)).mul (Finset.measurable_sum _ fun y _ =>
        (measurable_const (a := (H-A) x y)).mul ((hv x).inner (𝕜 := ℝ) (hv y)))
    · exact Measurable.tsum fun j =>
        (tangentMeas X.b H C N T v hN hT hv j x).sub
          (tangentMeas X.b A C N' T v hN' hT hv j x)
  have htrace : Measurable fun z => ∑' j, (traceTerm C (N z) j x -
      traceTerm C (N' z) j x) :=
    Measurable.tsum fun j => (traceMeas C N hN j x).sub (traceMeas C N' hN' j x)
  have hcoord (x : X.freeIn s₁ R) := coord X V q hV hq x
  have hmu (x : X.freeIn s₁ R) := meanField X V q hV hq B m hu hK x
  let D₀ : ℝ := ((n : ℝ)-1)/2 *
    ((∑' j : ℕ, (-1 : ℝ)^j/(j+1) * walkDiag (X.freeIn s₁ R) kerOne
      (windowDefect X.prec X.T.dist (X.free B m) X.range 0) (j+1) x) +
    ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
      walkDiag (X.freeIn s₁ R) (windowCov X.prec X.T.dist (X.free B m) X.range v)
        (fun x y => -windowDefect X.prec X.T.dist (X.free B m) X.range v x y) (j+1) x)
  unfold StepOn.resAt
  exact ((measurable_const (a := D₀)).add htrace).add ((ht _ hcoord).sub (ht _ hmu))

include hV hq hu hK in
theorem matExp (z₀ : Ω) (j : Fin 3) (o : G') (P : Finset G') :
    Measurable fun z => X.matExp (s z) j o P := by
  classical
  unfold StepOn.matExp StepOn.walkSum
  apply Finset.measurable_sum
  intro R hR
  apply (measurable_const (a := (-1 : ℝ)^(P \ R).card)).mul
  apply (Finset.measurable_sum (Finset.univ : Finset (X.freeIn (s₀ z₀) R)))
  intro x hx
  by_cases ho : X.T.blockOf X.g X.T' x = o
  · simp only [ite_eq_left ho]
    by_cases hj : j = 2
    · simp only [ite_eq_left hj]
      exact Measurable.tsum fun l => matAt X V q hV hq B m hu hK R z₀ (l+2) x
    · simpa only [ite_eq_right hj] using matAt X V q hV hq B m hu hK R z₀ j.val x
  · simp [ho]

include hV hq hu hK in
theorem resExp (z₀ : Ω) (o : G') (P : Finset G') :
    Measurable fun z => X.resExp (s z) o P := by
  classical
  unfold StepOn.resExp StepOn.walkSum
  apply Finset.measurable_sum
  intro R hR
  apply (measurable_const (a := (-1 : ℝ)^(P \ R).card)).mul
  apply (Finset.measurable_sum (Finset.univ : Finset (X.freeIn (s₀ z₀) R)))
  intro x hx
  by_cases ho : X.T.blockOf X.g X.T' x = o
  · simpa only [ite_eq_left ho] using resAt X V q hV hq B m hu hK R z₀ x
  · simp [ho]

end SigmaModel.IntegralBase.MeasFields




