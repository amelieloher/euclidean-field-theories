module

public import SigmaModel.Proofs.Exp.Integrands.Fields
public import SigmaModel.Statements.Exp.Terms
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix factors for IntegrandBounded (L1458–L1463, L1598–L1634)

For fixed parents the tangent terms lie in a finite dimensional span of quadratic functions.
Absolute convergence on every tangent field implies that their sum belongs to the same span.
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable MeasureTheory
open scoped Matrix

section Span

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem bm_span {ι : Type*} [Finite ι] (g : ι → Ω → ℝ)
    (hg : ∀ i, BoundedMeasurable (g i)) {f : Ω → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range g)) : BoundedMeasurable f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | zero => exact const 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact (const a).mul hx

private theorem bm_span_tsum {ι : Type*} [Finite ι] (g : ι → Ω → ℝ)
    (hg : ∀ i, BoundedMeasurable (g i)) (f : ℕ → Ω → ℝ)
    (hf : ∀ j, f j ∈ Submodule.span ℝ (Set.range g))
    (hs : ∀ q, Summable fun j => f j q) :
    BoundedMeasurable (fun q => ∑' j, f j q) := by
  let S := Submodule.span ℝ (Set.range g)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  have hsum : HasSum f (fun q => ∑' j, f j q) := Pi.hasSum.mpr fun q => (hs q).hasSum
  have hmem : (fun q => ∑' j, f j q) ∈ S :=
    S.closed_of_finiteDimensional.mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun t => S.sum_mem fun j _ => hf j)
  exact bm_span g hg hmem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem bm_tangent (b : ℝ) (H C N : Matrix ι ι ℝ) (T : ι → Sph n)
    (z : Ω → ι → Amb n) (hz : ∀ y, BoundedMeasurable (fun q => z q y)) (j : ℕ) (x : ι) :
    BoundedMeasurable (fun q => tangentTerm b H C N T (z q) j x) := by
  let g (y w w' : ι) (q : Ω) :=
    inner ℝ (H x w • tang (T x : Amb n) (T w)) (z q x) *
      inner ℝ (H y w' • tang (T y : Amb n) (T w')) (z q y)
  have hg (y w w' : ι) : BoundedMeasurable (g y w w') :=
    ((const _).inner (hz x)).mul ((const _).inner (hz y))
  have he (y w w' : ι) : BoundedMeasurable (fun q =>
      ((-(C * N)) ^ j * C) w w' * g y w w' q) := (const _).mul (hg y w w')
  have hf : BoundedMeasurable (fun q =>
      ∑ y, ∑ w, ∑ w', ((-(C * N)) ^ j * C) w w' * g y w w' q) :=
    BoundedMeasurable.finsetSum Finset.univ fun y _ =>
      BoundedMeasurable.finsetSum Finset.univ fun w _ =>
        BoundedMeasurable.finsetSum Finset.univ fun w' _ => he y w w'
  convert (const (-(b / 2))).mul hf using 1
  funext q
  simp only [tangentTerm, g, mul_assoc]

private theorem bm_tangent_series (b : ℝ) (H C N : Matrix ι ι ℝ) (T : ι → Sph n)
    (z : Ω → ι → Amb n) (hz : ∀ y, BoundedMeasurable (fun q => z q y)) (k : ℕ) (x : ι)
    (hs : ∀ z : ι → Amb n, Summable fun j => |tangentTerm b H C N T z j x|) :
    BoundedMeasurable (fun q => ∑' j, tangentTerm b H C N T (z q) (j+k) x) := by
  let g (i : ι × ι × ι) (q : Ω) :=
    inner ℝ (H x i.2.1 • tang (T x : Amb n) (T i.2.1)) (z q x) *
      inner ℝ (H i.1 i.2.2 • tang (T i.1 : Amb n) (T i.2.2)) (z q i.1)
  have hg (i : ι × ι × ι) : BoundedMeasurable (g i) :=
    ((const _).inner (hz x)).mul ((const _).inner (hz i.1))
  let S := Submodule.span ℝ (Set.range g)
  have hmem (j : ℕ) : (fun q => tangentTerm b H C N T (z q) (j+k) x) ∈ S := by
    have he : (fun q => tangentTerm b H C N T (z q) (j+k) x) =
        (-(b / 2)) • ∑ y, ∑ w, ∑ w',
          (((-(C * N)) ^ (j+k) * C) w w') • g (y,w,w') := by
      funext q
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, tangentTerm, g, mul_assoc]
    rw [he]
    apply S.smul_mem
    exact S.sum_mem fun y _ => S.sum_mem fun w _ => S.sum_mem fun w' _ =>
      S.smul_mem _ (Submodule.subset_span ⟨(y,w,w'), rfl⟩)
  have hs' (q : Ω) : Summable (fun j => tangentTerm b H C N T (z q) (j+k) x) := by
    have hsum : Summable (fun j => tangentTerm b H C N T (z q) j x) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs (z q))
    exact (summable_nat_add_iff k).2 hsum
  exact bm_span_tsum g hg _ hmem hs'

end Span

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

open Classical in
theorem bm_walkSum (o : G') (P : Finset G')
    (f : (R : Finset G') → X.freeIn (⟨B, m, V, X.parent V⟩ : StepState n G G') R →
      Config G n → ℝ)
    (hf : ∀ R ⊆ P, ∀ x, BoundedMeasurable (f R x)) :
    BoundedMeasurable (fun q => X.walkSum ⟨B,m,V,q⟩ (fun R x => f R x q) o P) := by
  let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
  have h (R : Finset G') (hR : R ⊆ P) (x : X.freeIn s R) :
      BoundedMeasurable (fun q => if X.T.blockOf X.g X.T' x = o then f R x q else 0) := by
    by_cases hx : X.T.blockOf X.g X.T' x = o
    · simpa only [hx, ite_true] using hf R hR x
    · simpa only [hx, ite_false] using (const (Ω := Config G n) (0 : ℝ))
  change BoundedMeasurable (fun q => ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
    ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x q else 0)
  have hg (R : Finset G') (hR : R ∈ P.powerset) :
      BoundedMeasurable (fun q => (-1 : ℝ) ^ (P \ R).card *
        ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x q else 0) :=
    (const ((-1 : ℝ) ^ (P \ R).card)).mul
      (BoundedMeasurable.finsetSum (Finset.univ : Finset (X.freeIn s R))
        fun x _ => h R (Finset.mem_powerset.mp hR) x)
  exact BoundedMeasurable.finsetSum P.powerset hg

open Classical in
theorem bm_matAt (R : Finset G') (j : ℕ)
    (x : X.freeIn (⟨B,m,V,X.parent V⟩ : StepState n G G') R) :
    BoundedMeasurable (fun q => X.matAt ⟨B,m,V,q⟩ R j x) := by
  let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
  let H := X.walkA s R
  let C := X.walkC s R
  let T := X.walkT s R
  let N := chordMat H T
  exact (const (traceTerm C N j x)).add
    ((bm_tangent X.b H C N T (fun q y => X.coord V q y)
      (fun y => bounded_coord X V y) j x).sub
       (bm_tangent X.b H C N T (fun q y => X.mu ⟨B,m,V,q⟩ y)
        (fun y => bounded_mu X B m V y) j x))

private theorem bm_series_sum {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → ℝ) (g h : Ω → ℕ → ℝ) (hf : Summable f)
    (hg : ∀ q, Summable (g q)) (hh : ∀ q, Summable (h q))
    (hg' : BoundedMeasurable (fun q => ∑' j, g q j))
    (hh' : BoundedMeasurable (fun q => ∑' j, h q j)) :
    BoundedMeasurable (fun q => ∑' j, (f j + (g q j - h q j))) := by
  have he : (fun q => ∑' j, (f j + (g q j - h q j))) =
      fun q => (∑' j, f j) + ((∑' j, g q j) - (∑' j, h q j)) := by
    funext q
    rw [hf.tsum_add ((hg q).sub (hh q)), (hg q).tsum_sub (hh q)]
  rw [he]
  exact (const (∑' j, f j)).add (hg'.sub hh')

private theorem summable_shift_abs (f : ℕ → ℝ) (hf : Summable fun j => |f j|) (k : ℕ) :
    Summable (fun j => f (j+k)) := by
  have hs : Summable f := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hf)
  exact (summable_nat_add_iff k).2 hs

private theorem bm_matSeries_aux {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (H C N : Matrix ι ι ℝ) (T : ι → Sph n) (x : ι)
    (z w : Ω → ι → Amb n)
    (hz : ∀ y, BoundedMeasurable (fun q => z q y))
    (hw : ∀ y, BoundedMeasurable (fun q => w q y))
    (ht : Summable fun j => |traceTerm C N j x|)
    (hs : ∀ z, Summable fun j => |tangentTerm b H C N T z j x|) :
    BoundedMeasurable (fun q => ∑' j, (traceTerm C N (j+2) x +
      (tangentTerm b H C N T (z q) (j+2) x - tangentTerm b H C N T (w q) (j+2) x))) := by
  let f (j : ℕ) := traceTerm C N (j+2) x
  let g (q : Ω) (j : ℕ) := tangentTerm b H C N T (z q) (j+2) x
  let h (q : Ω) (j : ℕ) := tangentTerm b H C N T (w q) (j+2) x
  have hf : Summable f := summable_shift_abs (fun j => traceTerm C N j x) ht 2
  have hg (q : Ω) : Summable (g q) :=
    summable_shift_abs (fun j => tangentTerm b H C N T (z q) j x) (hs (z q)) 2
  have hh (q : Ω) : Summable (h q) :=
    summable_shift_abs (fun j => tangentTerm b H C N T (w q) j x) (hs (w q)) 2
  have hg' : BoundedMeasurable (fun q => ∑' j, g q j) :=
    bm_tangent_series b H C N T z hz 2 x hs
  have hh' : BoundedMeasurable (fun q => ∑' j, h q j) :=
    bm_tangent_series b H C N T w hw 2 x hs
  exact bm_series_sum f g h hf hg hh hg' hh'

open Classical in
theorem bm_matSeries (R : Finset G') (x : X.freeIn
    (⟨B,m,V,X.parent V⟩ : StepState n G G') R)
    (hs : let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
      let H := X.walkA s R
      let C := X.walkC s R
      let T := X.walkT s R
      (Summable fun j => |traceTerm C (chordMat H T) j x|) ∧
        ∀ z, Summable fun j => |tangentTerm X.b H C (chordMat H T) T z j x|) :
    BoundedMeasurable (fun q => ∑' j, X.matAt ⟨B,m,V,q⟩ R (j+2) x) := by
  let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
  exact bm_matSeries_aux X.b (X.walkA s R) (X.walkC s R)
    (chordMat (X.walkA s R) (X.walkT s R)) (X.walkT s R) x
    (fun q y => X.coord V q y) (fun q y => X.mu ⟨B,m,V,q⟩ y)
    (fun y => bounded_coord X V y) (fun y => bounded_mu X B m V y) hs.1 hs.2

omit [AddCommGroup G] in
private theorem bm_resField {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (H A C : Matrix ι ι ℝ) (T : ι → Sph n) (x : ι)
    (z : Config G n → ι → Amb n) (hz : ∀ y, BoundedMeasurable (fun q => z q y))
    (hH : ∀ v, Summable fun j => |tangentTerm b H C (chordMat H T) T v j x|)
    (hA : ∀ v, Summable fun j => |tangentTerm b A C (chordMat A T) T v j x|) :
    BoundedMeasurable (fun q => b / 2 * (∑ y, (H-A) x y * inner ℝ (z q x) (z q y)) +
      (∑' j, (tangentTerm b H C (chordMat H T) T (z q) j x -
        tangentTerm b A C (chordMat A T) T (z q) j x))) := by
  let N := chordMat H T
  let N' := chordMat A T
  have h₁ : BoundedMeasurable (fun q =>
      b / 2 * ∑ y, (H-A) x y * inner ℝ (z q x) (z q y)) :=
    (const _).mul (BoundedMeasurable.finsetSum Finset.univ fun y _ =>
      (const _).mul ((hz x).inner (hz y)))
  have h₂ := bm_tangent_series b H C N T z hz 0 x hH
  have h₃ := bm_tangent_series b A C N' T z hz 0 x hA
  simp only [add_zero] at h₂ h₃
  have hHs (q : Config G n) : Summable (fun j => tangentTerm b H C N T (z q) j x) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hH (z q))
  have hAs (q : Config G n) : Summable (fun j => tangentTerm b A C N' T (z q) j x) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hA (z q))
  have he (q : Config G n) : (∑' j, (tangentTerm b H C N T (z q) j x -
      tangentTerm b A C N' T (z q) j x)) =
      (∑' j, tangentTerm b H C N T (z q) j x) -
      (∑' j, tangentTerm b A C N' T (z q) j x) :=
    (hHs q).tsum_sub (hAs q)
  change BoundedMeasurable (fun q => _ + (∑' j,
    (tangentTerm b H C N T (z q) j x - tangentTerm b A C N' T (z q) j x)))
  simp only [he]
  exact h₁.add (h₂.sub h₃)

open Classical in
theorem bm_resAt (R : Finset G') (x : X.freeIn
    (⟨B,m,V,X.parent V⟩ : StepState n G G') R)
    (hs : let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
      ∀ residual : Bool,
        let H := if residual then X.walkH s R else X.walkA s R
        let C := X.walkC s R
        let T := X.walkT s R
        (Summable fun j => |traceTerm C (chordMat H T) j x|) ∧
          ∀ z, Summable fun j => |tangentTerm X.b H C (chordMat H T) T z j x|) :
    BoundedMeasurable (fun q => X.resAt ⟨B,m,V,q⟩ R x) := by
  let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
  let H := X.walkH s R
  let A := X.walkA s R
  let C := X.walkC s R
  let T := X.walkT s R
  have hc := bm_resField X.b H A C T x (fun q y => X.coord V q y)
    (fun y => bounded_coord X V y) (hs true).2 (hs false).2
  have hm := bm_resField X.b H A C T x (fun q y => X.mu ⟨B,m,V,q⟩ y)
    (fun y => bounded_mu X B m V y) (hs true).2 (hs false).2
  let E := X.free B m
  let W := fun v => windowCov X.prec X.T.dist E X.range v
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  let d := ((n : ℝ) - 1) / 2 *
    ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag (X.freeIn s R) kerOne (U 0) (j+1) x) +
      ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
        walkDiag (X.freeIn s R) (W v) (fun x y => -U v x y) (j+1) x)
  let t := ∑' j, (traceTerm C (chordMat H T) j x - traceTerm C (chordMat A T) j x)
  exact ((const d).add (const t)).add (hc.sub hm)

end SigmaModel.IntegrandBounded




