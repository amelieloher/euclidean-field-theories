module

public import YMFlow.M456.Proofs.QuadTransfer.WordSum
public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc11

/-!
# l.quadtransfer: the plaquette variables in the tree gauge are words

For a plaquette `Q` of `ℤ⁴` with its vertices in `Y_R = [-R,R]⁴` and `2R < L`, the holonomy of the rooted field
`U^♮ = rootedField 0 R U` around `Q` (13:189-201) is `U[0,x] U(Q) U[0,x]⁻¹`, `x` the corner of `Q`: a word in links of the
torus, all internal links of `Y_R`. So `F_{Q,ξ} = Fpxi 0 R Q ξ` (13:219) is the word sum
`-(1/N) Re tr (word · ξ)` (`fpxi_eq`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ}

/-! ## Paths of `ℤ⁴` stay in the box -/

theorem segL_box (z : Pt ℤ) (k : Dir) :
    ∀ f ∈ YMFlow.Lib.OneStep.segL (YMFlow.Lib.Graphs.offPt z k) k (z k),
      YMFlow.Lib.Graphs.Box z f.1.1 ∧ YMFlow.Lib.Graphs.Box z f.1.tgt := by
  intro f hf
  unfold YMFlow.Lib.OneStep.segL at hf
  have hoff : ∀ a : Dir, YMFlow.Lib.Graphs.offPt z k a = if (a : ℕ) < k then z a else 0 := fun a => rfl
  have hu : ∀ a : Dir, (unit k : Pt ℤ) a = if a = k then 1 else 0 := fun a => by
    simp [unit, Pi.single_apply]
  split_ifs at hf with ht
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at hj
    refine ⟨fun a => ?_, fun a => ?_⟩ <;>
      simp only [Link.tgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hoff, hu] <;>
      by_cases h1 : (a : ℕ) < k <;> by_cases h2 : a = k <;> simp [h1, h2] at * <;> omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at hj
    refine ⟨fun a => ?_, fun a => ?_⟩ <;>
      simp only [Link.tgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hoff, hu] <;>
      by_cases h1 : (a : ℕ) < k <;> by_cases h2 : a = k <;> simp [h1, h2] at * <;> omega

theorem pathL_box (z : Pt ℤ) :
    ∀ f ∈ YMFlow.Lib.OneStep.pathL z, YMFlow.Lib.Graphs.Box z f.1.1 ∧ YMFlow.Lib.Graphs.Box z f.1.tgt := by
  intro f hf
  simp only [YMFlow.Lib.OneStep.pathL, List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact segL_box z 0 f hf
  · exact segL_box z 1 f hf
  · exact segL_box z 2 f hf
  · exact segL_box z 3 f hf

/-! ## From the torus to `ℤ⁴` -/

theorem proj_smul (L : ℕ+) (k : ℤ) (x : Pt ℤ) : proj L (k • x) = (k : Torus L) • proj L x := by
  funext a; simp [proj]

theorem segPos_proj {G : Type} [Group G] (L : ℕ+) (U : Link (Torus L) → G) (p : Pt ℤ) (i : Dir) (k : ℕ) :
    segPos U (proj L p) i k = segPos (periodic L U) p i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [segPos, ih, periodic, projLink, Lib.Misc.proj_add, proj_smul, Lib.Misc.proj_unit]
    congr 3
    simp

theorem segNeg_proj {G : Type} [Group G] (L : ℕ+) (U : Link (Torus L) → G) (p : Pt ℤ) (i : Dir) (k : ℕ) :
    segNeg U (proj L p) i k = segNeg (periodic L U) p i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [segNeg, ih, periodic, projLink, sub_eq_add_neg, Lib.Misc.proj_add]
    congr 4
    funext a
    simp [proj, unit, Pi.single_apply]

theorem pathPt_proj (L : ℕ+) (o z : Pt ℤ) (k : ℕ) : pathPt (proj L o) z k = proj L (pathPt o z k) := by
  funext a
  simp only [pathPt, proj, Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [unit, Pi.single_apply]

theorem pathProd_proj {G : Type} [Group G] (L : ℕ+) (U : Link (Torus L) → G) (z : Pt ℤ) :
    pathProd U 0 z = YMFlow.Lib.OneStep.lval (periodic L U) (YMFlow.Lib.OneStep.pathL z) := by
  rw [← YMFlow.Lib.OneStep.pathProd_eq]
  have h0 : (0 : Pt (Torus L)) = proj L 0 := by funext a; simp [proj]
  rw [h0]
  unfold pathProd segProd
  simp only [pathPt_proj, segPos_proj, segNeg_proj]

/-- The tree gauge at a point of the cube: the product along the path from the root. -/
theorem torusTreeGauge_proj (L : ℕ+) (R : ℕ) (hL : 2 * R < (L : ℕ)) (U : Field (Torus L) (SU N)) (y : Pt ℤ)
    (hy : InCube 0 R y) : torusTreeGauge 0 R U (proj L y) = pathProd U 0 y := by
  have hz : (fun i => ((proj L y) i - (0 : Pt (Torus L)) i).valMinAbs) = y := by
    funext i
    have h1 := hy i
    simp only [sub_zero, Pi.zero_apply] at h1
    have hL' : (2 * R : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast hL
    simp only [proj, Pi.zero_apply, sub_zero]
    exact YMFlow.Lib.Torus.valMinAbs_intCast_of_mem (y i) (by rw [abs_le] at h1; omega)
      (by rw [abs_le] at h1; omega)
  unfold torusTreeGauge
  simp only [hz, if_pos hy]

/-- The signed links of the plaquette `Q` of `ℤ⁴`, in the order of the holonomy. -/
def plaqL (Q : Plaq ℤ) : List (Link ℤ × Bool) :=
  [((Q.1, Q.2.1.1), true), ((Q.1 + unit Q.2.1.1, Q.2.1.2), true), ((Q.1 + unit Q.2.1.2, Q.2.1.1), false),
    ((Q.1, Q.2.1.2), false)]

/-- The signed links of `U[0,x] U(Q) U[0,x]⁻¹`, `x` the corner of `Q`. -/
def rootL (Q : Plaq ℤ) : List (Link ℤ × Bool) :=
  YMFlow.Lib.OneStep.pathL Q.1 ++ plaqL Q ++ YMFlow.Lib.OneStep.invL (YMFlow.Lib.OneStep.pathL Q.1)

theorem hol_proj (L : ℕ+) (U : Field (Torus L) (SU N)) (Q : Plaq ℤ) :
    hol U (proj L Q.1, Q.2) = YMFlow.Lib.OneStep.lval (periodic L U) (plaqL Q) := by
  simp only [hol, YMFlow.Lib.OneStep.lval, plaqL, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, periodic, projLink, (@Lib.Misc.proj_add), Lib.Misc.proj_unit, if_true, Bool.false_eq_true, if_false,
    mul_assoc]

/-- **The rooted holonomy as a product along signed links.** -/
theorem hol_rooted (L : ℕ+) (R : ℕ) (hL : 2 * R < (L : ℕ)) (U : Field (Torus L) (SU N)) (Q : Plaq ℤ)
    (hQ : PlaqWithin (InCube 0 R) Q) :
    hol (rootedField 0 R U) (plaqAt 0 Q) = YMFlow.Lib.OneStep.lval (periodic L U) (rootL Q) := by
  have hc : InCube 0 R Q.1 := (hQ 0).1
  have hp : plaqAt (0 : Pt (Torus L)) Q = (proj L Q.1, Q.2) := by simp [plaqAt]
  rw [rootedField, hp, YMFlow.Lib.Misc.hol_gaugeAct]
  simp only [torusTreeGauge_proj L R hL U Q.1 hc, pathProd_proj, hol_proj, rootL,
    YMFlow.Lib.OneStep.lval_append, YMFlow.Lib.OneStep.lval_invL]

/-! ## Signed links as words of the torus -/

/-- The word of the torus of a list of signed links of `ℤ⁴`. -/
def tword (L : ℕ+) (l : List (Link ℤ × Bool)) : List (Letter (Link (Torus L)) N) :=
  l.map fun f => Letter.lnk (projLink L f.1) f.2

theorem coe_lval (L : ℕ+) (U : Field (Torus L) (SU N)) (l : List (Link ℤ × Bool)) :
    ((YMFlow.Lib.OneStep.lval (periodic L U) l : SU N) : Matrix (Fin N) (Fin N) ℂ) = weval (tword L l) U := by
  induction l with
  | nil => simp [YMFlow.Lib.OneStep.lval, tword, weval]
  | cons f l ih =>
    have e : YMFlow.Lib.OneStep.lval (periodic L U) (f :: l) =
        (if f.2 then periodic L U f.1 else (periodic L U f.1)⁻¹) * YMFlow.Lib.OneStep.lval (periodic L U) l := by
      simp [YMFlow.Lib.OneStep.lval]
    rw [e, show tword L (f :: l) = Letter.lnk (projLink L f.1) f.2 :: tword (N := N) L l from rfl, weval_cons,
      ← ih]
    obtain ⟨g, b⟩ := f
    cases b <;> simp [Letter.val, periodic, YMFlow.Lib.SUChart.coe_inv_SU]

/-! ## `F_{Q,ξ}` as a word sum -/

theorem inner_skewPart (M : Matrix (Fin N) (Fin N) ℂ) (ξ : Lie N) :
    inner ℝ (skewPart M) ξ = -(1 / (N : ℝ)) * (M * ξ.mat).trace.re := by
  rw [YMFlow.Lib.Misc.inner_eq]
  have hξ : star ξ.mat = -ξ.mat := Lib.Misc.skew ξ
  have htr : ξ.mat.trace = 0 := (ξ : ↥(lieSub N)).2.2
  have hs : (skewPart M).mat = (2⁻¹ : ℂ) • (M - star M) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (M - star M).trace)) • 1 := rfl
  have h1 : (star M * ξ.mat).trace.re = -(M * ξ.mat).trace.re := by
    have e : star M * ξ.mat = star (star ξ.mat * M) := by rw [star_mul, star_star]
    rw [e, show (star (star ξ.mat * M)).trace = star ((star ξ.mat * M).trace) from
      Matrix.trace_conjTranspose _, Complex.star_def, Complex.conj_re, hξ, Matrix.neg_mul,
      Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
  have h2 : ((skewPart M).mat * ξ.mat).trace.re = (M * ξ.mat).trace.re := by
    rw [hs, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.one_mul, htr, smul_zero, sub_zero, Matrix.sub_mul, Matrix.trace_sub,
      smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im, h1]
    simp
    ring
  rw [h2]
  ring

end YMFlow.M456.Proofs.QuadTransfer
