module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.SeparatedTest.Cov
public import YMFlow.M456.Proofs.SeparatedTest.Geometry
public import YMFlow.M456.Proofs.SeparatedTest.Smooth
public import YMFlow.M456.Proofs.SeparatedTest.SUBound
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.XR1
public import YMFlow.Lib.Torus.Torus01

/-!
# l.separatedtest, helper: the test function `F̃` (13:400-404)

`F̃ = (2n)⁻¹ |Σ_{y∈Y} Z_{(y,pl)}|²` in the tree gauge of the cube of radius `s` around `w`: a function of the links
of that cube (`DependsOn`), smooth (`IsCk ∞`), gauge invariant (x.sixth: a gauge transformation conjugates all
`Z_p` by `g(w)`). In the coordinates `f_{(y,b)} = Z_{(y,pl)} · u_b` of the tree gauge of the larger cube of
radius `r` it is the function `tF` of the transfer (Parseval), and `tP = ½|Z_{q₀}|² = (α/2)|pr U(p)|²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ} {L : ℕ+}

/-- `F̃ = (2n)⁻¹ |Σ_{y∈Y} Z_{(y,pl)}|²`, `Z` in the tree gauge of the cube of radius `s` around `w`. -/
def tFt (α : ℝ) (w : Pt (Torus L)) (s a n : ℕ) (U : Field (Torus L) (SU N)) : ℝ :=
  (2 * n : ℝ)⁻¹ * ‖∑ y ∈ Lib.Torus.cubeN a, rootedPlaq α w s U (plaqAt w (y, plane12))‖ ^ 2

/-- The coordinates `f_{(y,b)} = Z_{(y,pl)} · u_b` in the tree gauge of the cube of radius `r`. -/
def fZ (α : ℝ) (w : Pt (Torus L)) (r : ℕ) (p : Pt ℤ × LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  inner ℝ (rootedPlaq α w r U (plaqAt w (p.1, plane12))) (lieBasis N p.2)

/-- The index sets `Y × {b}`. -/
def sY (a : ℕ) (b : LieIdx N) : Finset (Pt ℤ × LieIdx N) := Lib.Torus.cubeN a ×ˢ {b}

/-- The indices `(q₀, b)`. -/
def iz (Rb : ℕ) (b : LieIdx N) : Pt ℤ × LieIdx N := (-eR Rb, b)

theorem plaqWithin_Ys {a s : ℕ} (h : a + 1 ≤ s) {y : Pt ℤ} (hy : y ∈ Lib.Torus.cubeN a) :
    PlaqWithin (InCube 0 s) (y, plane12) :=
  plaqWithin_box fun k => by
    have := mem_Ycube.1 hy k
    have : ((a : ℤ) + 1) ≤ s := by exact_mod_cast h
    linarith

theorem tFt_dependsOn (α : ℝ) (w : Pt (Torus L)) {s a : ℕ} (n : ℕ) (h : a + 1 ≤ s) :
    DependsOn (tFt (N := N) α w s a n) (linksWithin (InCubeT w s)) := by
  intro U U' hU
  unfold tFt
  rw [Finset.sum_congr rfl fun y hy => rootedPlaq_congr α w (plaqWithin_Ys h hy) hU]

theorem tFt_isCk (α : ℝ) (w : Pt (Torus L)) (s a n : ℕ) (X : Finset (Link (Torus L))) :
    IsCk ∞ (tFt (N := N) α w s a n) X :=
  isCk_of_smooth (fun _ _ hΦ => contDiff_const.mul
    ((ContDiff.sum fun _ _ => contDiff_rootedPlaq hΦ α w s _).norm_sq ℝ)) X

/-- `Ad_V` as an additive map. -/
private def adAdd (V : SU N) : Lie N →+ Lie N :=
  AddMonoidHom.mk' (adSU V) (Lib.SUChart.adSU_add V)

theorem tFt_gaugeInv (hT : M456.Sixth.TreeClaims N) (α : ℝ) (w : Pt (Torus L)) {s a : ℕ} (n : ℕ)
    (h1 : 1 ≤ s) (h4 : 4 * s < (L : ℕ)) (h : a + 1 ≤ s) : GaugeInv (tFt (N := N) α w s a n) := by
  intro g U
  unfold tFt
  have e : ∀ y ∈ Lib.Torus.cubeN a, rootedPlaq α w s (gaugeAct g U) (plaqAt w (y, plane12)) =
      adAdd (g w) (rootedPlaq α w s U (plaqAt w (y, plane12))) :=
    fun y hy => (hT.1 L w s h1 h4).2.1 α g U (y, plane12) (plaqWithin_Ys h hy)
  rw [Finset.sum_congr rfl e, ← map_sum]
  show _ * ‖adSU (g w) _‖ ^ 2 = _
  rw [Lib.SUChart.norm_adSU]

/-- `F̃` in the coordinates of the tree gauge of the larger cube (Parseval, and x.sixth: the variables do not
depend on the radius). -/
theorem tFt_eq (hT : M456.Sixth.TreeClaims N) (α : ℝ) (w : Pt (Torus L)) {s r a : ℕ} (n : ℕ)
    (h1 : 1 ≤ s) (hsr : s ≤ r) (h4 : 4 * r < (L : ℕ)) (h : a + 1 ≤ s) (U : Field (Torus L) (SU N)) :
    tFt α w s a n U = tF (fZ α w r) (sY a) n U := by
  have h4s : 4 * s < (L : ℕ) := by omega
  have hr : ∀ y ∈ Lib.Torus.cubeN a, rootedPlaq α w r U (plaqAt w (y, plane12)) =
      rootedPlaq α w s U (plaqAt w (y, plane12)) :=
    fun y hy => ((hT.1 L w s h1 h4s).2.2.1 r α U hsr h4).2 _ (plaqWithin_Ys h hy)
  unfold tFt tF
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : lin (fZ α w r) (sY a b) 1 U =
      inner ℝ (∑ y ∈ Lib.Torus.cubeN a, rootedPlaq α w s U (plaqAt w (y, plane12))) (lieBasis N b) := by
    unfold lin sY fZ
    rw [Finset.sum_product, sum_inner]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_singleton, Pi.one_apply, one_mul, hr y hy]
  rw [e, real_inner_comm (lieBasis N b)]

/-- `tP = ½|Z_{q₀}|² = (α/2)|pr U(p)|²`. -/
theorem tP_eq {α : ℝ} (hα : 0 ≤ α) (Rb r : ℕ) (U : Field (Torus L) (SU N)) :
    tP (fZ α (wpt L Rb) r) (iz Rb) U = α / 2 * ‖skewPart (mat (hol U (plaq0 L)))‖ ^ 2 := by
  have e1 : ∀ b : LieIdx N, lin (fZ α (wpt L Rb) r) {iz Rb b} 1 U =
      inner ℝ (rootedPlaq α (wpt L Rb) r U (plaq0 L)) (lieBasis N b) := by
    intro b
    rw [lin_single]
    unfold fZ iz
    rw [show ((-eR Rb, plane12) : Plaq ℤ) = q0 Rb from rfl, plaqAt_q0]
  unfold tP
  simp only [e1]
  have e2 : ∑ b, inner ℝ (rootedPlaq α (wpt L Rb) r U (plaq0 L)) (lieBasis N b) *
      inner ℝ (rootedPlaq α (wpt L Rb) r U (plaq0 L)) (lieBasis N b) =
      ‖rootedPlaq α (wpt L Rb) r U (plaq0 L)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (lieBasis N b)]
  rw [e2]
  unfold rootedPlaq rootedField
  rw [Lib.Misc.hol_gaugeAct, skewPart_conj, norm_smul, Lib.SUChart.norm_adSU, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hα]
  ring

theorem continuous_fZ (α : ℝ) (w : Pt (Torus L)) (r : ℕ) (p : Pt ℤ × LieIdx N) :
    Continuous (fZ α w r p) :=
  (Lib.Graphs.continuous_rootedPlaq α w r _).inner continuous_const

end YMFlow.M456.Proofs.SeparatedTest
