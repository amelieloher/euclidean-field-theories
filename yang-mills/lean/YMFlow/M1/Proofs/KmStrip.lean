module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.KmStrip.Quad
public import YMFlow.M1.Proofs.KmStrip.Shift
public import YMFlow.M1.Defs.Forms
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus13

/-!
# Statement 4.12 (KmStrip, note:879-888)

By Statement 4.10 `K_m` has summable rows (`summable_row`), so by Fact 2.1 `K_m(e,e')` is the Fourier
integral of `K̂_m` (`KmStrip.Inversion`); the contour is shifted to `k + ia`, `a_α = ±3ν`, in the strip
of Statement 4.11(d) (Fact 2.2(c); `KmStrip.Shift`), which gives `|K_m(e,e')| ≤ C e^{-3ν|e-e'|}`;
hence `‖K_m‖_ν ≤ ‖C‖` (`KmStrip.Sum`). The quadratic form bounds are those of 4.10, transported
from the symbols to the forms by Plancherel (`KmStrip.Quad`), with `c` smaller than all constants.
-/

public section

namespace YMFlow.M1.KmStrip

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt) →
    (_root_.YMFlow.Facts.Holo.CauchyStmt ∧ _root_.YMFlow.Facts.Holo.LimitStmt ∧
      _root_.YMFlow.Facts.Holo.ShiftStmt) →
    (_root_.YMFlow.Km.Stmt N ε K) → (_root_.YMFlow.Analytic.Stmt N ε K) →
      _root_.YMFlow.KmStrip.Stmt N ε K := by
  rintro N ε K ⟨hF, -, -⟩ ⟨-, -, hS⟩ hKm hA
  obtain ⟨hcls, c0, C0, hc0, hC0, hm⟩ := hKm
  obtain ⟨-, -, w₀, ρ, ν, C, -, -, -, -, hν, -, hAD, -⟩ := hA
  have hrow : ∀ m i, Summable fun f => |Kseq K.params m (0, i) f| := fun m i => by
    obtain ⟨η, ν', -, -, hν', hc⟩ := hcls m
    exact summable_row hν' hc _
  have hT : ∀ m, (Kseq K.params m).TransInv := fun m => by
    obtain ⟨η, ν', -, -, hν', hc⟩ := hcls m
    exact hc.transInv
  have hSy : ∀ m, (Kseq K.params m).IsSymm := fun m => by
    obtain ⟨η, ν', -, -, hν', hc⟩ := hcls m
    exact hc.isSymm
  have hdec : ∀ m, ∀ e e' : Link ℤ,
      |Kseq K.params m e e'| ≤ C * Real.exp (-(3 * ν * (ldist e e' : ℝ))) := fun m => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Kc, Kh, -, hhol, hb, hper, hK⟩ := hAD m
    exact decay hF hS (hT m) (hrow m) hν hhol (fun k hk => (hb k hk).2) hper (fun k => (hK k).1)
  have hC : 0 ≤ C := by
    have := hdec 0 (0, 0) (0, 0)
    have h2 : 0 < Real.exp (-(3 * ν * (ldist ((0 : Pt ℤ), (0 : Dir)) (0, 0) : ℝ))) := Real.exp_pos _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) h2
  have hw := fun m => Lib.Series.wnorm_le_of_decay hν hC (hdec m)
  have htop : ENNReal.ofReal C * (4 * Lib.Series.sgeo ν ^ 4) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top hν).ne))
  set B : ℝ := (ENNReal.ofReal C * (4 * Lib.Series.sgeo ν ^ 4)).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hBe : ENNReal.ofReal B = ENNReal.ofReal C * (4 * Lib.Series.sgeo ν ^ 4) := ENNReal.ofReal_toReal htop
  set c : ℝ := min (min 1 c0) (min C0⁻¹ (B + 1)⁻¹) with hc
  have hcpos : 0 < c := lt_min (lt_min one_pos hc0) (lt_min (inv_pos.2 hC0) (by positivity))
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcc0 : c ≤ c0 := (min_le_left _ _).trans (min_le_right _ _)
  have hcC0 : c ≤ C0⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hcB : c ≤ (B + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, ν, C, hcpos, hc1, hν, fun m => ⟨⟨hSy m, hT m, ?_, ?_⟩, hdec m⟩⟩
  · refine (hw m).trans ?_
    rw [← hBe]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : B + 1 ≤ c⁻¹ := by
      have := inv_anti₀ hcpos hcB
      rwa [inv_inv] at this
    linarith
  · intro A
    obtain ⟨-, -, hk, -⟩ := hm m
    have hq := quad_bounds hF (hT m) (hrow m) (hT 0) (hrow 0) (c := c0) (C := C0) (fun k hk0 => by
      have h0 : (Kseq K.params 0).symbolK k = symbolK0 k := by
        ext i i'; exact Lib.Torus.symbolK_curl_eq k i i'
      rw [h0]
      exact ⟨(hk k hk0).1, (hk k hk0).2.1⟩) A
    have hq0 : (Kseq K.params 0).quad A = curlSq A := curlKern_quad A
    rw [hq0] at hq
    have hn := Lib.Resolvent.curlSq_nonneg A
    have h1 : C0 ≤ c⁻¹ := by
      have := inv_anti₀ hcpos hcC0
      rwa [inv_inv] at this
    constructor
    · nlinarith [hq.1]
    · nlinarith [hq.2]

end YMFlow.M1.KmStrip
