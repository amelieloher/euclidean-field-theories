module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Misc.Misc27

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.Core`
- `YMFlow.M1.Proofs.Byparts.Geom`
- `YMFlow.M1.Proofs.Byparts.MatBound`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.Taylor.Phi`
- `YMFlow.M1.Proofs.Hessian.Meas`
- `YMFlow.M1.Proofs.Byparts.Ident`
- `YMFlow.M1.Proofs.Chessboard.PullComp`
- `YMFlow.M1.Proofs.Chessboard.Axis`
- `YMFlow.M1.Proofs.Chessboard.Support`
- `YMFlow.M1.Proofs.Chessboard.Iterate`
- `YMFlow.M1.Proofs.Tail.Hol`
- `YMFlow.M1.Proofs.Chessboard.Concrete`
- `YMFlow.M1.Proofs.Covariance.Decay`
- `YMFlow.M1.Proofs.F2_1`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- `exp(log V) = V` for `V = exp(s(A + B t)) exp(-sA)` near `t₀` when `B t₀ = 0` and `B` is continuous. -/
theorem eventually_exp_logExp (hS : Facts.SU.Stmt N) {E : Type} [TopologicalSpace E] (B : E → Lie N)
    (t₀ : E) (hB : ContinuousAt B t₀) (hB0 : B t₀ = 0) (s : ℝ) (A : Lie N) :
    ∀ᶠ t in nhds t₀, expSU (logExp s A (B t)) =
      expSU (s • (A + B t)) * expSU (-(s • A)) := by
  by_cases hN : N < 2
  · haveI := YMFlow.Lib.SUChart.subsingleton_lie hN
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Subsingleton.elim (logExp s A (B t)) 0, YMFlow.Lib.SUChart.expSU_zero', Subsingleton.elim (s • (A + B t)) (s • A),
      YMFlow.Lib.SUChart.expSU_mul_neg]
  · obtain ⟨c₁, hc⟩ := (hS (by omega)).2.2.2.2.2.1
    have hV : ContinuousAt (fun t => expSU (s • (A + B t)) * expSU (-(s • A))) t₀ :=
      ((YMFlow.Lib.SUChart.continuous_expSU.continuousAt.comp
        ((continuousAt_const.add hB).const_smul s))).mul continuousAt_const
    have h0 : absSU (expSU (s • (A + B t₀)) * expSU (-(s • A))) < c₁ := by
      rw [hB0, add_zero, YMFlow.Lib.SUChart.expSU_mul_neg, YMFlow.Lib.SUChart.absSU_one' (by omega)]
      exact hc.1
    have hev := (continuous_absSU.continuousAt.comp hV).eventually_lt continuousAt_const
      (by simpa using h0)
    filter_upwards [hev] with t ht
    exact (hc.2.2.1 _ ht).2.1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
variable {N : ℕ}
variable {p : BlockParams} {Lc Lf : ℕ+} {Kk : Kern}

theorem jmapT_eq_inv (e : FreeT p.b Lf) (f : Link (Torus Lc)) :
    jmapT p Lc Lf Kk e.1 f =
      ∑ e' : FreeT p.b Lf, (stepMatT p Lc Lf Kk)⁻¹ e e' * TbT p Lc Lf f e'.1 := by
  unfold jmapT
  rw [YMFlow.Lib.Taylor.sum_free (p := p) _ (fun e' he' => by simp [gammaT, he'])]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp [gammaT, e.2, e'.2]

/-- `⟪P_{e'}, w⟫ = (M(x_w - J B_w))_{e'}`. -/
theorem inner_Pfield (hPD : (stepMatT p Lc Lf Kk).PosDef) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT p.b e → A e = 0) (e' : FreeT p.b Lf)
    (w : Lie N) :
    inner ℝ (YMFlow.Lib.Taylor.Pfield p Lc Lf Kk A B e'.1) w =
      (stepMatT p Lc Lf Kk *ᵥ fun e'' : FreeT p.b Lf =>
        inner ℝ (A e''.1) w - ∑ f, jmapT p Lc Lf Kk e''.1 f * inner ℝ (B f) w) e' := by
  have hinv : stepMatT p Lc Lf Kk * (stepMatT p Lc Lf Kk)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)
  have hT : ∀ f, ∑ e'' : FreeT p.b Lf, stepMatT p Lc Lf Kk e' e'' * jmapT p Lc Lf Kk e''.1 f =
      TbT p Lc Lf f e'.1 := by
    intro f
    simp only [jmapT_eq_inv, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, hinv, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [YMFlow.Lib.Taylor.Pfield_eq hPD A B hA, inner_sub_left, sum_inner, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, Matrix.mulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← hT f, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e'' _ => by ring

/-- `c ‖P_{e'}‖ ≤ ‖A‖₂ + ‖(Σ_f |J(·,f)| ‖B_f‖)‖₂`. -/
theorem norm_Pfield_le (hPD : (stepMatT p Lc Lf Kk).PosDef) {c : ℝ} (hc : 0 < c)
    (hcM : ∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((stepMatT p Lc Lf Kk)⁻¹ *ᵥ y))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT p.b e → A e = 0) (e' : FreeT p.b Lf) :
    c * ‖YMFlow.Lib.Taylor.Pfield p Lc Lf Kk A B e'.1‖ ≤
      √(∑ e'' : FreeT p.b Lf, ‖A e''.1‖ ^ 2) +
        √(∑ e'' : FreeT p.b Lf, (∑ f, |jmapT p Lc Lf Kk e''.1 f| * ‖B f‖) ^ 2) := by
  set P := YMFlow.Lib.Taylor.Pfield p Lc Lf Kk A B e'.1
  set w : Lie N := ‖P‖⁻¹ • P
  have hw : ‖w‖ ≤ 1 := by
    rcases eq_or_ne P 0 with h0 | h0
    · simp [w, h0]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hPw : ‖P‖ = inner ℝ P w := by
    simp only [w, inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖P‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  set a : FreeT p.b Lf → ℝ := fun e'' => inner ℝ (A e''.1) w
  set j : FreeT p.b Lf → ℝ := fun e'' => ∑ f, jmapT p Lc Lf Kk e''.1 f * inner ℝ (B f) w
  have hz : inner ℝ P w = (stepMatT p Lc Lf Kk *ᵥ (a - j)) e' := inner_Pfield hPD A B hA e' w
  have hM := mulVec_sq_le ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit) hc hcM (a - j)
  set y := stepMatT p Lc Lf Kk *ᵥ (a - j)
  have h1 : c * √(y ⬝ᵥ y) ≤ √((a - j) ⬝ᵥ (a - j)) := by
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt hM
  have ha : ∀ e'', |a e''| ≤ ‖A e''.1‖ := fun e'' =>
    (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hj : ∀ e'', |j e''| ≤ ∑ f, |jmapT p Lc Lf Kk e''.1 f| * ‖B f‖ := by
    intro e''
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  calc c * ‖P‖ = c * y e' := by rw [hPw, hz]
    _ ≤ c * √(y ⬝ᵥ y) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_le_sqrt_dot y e')) hc.le
    _ ≤ √(a ⬝ᵥ a) + √(j ⬝ᵥ j) := h1.trans (sqrt_dot_sub_le a j)
    _ ≤ _ := add_le_add (sqrt_dot_le_of_abs ha) (sqrt_dot_le_of_abs hj)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

theorem norm_Pfield_crude {N : ℕ} {p : BlockParams} {Lc Lf : ℕ+} {Kk : Kern}
    (hPD : (stepMatT p Lc Lf Kk).PosDef) {c : ℝ} (hc : 0 < c)
    (hcM : ∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((stepMatT p Lc Lf Kk)⁻¹ *ᵥ y))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT p.b e → A e = 0) (e' : FreeT p.b Lf) {Col : ℝ}
    (hCol : ∀ f, ∑ e'' : FreeT p.b Lf, |jmapT p Lc Lf Kk e''.1 f| ≤ Col) :
    c * ‖YMFlow.Lib.Taylor.Pfield p Lc Lf Kk A B e'.1‖ ≤ ∑ e'' : FreeT p.b Lf, ‖A e''.1‖ + Col * ∑ f, ‖B f‖ := by
  refine (norm_Pfield_le hPD hc hcM A B hA e').trans
    (add_le_add (sqrt_sum_sq_le _ _ fun _ => norm_nonneg _) ?_)
  refine (sqrt_sum_sq_le _ _ fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_comm]
  calc ∑ f, ∑ e'' : FreeT p.b Lf, |jmapT p Lc Lf Kk e''.1 f| * ‖B f‖
      = ∑ f, (∑ e'' : FreeT p.b Lf, |jmapT p Lc Lf Kk e''.1 f|) * ‖B f‖ := by
        simp [Finset.sum_mul]
    _ ≤ ∑ f, Col * ‖B f‖ :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (hCol f) (norm_nonneg _)
    _ = Col * ∑ f, ‖B f‖ := by rw [Finset.mul_sum]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {ε : ℝ}

/-- `(T̄A)_{(0,i)}` depends only on the links of the ball (it is the derivative of `q_i`). -/
theorem Tbar_local (K : Construction N ε) (i : Dir) (A A' : Field ℤ (Lie N))
    (h : ∀ g ∈ YMFlow.Lib.Taylor.XB K, A g = A' g) :
    Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i) = Tbar K.b K.r K.R₀ K.ψ A' ((0 : Pt ℤ), i) := by
  have e1 := K.q_deriv i A
  have e2 := K.q_deriv i A'
  have hfun : (fun t : ℝ => fun s u : Fin N =>
      ((K.q i (expField (t • A)) : SU N) : Matrix (Fin N) (Fin N) ℂ) s u) =
      fun t : ℝ => fun s u : Fin N =>
      ((K.q i (expField (t • A')) : SU N) : Matrix (Fin N) (Fin N) ℂ) s u := by
    funext t
    have : K.q i (expField (t • A)) = K.q i (expField (t • A')) :=
      K.q_local i _ _ (fun f hf => by
        simp [expField, h f (YMFlow.Lib.Taylor.mem_ballLinks_of_ldist hf)])
    rw [this]
  rw [hfun] at e1
  have := e1.unique e2
  refine Subtype.ext ?_
  ext s u
  exact congrFun (congrFun this s) u

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem continuous_Up (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Continuous fun U : Field (Torus (F.side m)) (SU N) => YMFlow.Lib.Graphs.Up S U V :=
  YMFlow.Lib.Graphs.continuous_tgauge (F.side_succ hm1) (S.g V)

theorem measurable_chi (hL : LogRadius N c₁) (hχ : Continuous χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Measurable fun U => S.chi U V :=
  (measurable_chiHat hL hχ S).comp (continuous_Up S V).measurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem coordGrad_fz {b : ℕ} {L Lc : ℕ+}
    (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
    {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0) (e' : FreeT b L) :
    coordGrad (fun A' => f A' B) A e'.1 = coordGrad (fz b f B) A e'.1 := by
  unfold coordGrad fz
  congr 2
  funext X
  rw [YMFlow.Lib.Graphs.zeroTree_eq_self]
  intro e he
  have hne : e ≠ e'.1 := fun h => e'.2 (h ▸ he)
  simp [atLink, hA e he, hne]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {R : Type} [CommRing R]

theorem apply_sub_unit_false {Φ : Sym R} (hΦ : Φ.perm = 1) (w : Pt R) {j : Dir}
    (h : Φ.flip j = false) : Φ.apply (w - YMFlow.unit j) = Φ.apply w - YMFlow.unit j := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, YMFlow.unit, Pi.sub_apply, Pi.single_eq_same,
      YMFlow.Lib.Taylor.sgn_false h]
    ring
  · simp [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, YMFlow.unit, hk]

theorem apply_sub_unit_true {Φ : Sym R} (hΦ : Φ.perm = 1) (w : Pt R) {j : Dir}
    (h : Φ.flip j = true) : Φ.apply (w - YMFlow.unit j) = Φ.apply w + YMFlow.unit j := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, YMFlow.unit, Pi.sub_apply, Pi.single_eq_same,
      YMFlow.Lib.Taylor.sgn_true h, Pi.add_apply]
    ring
  · simp [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, YMFlow.unit, hk]

theorem apply_comp1 {Θ Φ : Sym R} (hΘ : Θ.perm = 1) (hΦ : Φ.perm = 1) (w : Pt R) :
    (comp1 Θ Φ).apply w = Φ.apply (Θ.apply w) := by
  funext k
  have hs : (comp1 Θ Φ).sgn k = Φ.sgn k * Θ.sgn k := by
    by_cases h1 : Θ.flip k <;> by_cases h2 : Φ.flip k <;> simp [comp1, Sym.sgn, h1, h2]
  simp only [Sym.apply, hs, hΘ, hΦ, YMFlow.Lib.Torus.perm_one_symm]
  have hsh : (comp1 Θ Φ).shift k = Φ.sgn k * Θ.shift k + Φ.shift k := rfl
  rw [hsh]
  have : (comp1 Θ Φ).perm = 1 := rfl
  simp only [this, YMFlow.Lib.Torus.perm_one_symm]
  ring

theorem pull_pull {G : Type} [Group G] {Θ Φ : Sym R} (hΘ : Θ.perm = 1) (hΦ : Φ.perm = 1)
    (U : Link R → G) : Θ.pull (Φ.pull U) = (comp1 Θ Φ).pull U := by
  have hc : (comp1 Θ Φ).perm = 1 := rfl
  funext ⟨z, j⟩
  have hflip : (comp1 Θ Φ).flip j = xor (Θ.flip j) (Φ.flip j) := rfl
  by_cases h1 : Θ.flip j = true <;> by_cases h2 : Φ.flip j = true
  · have h3 : (comp1 Θ Φ).flip j = false := by simp [hflip, h1, h2]
    simp only [Sym.pull, applyLink_mk hΘ, applyLink_mk hΦ, applyLink_mk hc, h1, h2, h3,
      if_true, Bool.false_eq_true, if_false, inv_inv, apply_sub_unit_true hΦ _ h2,
      apply_comp1 hΘ hΦ]
    simp
  · have h2' : Φ.flip j = false := by simpa using h2
    have h3 : (comp1 Θ Φ).flip j = true := by simp [hflip, h1, h2']
    simp only [Sym.pull, applyLink_mk hΘ, applyLink_mk hΦ, applyLink_mk hc, h1, h2', h3,
      if_true, Bool.false_eq_true, if_false, apply_sub_unit_false hΦ _ h2',
      apply_comp1 hΘ hΦ]
  · have h1' : Θ.flip j = false := by simpa using h1
    have h3 : (comp1 Θ Φ).flip j = true := by simp [hflip, h1', h2]
    simp only [Sym.pull, applyLink_mk hΘ, applyLink_mk hΦ, applyLink_mk hc, h1', h2, h3,
      if_true, Bool.false_eq_true, if_false, apply_comp1 hΘ hΦ]
  · have h1' : Θ.flip j = false := by simpa using h1
    have h2' : Φ.flip j = false := by simpa using h2
    have h3 : (comp1 Θ Φ).flip j = false := by simp [hflip, h1', h2']
    simp only [Sym.pull, applyLink_mk hΘ, applyLink_mk hΦ, applyLink_mk hc, h1', h2', h3,
      Bool.false_eq_true, if_false, if_true, apply_comp1 hΘ hΦ]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

theorem apply_idSym (z : Pt (Torus L)) : (idSym L).apply z = z := by
  funext k
  simp [Sym.apply, idSym, Sym.sgn, YMFlow.Lib.Torus.perm_one_symm]

theorem pull_idSym {G : Type} [Group G] (U : Link (Torus L) → G) : (idSym L).pull U = U := by
  funext ⟨z, j⟩
  have : (idSym L).applyLink (z, j) = ((z, j), true) := by
    rw [applyLink_mk rfl, apply_idSym]
    simp [idSym]
  simp [Sym.pull, this]

theorem pull_refl_refl {G : Type} [Group G] (i : Dir) (k : ℤ) (U : Link (Torus L) → G) :
    (reflSym L i k).pull ((reflSym L i k).pull U) = U := by
  rw [pull_pull (reflSym_perm i k) (reflSym_perm i k), comp_refl_refl, pull_idSym]

theorem pull_axis_refl {G : Type} [Group G] (ℓ : ℕ) (i : Dir) (p x : ℤ) (U : Link (Torus L) → G) :
    (axisSym L ℓ i x).pull ((reflSym L i (p * ℓ)).pull U) =
      (axisSym L ℓ i (2 * p - 1 - x)).pull U := by
  rw [pull_pull (axisSym_perm ℓ i x) (reflSym_perm i _), comp_axis_refl]

theorem apply_axisSym_ne (ℓ : ℕ) {i : Dir} (y : ℤ) (z : Pt (Torus L)) {α : Dir} (h : α ≠ i) :
    (axisSym L ℓ i y).apply z α = z α := by
  simp [Sym.apply, axisSym, Sym.sgn, h, YMFlow.Lib.Torus.perm_one_symm]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}

theorem axis_maps_block {ℓ m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (hℓ : 0 < ℓ) (hm : 0 < m) (i : Dir)
    (x : ℤ) (z : Pt (Torus L)) (hz : (z i).val ≤ ℓ) :
    blk L ℓ i x ((axisSym L ℓ i x).apply z) := by
  have hzi : z i = (((z i).val : ℕ) : Torus L) := (ZMod.natCast_zmod_val (z i)).symm
  have hlt := lt_side hL hℓ hm
  have happ : (axisSym L ℓ i x).apply z i =
      (if x % 2 = 1 then -z i else z i) + cshift L ℓ x := by
    by_cases hx : x % 2 = 1
    · simp [Sym.apply, axisSym, Sym.sgn, cflip, hx, YMFlow.Lib.Torus.perm_one_symm]
    · simp [Sym.apply, axisSym, Sym.sgn, cflip, hx, YMFlow.Lib.Torus.perm_one_symm]
  unfold blk
  rw [happ]
  by_cases hx : x % 2 = 1
  · have e : (if x % 2 = 1 then -z i else z i) + cshift L ℓ x - ((x * ℓ : ℤ) : Torus L) =
        (((ℓ - (z i).val : ℕ)) : Torus L) := by
      rw [Nat.cast_sub hz]
      simp only [hx, if_true, cshift]
      conv_lhs => rw [hzi]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have e : (if x % 2 = 1 then -z i else z i) + cshift L ℓ x - ((x * ℓ : ℤ) : Torus L) = z i := by
      simp only [hx, if_false, cshift]
      ring
    rw [e]
    exact hz

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}
variable {m : ℕ} [NeZero (2 * m)] {ℓ : ℕ} {F0 : Field (Torus L) (SU N) → ℝ}

theorem PS_empty (U : Field (Torus L) (SU N)) : PS m F0 ℓ ∅ U = F0 U := by
  have h : idx m ∅ = {fun _ => 0} := by
    unfold idx
    simp [Fintype.piFinset_singleton]
  unfold PS
  rw [h, Finset.prod_singleton, chessSym_zero _ (fun _ => rfl), pull_idSym]

theorem PS_insert {i : Dir} {S : Finset Dir} (hi : i ∉ S) (U : Field (Torus L) (SU N)) :
    PS m F0 ℓ (insert i S) U =
      ∏ y : Fin (2 * m), PS m F0 ℓ S ((axisSym L ℓ i (y : ℕ)).pull U) := by
  have h1 : ∀ y : Fin (2 * m), PS m F0 ℓ S ((axisSym L ℓ i (y : ℕ)).pull U) =
      ∏ x ∈ idx m S, F0 ((chessSym ℓ (Function.update x i y)).pull U) := by
    intro y
    unfold PS
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx0 : (x i : ℕ) = 0 := by
      have := mem_idx.1 hx i
      simp only [hi, if_false, Finset.mem_singleton] at this
      rw [this]; rfl
    rw [pull_pull (chessSym_perm x) (axisSym_perm ℓ i y), comp_chess_axis x i hx0 y]
  simp_rw [h1]
  rw [← Finset.prod_product' (s := Finset.univ) (t := idx m S)
    (f := fun y x => F0 ((chessSym ℓ (Function.update x i y)).pull U))]
  unfold PS
  refine Finset.prod_nbij' (fun x => (x i, Function.update x i 0))
    (fun p => Function.update p.2 i p.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, mem_idx.2 fun α => ?_⟩
    have := mem_idx.1 hx α
    by_cases h : α = i
    · subst h; simp [hi]
    · simpa [Function.update_of_ne h, h] using this
  · intro p hp
    obtain ⟨-, hp2⟩ := Finset.mem_product.1 hp
    refine mem_idx.2 fun α => ?_
    have := mem_idx.1 hp2 α
    by_cases h : α = i
    · subst h; simp
    · simpa [Function.update_of_ne h, h] using this
  · intro x _
    simp
  · intro p hp
    obtain ⟨-, hp2⟩ := Finset.mem_product.1 hp
    have h0 : p.2 i = 0 := by
      have := mem_idx.1 hp2 i
      simpa [hi] using this
    have h2 : Function.update p.2 i 0 = p.2 := by
      calc Function.update p.2 i 0 = Function.update p.2 i (p.2 i) := by rw [h0]
        _ = p.2 := Function.update_eq_self _ _
    ext
    · simp
    · simp [h2]
  · intro x _
    simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {R : Type} [CommRing R]

theorem rho_hol_pull {Θ : Sym R} (hΘ : Θ.perm = 1) (U : Field R (SU N)) (p : Plaq R) :
    rho (YMFlow.hol (Θ.pull U) p) = rho (YMFlow.hol U (qPlaq Θ p)) := by
  obtain ⟨y, ⟨⟨i, j⟩, hij⟩⟩ := p
  set w := Θ.apply y with hw
  simp only [YMFlow.hol, qPlaq, pull_val hΘ]
  cases hi : Θ.flip i <;> cases hj : Θ.flip j
  · simp only [YMFlow.Lib.Taylor.apply_add_unit_false hΘ y hi, YMFlow.Lib.Taylor.apply_add_unit_false hΘ y hj, Bool.false_eq_true,
      if_false, sub_zero, ← hw]
  · simp only [YMFlow.Lib.Taylor.apply_add_unit_false hΘ y hi, YMFlow.Lib.Taylor.apply_add_unit_true hΘ y hj, Bool.false_eq_true,
      if_false, if_true, sub_zero, ← hw]
    set q := w - YMFlow.unit j with hq
    have e1 : w + YMFlow.unit i - YMFlow.unit j = q + YMFlow.unit i := by rw [hq]; abel
    have e2 : w = q + YMFlow.unit j := by rw [hq]; abel
    rw [e1, e2]
    have : ∀ A B C D : SU N, C * B⁻¹ * A⁻¹ * D⁻¹⁻¹ = D⁻¹ * (A * B * C⁻¹ * D⁻¹)⁻¹ * D⁻¹⁻¹ := by
      intro A B C D; group
    rw [this, YMFlow.Lib.Haar.rho_conj_inv]
  · simp only [YMFlow.Lib.Taylor.apply_add_unit_true hΘ y hi, YMFlow.Lib.Taylor.apply_add_unit_false hΘ y hj, Bool.false_eq_true,
      if_false, if_true, sub_zero, ← hw]
    set q := w - YMFlow.unit i with hq
    have e1 : w + YMFlow.unit j - YMFlow.unit i = q + YMFlow.unit j := by rw [hq]; abel
    have e2 : w = q + YMFlow.unit i := by rw [hq]; abel
    rw [e1, e2]
    have : ∀ A B C D : SU N, A⁻¹ * D * C⁻¹⁻¹ * B⁻¹ = A⁻¹ * (A * B * C⁻¹ * D⁻¹)⁻¹ * A⁻¹⁻¹ := by
      intro A B C D; group
    rw [this, YMFlow.Lib.Haar.rho_conj_inv]
  · simp only [YMFlow.Lib.Taylor.apply_add_unit_true hΘ y hi, YMFlow.Lib.Taylor.apply_add_unit_true hΘ y hj, if_true, ← hw]
    set q := w - YMFlow.unit i - YMFlow.unit j with hq
    have e3 : w - YMFlow.unit j - YMFlow.unit i = q := by rw [hq]; abel
    have e1 : w - YMFlow.unit i = q + YMFlow.unit j := by rw [hq]; abel
    have e4 : w - YMFlow.unit j = q + YMFlow.unit i := by rw [hq]; abel
    rw [e3, e1, e4]
    have : ∀ A B C D : SU N,
        C⁻¹ * D⁻¹ * A⁻¹⁻¹ * B⁻¹⁻¹ = (A * B)⁻¹ * (A * B * C⁻¹ * D⁻¹) * (A * B)⁻¹⁻¹ := by
      intro A B C D; group
    rw [this, YMFlow.Lib.Haar.rho_conj]

theorem absSU_hol_pull {Θ : Sym R} (hΘ : Θ.perm = 1) (U : Field R (SU N)) (p : Plaq R) :
    absSU (YMFlow.hol (Θ.pull U) p) = absSU (YMFlow.hol U (qPlaq Θ p)) := by
  unfold absSU
  rw [rho_hol_pull hΘ]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}

theorem mem_pull_support {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) {P Q : Pt (Torus L) → Prop}
    (hPQ : ∀ z, Q z → P (Θ.apply z)) {e : Link (Torus L)} (he : e ∈ linksWithin Q) :
    (Θ.applyLink e).1 ∈ linksWithin P := by
  obtain ⟨z, j⟩ := e
  have hz : Q z := he.1
  have hz' : Q (z + YMFlow.unit j) := he.2
  rw [applyLink_mk hΘ]
  by_cases h : Θ.flip j = true
  · simp only [h, if_true]
    refine ⟨?_, ?_⟩
    · show P (Θ.apply z - YMFlow.unit j)
      rw [← YMFlow.Lib.Taylor.apply_add_unit_true hΘ z h]
      exact hPQ _ hz'
    · show P (Θ.apply z - YMFlow.unit j + YMFlow.unit j)
      rw [sub_add_cancel]
      exact hPQ _ hz
  · have h' : Θ.flip j = false := by simpa using h
    simp only [h', Bool.false_eq_true, if_false]
    refine ⟨hPQ _ hz, ?_⟩
    show P (Θ.apply z + YMFlow.unit j)
    rw [← YMFlow.Lib.Taylor.apply_add_unit_false hΘ z h']
    exact hPQ _ hz'

theorem dependsOn_pull {G β : Type} [Group G] {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1)
    {P Q : Pt (Torus L) → Prop} (hPQ : ∀ z, Q z → P (Θ.apply z))
    {f : (Link (Torus L) → G) → β} (hf : DependsOn f (linksWithin Q)) :
    DependsOn (fun U => f (Θ.pull U)) (linksWithin P) := by
  intro U U' h
  apply hf
  intro e he
  have hmem := h _ (mem_pull_support hΘ hPQ he)
  unfold Sym.pull
  rw [hmem]

theorem dependsOn_block {ℓ : ℕ} {i : Dir} {Q : Pt (Torus L) → Prop}
    (hQ : ∀ z, Q z → (z i).val ≤ ℓ) {m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (hℓ : 0 < ℓ)
    (hm : 0 < m) {G0 : Field (Torus L) (SU N) → ℝ} (hG0 : DependsOn G0 (linksWithin Q)) (x : ℤ) :
    DependsOn (fun U => G0 ((axisSym L ℓ i x).pull U)) (linksWithin (blk L ℓ i x)) :=
  dependsOn_pull (axisSym_perm ℓ i x) (fun z hz => axis_maps_block hL hℓ hm i x z (hQ z hz)) hG0

theorem dependsOn_half {ℓ : ℕ} {i : Dir} {Q : Pt (Torus L) → Prop}
    (hQ : ∀ z, Q z → (z i).val ≤ ℓ) {m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (hℓ : 0 < ℓ)
    (hm : 0 < m) {G0 : Field (Torus L) (SU N) → ℝ} (hG0 : DependsOn G0 (linksWithin Q)) (p : ℤ)
    (k : ℕ) (hk : k ≤ m) :
    DependsOn (fun U => ∏ x ∈ Finset.range k, G0 ((axisSym L ℓ i (p + x)).pull U))
      (linksWithin (InHalf L i (p * ℓ))) := by
  refine dependsOn_prod _ _ fun x hx => ?_
  have hxk := Finset.mem_range.1 hx
  exact dependsOn_mono (linksWithin_mono fun z hz => blk_inHalf hL hℓ hm i p x (by omega) z hz)
    (dependsOn_block hQ hL hℓ hm hG0 (p + x))

theorem step_one_conc {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (hL : (L : ℕ) = 2 * m * ℓ)
    (ν : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure ν]
    (hν : ∀ (i : Dir) (k : ℤ), YMFlow.Chessboard.Reflective ℓ ν i k) (i : Dir)
    {Q : Pt (Torus L) → Prop} (hQ : ∀ z, Q z → (z i).val ≤ ℓ)
    {G0 : Field (Torus L) (SU N) → ℝ} (hb : IsBoundedBorel G0) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ U, δ ≤ G0 U) (hdep : DependsOn G0 (linksWithin Q)) :
    ∫ U, G0 U ∂ν ≤
      (∫ U, ∏ y : Fin (2 * m), G0 ((axisSym L ℓ i (y : ℕ)).pull U) ∂ν) ^ ((1 : ℝ) / (2 * m)) := by
  obtain ⟨hmeas, M, hM⟩ := hb
  let G : ℤ → Field (Torus L) (SU N) → ℝ := fun x U => G0 ((axisSym L ℓ i x).pull U)
  let R : ℤ → Field (Torus L) (SU N) → Field (Torus L) (SU N) :=
    fun p U => (reflSym L i (p * ℓ)).pull U
  let Adm : ℤ → (Field (Torus L) (SU N) → ℝ) → Prop := fun p f =>
    IsBoundedBorel f ∧ DependsOn f (linksWithin (InHalf L i (p * ℓ)))
  have hGb : ∀ x U, |G x U| ≤ M := fun x U => hM _
  have hch : Chain ν m δ M G R Adm :=
    { m_pos := hm
      δ_pos := hδ
      meas := fun x => hmeas.comp (measurable_pull _)
      low := fun x U => hlow _
      up := fun x U => (le_abs_self _).trans (hM _)
      per := fun x => by
        funext U
        simp only [G]
        rw [axisSym_period hL]
      R_meas := fun p => measurable_pull _
      R_map := fun p => (hν i p).1
      R_R := fun p U => pull_refl_refl i _ U
      G_R := fun p x U => by
        simp only [G, R]
        rw [pull_axis_refl]
      lin := fun p f g c hf hg => ⟨isBoundedBorel_lin hf.1 hg.1 c, fun U U' h => by
        simp only [hf.2 U U' h, hg.2 U U' h]⟩
      bdd := fun p f hf => hf.1
      pos := fun p f hf => (hν i p).2 f hf.1 hf.2
      prod := fun p k hk => ⟨boundedBorel_prod _ _ (fun x => hmeas.comp (measurable_pull _)) (fun x U => hGb _ U),
        dependsOn_half hQ hL hℓ hm hdep p k hk⟩ }
  have h1 := hch.step_one
  have e0 : ∀ U, G 0 U = G0 U := fun U => by simp [G, axisSym_zero, pull_idSym]
  simp only [e0] at h1
  convert h1 using 3
  unfold aa pr
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∏ y : Fin (2 * m), G0 ((axisSym L ℓ i ((y : ℕ) : ℤ)).pull U) =
    ∏ x ∈ Finset.range (2 * m), G (0 + (x : ℤ)) U
  rw [Finset.prod_range (fun x : ℕ => G (0 + (x : ℤ)) U)]
  simp [G]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}
variable {m : ℕ} [NeZero (2 * m)] {ℓ : ℕ} {F0 : Field (Torus L) (SU N) → ℝ}

theorem dependsOn_PS
    (hdep : DependsOn F0 (linksWithin fun z : Pt (Torus L) => ∀ α, (z α).val ≤ ℓ))
    (S : Finset Dir) :
    DependsOn (PS m F0 ℓ S) (linksWithin fun z : Pt (Torus L) => ∀ α ∉ S, (z α).val ≤ ℓ) := by
  induction S using Finset.induction_on with
  | empty =>
    have : PS m F0 ℓ ∅ = F0 := funext PS_empty
    rw [this]
    exact dependsOn_mono (linksWithin_mono fun z hz α _ => hz α) hdep
  | insert i S hi ih =>
    have : PS m F0 ℓ (insert i S) = fun U => ∏ y : Fin (2 * m),
        PS m F0 ℓ S ((axisSym L ℓ i (y : ℕ)).pull U) := funext (PS_insert hi)
    rw [this]
    refine dependsOn_prod _ _ fun y _ => dependsOn_pull (axisSym_perm ℓ i (y : ℕ))
      (fun z hz α hα => ?_) ih
    have hne : α ≠ i := fun h => hα (h ▸ Finset.mem_insert_self _ _)
    have hnS : α ∉ S := fun h => hα (Finset.mem_insert_of_mem h)
    rw [apply_axisSym_ne ℓ _ z hne]
    exact hz α hnS

theorem chain_estimate (hℓ : 0 < ℓ) (hm : 0 < m) (hL : (L : ℕ) = 2 * m * ℓ)
    (ν : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure ν]
    (hν : ∀ (i : Dir) (k : ℤ), YMFlow.Chessboard.Reflective ℓ ν i k)
    (hb : IsBoundedBorel F0) {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ U, δ ≤ F0 U)
    (hdep : DependsOn F0 (linksWithin fun z : Pt (Torus L) => ∀ α, (z α).val ≤ ℓ))
    (S : Finset Dir) :
    ∫ U, F0 U ∂ν ≤ (∫ U, PS m F0 ℓ S U ∂ν) ^ (((1 : ℝ) / (2 * m)) ^ S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Real.rpow_one, PS_empty]
    exact le_refl _
  | insert i S hi ih =>
    have h0 : ∀ U, 0 ≤ F0 U := fun U => hδ.le.trans (hlow U)
    have step := step_one_conc hℓ hm hL ν hν i
      (Q := fun z : Pt (Torus L) => ∀ α ∉ S, (z α).val ≤ ℓ) (fun z hz => hz i hi)
      (PS_bdd hb S) (δ := δ ^ (idx m S).card) (pow_pos hδ _) (PS_low hδ hlow S) (dependsOn_PS hdep S)
    simp only [← PS_insert hi] at step
    have hnn : 0 ≤ ∫ U, PS m F0 ℓ (insert i S) U ∂ν := integral_nonneg (PS_nonneg h0 _)
    have hr : (0 : ℝ) ≤ ((1 : ℝ) / (2 * m)) ^ S.card := by positivity
    calc ∫ U, F0 U ∂ν ≤ (∫ U, PS m F0 ℓ S U ∂ν) ^ (((1 : ℝ) / (2 * m)) ^ S.card) := ih
      _ ≤ ((∫ U, PS m F0 ℓ (insert i S) U ∂ν) ^ ((1 : ℝ) / (2 * m))) ^
            (((1 : ℝ) / (2 * m)) ^ S.card) :=
          Real.rpow_le_rpow (integral_nonneg (PS_nonneg h0 _)) step hr
      _ = (∫ U, PS m F0 ℓ (insert i S) U ∂ν) ^ (((1 : ℝ) / (2 * m)) ^ (insert i S).card) := by
          rw [← Real.rpow_mul hnn, Finset.card_insert_of_notMem hi]
          congr 1
          ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem rowB_idK : YMFlow.Lib.Torus.RowB Kern.idK 1 := by
  intro e
  have h : ∀ f, |Kern.idK e f| = if f = e then 1 else 0 := by
    intro f
    unfold Kern.idK
    by_cases hf : f = e
    · simp [hf]
    · simp [hf, Ne.symm hf]
  simp only [h]
  refine ⟨(hasSum_ite_eq e (1 : ℝ)).summable, ?_⟩
  rw [(hasSum_ite_eq e (1 : ℝ)).tsum_eq]

theorem colB_idK : YMFlow.Lib.Torus.ColB Kern.idK 1 := by
  unfold YMFlow.Lib.Torus.ColB
  rw [Kern.idK_transpose]
  exact rowB_idK

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem torus_integral_zero {g : FourierL2} (hg : ∀ x, ∫ k, ewave k x * g k ∂fourierMeasure = 0)
    (f : C(YMFlow.Lib.Torus.T4, ℂ)) : ∫ k, f (YMFlow.Lib.Torus.Ecirc k) * g k ∂fourierMeasure = 0 := by
  have hint : ∀ f : C(YMFlow.Lib.Torus.T4, ℂ), Integrable (fun k => f (YMFlow.Lib.Torus.Ecirc k) * g k) fourierMeasure := fun f =>
    integrable_mul_L2 (f.continuous.comp YMFlow.Lib.Torus.continuous_Ecirc).aestronglyMeasurable
      (c := ‖f‖) (fun k => f.norm_coe_le_norm _) g
  have hlip : ∀ f f' : C(YMFlow.Lib.Torus.T4, ℂ), dist (∫ k, f (YMFlow.Lib.Torus.Ecirc k) * g k ∂fourierMeasure)
      (∫ k, f' (YMFlow.Lib.Torus.Ecirc k) * g k ∂fourierMeasure) ≤ (∫ k, ‖g k‖ ∂fourierMeasure) * dist f f' := by
    intro f f'
    rw [dist_eq_norm, ← integral_sub (hint f) (hint f')]
    have hg1 : Integrable (fun k => ‖g k‖) fourierMeasure := ((Lp.memLp g).integrable (by norm_num)).norm
    calc _ ≤ ∫ k, ‖f - f'‖ * ‖g k‖ ∂fourierMeasure := by
          refine norm_integral_le_of_norm_le (hg1.const_mul _) (Filter.Eventually.of_forall fun k => ?_)
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (f - f') (YMFlow.Lib.Torus.Ecirc k)) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul, dist_eq_norm, mul_comm]
  have hclosed : IsClosed {f : C(YMFlow.Lib.Torus.T4, ℂ) | ∫ k, f (YMFlow.Lib.Torus.Ecirc k) * g k ∂fourierMeasure = 0} := by
    refine isClosed_eq ?_ continuous_const
    exact (LipschitzWith.of_dist_le_mul (K := ⟨∫ k, ‖g k‖ ∂fourierMeasure,
      integral_nonneg fun k => norm_nonneg _⟩) hlip).continuous
  have hsub : (YMFlow.Lib.Torus.trigAlg : Set C(YMFlow.Lib.Torus.T4, ℂ)) ⊆ {f | ∫ k, f (YMFlow.Lib.Torus.Ecirc k) * g k ∂fourierMeasure = 0} :=
    fun p hp => (W_integral hg _ hp).2
  have h1 : f ∈ (YMFlow.Lib.Torus.trigAlg.topologicalClosure : Set C(YMFlow.Lib.Torus.T4, ℂ)) := by rw [YMFlow.Lib.Torus.trigAlg_dense]; trivial
  rw [StarSubalgebra.topologicalClosure_coe] at h1
  exact closure_minimal hsub hclosed h1

theorem eq_zero_of_orth (g : FourierL2) (hg : ∀ x, ∫ k, ewave k x * g k ∂fourierMeasure = 0) :
    g = 0 := by
  have hg1 : Integrable (g : (Dir → ℝ) → ℂ) fourierMeasure := (Lp.memLp g).integrable (by norm_num)
  have h := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_interior (μ := fourierMeasure)
    (f := (g : (Dir → ℝ) → ℂ)) (hg1.locallyIntegrable.locallyIntegrableOn _) (by
      intro ψ hψ hc hsub
      obtain ⟨f, hf⟩ := YMFlow.Lib.Torus.exists_torus_fun hψ.continuous hsub hc
      have := torus_integral_zero hg f
      rw [← this]
      refine integral_congr_ae ?_
      filter_upwards [ae_kbox] with k hk
      rw [hf k hk, Complex.real_smul])
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h, ae_interior_kbox] with k h1 h2
  exact h1 h2

theorem orth_bot : (Submodule.span ℂ (Set.range chi))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  refine eq_zero_of_orth g fun x => ?_
  rw [← inner_chi]
  exact (Submodule.mem_orthogonal _ _).1 hg (chi x) (Submodule.subset_span ⟨x, rfl⟩)

/-- The Hilbert basis `x ↦ e^{-ik·x}` of `L²`. -/
def basis : HilbertBasis (Pt ℤ) ℂ FourierL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_chi orth_bot

theorem basis_apply (x : Pt ℤ) : basis x = chi x :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_chi orth_bot) x

/-- The Fourier transform `ℓ² → L²`. -/
def FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2 := basis.repr.symm

theorem FT_single (x : Pt ℤ) (c : ℂ) : FT (lp.single 2 x c) = c • chi x := by
  classical
  have : lp.single 2 x c = c • lp.single (E := fun _ : Pt ℤ => ℂ) 2 x 1 := by
    rw [← lp.single_smul]; simp
  rw [this, map_smul, FT, basis.repr_symm_single, basis_apply]

theorem FT_sum (a : FourierSeq) (s : Finset (Pt ℤ)) :
    FT (∑ x ∈ s, lp.single 2 x (a x)) = ∑ x ∈ s, a x • chi x := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => FT_single x (a x)

theorem part_partial (a : FourierSeq) : Filter.Tendsto
    (fun s : Finset (Pt ℤ) => FT (∑ x ∈ s, lp.single 2 x (a x))) Filter.atTop (nhds (FT a)) :=
  (FT.continuous.tendsto a).comp (lp.hasSum_single ENNReal.ofNat_ne_top a)

theorem part_finite (a : FourierSeq) (s : Finset (Pt ℤ)) (ha : ∀ x ∉ s, a x = 0) :
    (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑ x ∈ s, a x * star (ewave k x) := by
  have := coeFn_sum_chi a s
  rw [← FT_sum, single_sum a s ha] at this
  exact this

theorem part_inversion (a : FourierSeq) (x : Pt ℤ) :
    Integrable (fun k => FT a k * ewave k x) fourierMeasure ∧
      a x = ∫ k, FT a k * ewave k x ∂fourierMeasure := by
  refine ⟨?_, ?_⟩
  · have := integrable_mul_L2 (continuous_wave x).aestronglyMeasurable
      (fun k => (norm_wave k x).le) (FT a)
    simpa [mul_comm] using this
  · have h := basis.repr_apply_apply (FT a) x
    rw [basis_apply, inner_chi] at h
    simp only [FT, LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => mul_comm _ _)

theorem part_dense : Dense {p : FourierL2 | ∃ (s : Finset (Pt ℤ)) (c : Pt ℤ → ℂ),
    (p : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑ x ∈ s, c x * star (ewave k x)} := by
  have hd : Dense (Submodule.span ℂ (Set.range basis) : Set FourierL2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 basis.dense_span
  refine hd.mono fun p hp => ?_
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  refine ⟨c.support, c, ?_⟩
  simp only [Finsupp.sum, basis_apply]
  exact coeFn_sum_chi c c.support

theorem part_l1 (a : FourierSeq) (ha : Summable fun x => ‖a x‖) :
    (∀ k, Summable fun x => ‖a x * star (ewave k x)‖) ∧
    TendstoUniformly (fun s : Finset (Pt ℤ) => fun k => ∑ x ∈ s, a x * star (ewave k x))
      (fun k => ∑' x, a x * star (ewave k x)) Filter.atTop ∧
    (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑' x, a x * star (ewave k x) := by
  have hn : ∀ (x : Pt ℤ) k, ‖a x * star (ewave k x)‖ = ‖a x‖ := by
    intro x k; simp [norm_wave]
  have hs : ∀ k, Summable fun x => ‖a x * star (ewave k x)‖ := fun k => by
    simp only [hn]; exact ha
  have hu : TendstoUniformly (fun s : Finset (Pt ℤ) => fun k => ∑ x ∈ s, a x * star (ewave k x))
      (fun k => ∑' x, a x * star (ewave k x)) Filter.atTop :=
    tendstoUniformly_tsum (u := fun x => ‖a x‖) ha fun x k => (hn x k).le
  refine ⟨hs, hu, ?_⟩
  set F : (Dir → ℝ) → ℂ := fun k => ∑' x, a x * star (ewave k x) with hF
  have hFc : Continuous F := continuous_tsum (u := fun x => ‖a x‖)
    (fun x => continuous_const.mul (continuous_wave x).star) ha fun x k => (hn x k).le
  have hFb : ∀ k, ‖F k‖ ≤ ∑' x, ‖a x‖ := fun k =>
    (norm_tsum_le_tsum_norm (hs k)).trans (by simp only [hn]; exact le_rfl)
  have hmem : MemLp F 2 fourierMeasure :=
    MemLp.of_bound hFc.aestronglyMeasurable _ (Filter.Eventually.of_forall hFb)
  have h1 := part_partial a
  have h2 : Filter.Tendsto (fun s : Finset (Pt ℤ) => FT (∑ x ∈ s, lp.single 2 x (a x)))
      Filter.atTop (nhds (hmem.toLp F)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / 2) (half_pos hε)] with t ht
    have hae : ∀ᵐ k ∂fourierMeasure, ‖(FT (∑ x ∈ t, lp.single 2 x (a x)) - hmem.toLp F : FourierL2) k‖
        ≤ ε / 2 := by
      have h3 : (FT (∑ x ∈ t, lp.single 2 x (a x)) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
          fun k => ∑ x ∈ t, a x * star (ewave k x) := by
        rw [FT_sum]; exact coeFn_sum_chi a t
      filter_upwards [Lp.coeFn_sub (FT (∑ x ∈ t, lp.single 2 x (a x))) (hmem.toLp F), h3,
        MemLp.coeFn_toLp hmem] with k h4 h5 h6
      rw [h4, Pi.sub_apply, h5, h6, ← dist_eq_norm, dist_comm]
      exact (ht k).le
    have := Lp.norm_le_of_ae_bound (half_pos hε).le hae
    rw [dist_eq_norm]
    refine lt_of_le_of_lt this ?_
    simp [measureUnivNNReal]
    linarith
  have := tendsto_nhds_unique h1 h2
  rw [this]
  exact MemLp.coeFn_toLp hmem

theorem FT_symm_apply (R : FourierL2) (x : Pt ℤ) :
    (FT.symm R : FourierSeq) x = ∫ k, ewave k x * R k ∂fourierMeasure := by
  rw [← inner_chi, ← basis_apply, ← basis.repr_apply_apply]
  rfl

theorem part_conv (ι : Type) [Fintype ι] (Kx : Pt ℤ → Pt ℤ → Matrix ι ι ℂ)
    (hK : ∀ v x x', Kx (x + v) (x' + v) = Kx x x')
    (hC : ∃ C : ℝ, ∀ x, Summable (fun x' => ∑ i, ∑ j, ‖Kx x x' i j‖) ∧
      ∑' x', ∑ i, ∑ j, ‖Kx x x' i j‖ ≤ C)
    (a : ι → FourierSeq) : ∃ b : ι → FourierSeq,
      (∀ i x, HasSum (fun x' => ∑ j, Kx x x' i j * a j x') (b i x)) ∧
      ∀ i, (FT (b i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
        fun k => ∑ j, (∑' z, Kx 0 z i j * ewave k z) * FT (a j) k := by
  obtain ⟨C, hC⟩ := hC
  have hs0 := (hC 0).1
  have hcs : ∀ i j, Summable fun z => ‖Kx 0 z i j‖ := fun i j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z =>
      (Finset.single_le_sum (f := fun j' => ‖Kx 0 z i j'‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' => ∑ j', ‖Kx 0 z i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))) hs0
  have hwn : ∀ i j z (k : Dir → ℝ), ‖Kx 0 z i j * ewave k z‖ = ‖Kx 0 z i j‖ := by
    intro i j z k; simp [norm_wave]
  set m : ι → ι → (Dir → ℝ) → ℂ := fun i j k => ∑' z, Kx 0 z i j * ewave k z with hm
  have hmc : ∀ i j, Continuous (m i j) := fun i j =>
    continuous_tsum (u := fun z => ‖Kx 0 z i j‖) (fun z => continuous_const.mul (continuous_wave z))
      (hcs i j) fun z k => (hwn i j z k).le
  have hmb : ∀ i j k, ‖m i j k‖ ≤ ∑' z, ‖Kx 0 z i j‖ := fun i j k =>
    (norm_tsum_le_tsum_norm (by simp only [hwn]; exact hcs i j)).trans (by simp only [hwn]; exact le_rfl)
  have hM : ∀ i j, MemLp (fun k => m i j k * FT (a j) k) 2 fourierMeasure := fun i j =>
    (Lp.memLp (FT (a j))).of_le_mul (c := ∑' z, ‖Kx 0 z i j‖)
      ((hmc i j).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun k => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hmb i j k) (norm_nonneg _))
  let R : ι → FourierL2 := fun i => ∑ j, (hM i j).toLp _
  have hR : ∀ i, (R i : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑ j, m i j k * FT (a j) k := by
    intro i
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have : ∀ᵐ k ∂fourierMeasure, ∀ j ∈ (Finset.univ : Finset ι),
        (hM i j).toLp _ k = m i j k * FT (a j) k := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact MemLp.coeFn_toLp (hM i j)
    filter_upwards [this] with k hk
    exact Finset.sum_congr rfl hk
  have hrow : ∀ i j x, HasSum (fun z => Kx 0 z i j * a j (x + z))
      (∫ k, ewave k x * (m i j k * FT (a j) k) ∂fourierMeasure) := by
    intro i j x
    have hsum : Summable fun z => Kx 0 z i j * a j (x + z) :=
      Summable.of_norm_bounded ((hcs i j).mul_right ‖a j‖) fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) (a j) _) (norm_nonneg _)
    convert hsum.hasSum using 1
    have h1 := integral_wave_symbol (FT (a j)) (fun z => Kx 0 z i j) (hcs i j) x
    have h2 : ∀ z, ∫ k, ewave k (x + z) * FT (a j) k ∂fourierMeasure = a j (x + z) := fun z => by
      rw [(part_inversion (a j) (x + z)).2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k => mul_comm _ _)
    simp_rw [h2] at h1
    rw [← h1]
  refine ⟨fun i => FT.symm (R i), fun i x => ?_, fun i => ?_⟩
  · have hint : ∀ j, Integrable (fun k => ewave k x * (m i j k * FT (a j) k)) fourierMeasure := by
      intro j
      have := integrable_mul_L2 (F := fun k => ewave k x * m i j k)
        ((continuous_wave x).mul (hmc i j)).aestronglyMeasurable
        (c := ∑' z, ‖Kx 0 z i j‖) (fun k => by
          rw [norm_mul, norm_wave, one_mul]; exact hmb i j k) (FT (a j))
      simpa [mul_assoc] using this
    have hb : (FT.symm (R i) : FourierSeq) x =
        ∑ j, ∫ k, ewave k x * (m i j k * FT (a j) k) ∂fourierMeasure := by
      rw [FT_symm_apply, ← integral_finsetSum _ fun j _ => hint j]
      refine integral_congr_ae ?_
      filter_upwards [hR i] with k hk
      rw [hk, Finset.mul_sum]
    rw [hb]
    have hall := hasSum_sum (s := (Finset.univ : Finset ι)) fun j _ => hrow i j x
    rw [← (Equiv.addLeft x).hasSum_iff]
    refine hall.congr_fun fun z => ?_
    have hKx : Kx x (x + z) = Kx 0 z := by simpa [add_comm] using hK x 0 z
    simp only [Function.comp_apply, Equiv.coe_addLeft, hKx]
  · rw [LinearIsometryEquiv.apply_symm_apply]; exact hR i

theorem stmt : _root_.YMFlow.Facts.Fourier.Stmt :=
  ⟨FT, part_partial, part_finite, part_inversion, part_dense, part_l1,
    fun ι _ Kx hK hC a => part_conv ι Kx hK hC a⟩

theorem FT_aseq {A : Field ℤ ℝ} (hA : Summable fun e => |A e|) (i : Dir) :
    (FT (aseq A hA i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => fourierField A k i :=
  (part_l1 (aseq A hA i) (by simpa [aseq] using YMFlow.Lib.Series.summable_dir hA i)).2.2

end YMFlow.Lib.Misc
