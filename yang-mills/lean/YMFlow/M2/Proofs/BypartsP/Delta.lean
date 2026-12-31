module
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import YMFlow.M1.Defs.Event
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

/-!
# BypartsP, helper: the gradient of `S_m` at one link at two fields which agree near the link

`S = β W̃ + Σ_X E_X` (M1 `Flow.S`). The derivative at `0` of the multiplicative slice `Y ↦ S(exp(Y at e)U)`
is the sum over the terms; a term all of whose links are within distance `R` of `e` has the same
derivative at `U` and at `V` if `U = V` on these links, a term which does not read `e` has the derivative
`0`, and the others have diameter at least `R`: their derivatives are bounded by `‖a_X‖_{C¹}` (each `X` for at
most `|X|` points `x`) and by `‖D¹E_X‖_∞`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The direction of the link `e` in the chart of all links. -/
def iotaU (L : ℕ+) (e : Link (Torus L)) : Lie N →L[ℝ] (Lib.Torus.UL L → Lie N) :=
  ContinuousLinearMap.single ℝ (fun _ : Lib.Torus.UL L => Lie N) ⟨e, Finset.mem_univ e⟩

theorem extendZero_iotaU (e : Link (Torus L)) (Y : Lie N) :
    extendZero (Lib.Torus.UL L) (iotaU L e Y) = atLink e Y := by
  funext f
  by_cases h : f = e
  · subst h; simp [extendZero, iotaU, atLink]
  · have h' : (⟨f, Finset.mem_univ f⟩ : Lib.Torus.UL L) ≠ ⟨e, Finset.mem_univ e⟩ := fun h'' =>
      h (congrArg Subtype.val h'')
    simp [extendZero, iotaU, atLink, h]

theorem norm_iotaU (e : Link (Torus L)) (Y : Lie N) : ‖iotaU L e Y‖ = ‖Y‖ := by
  simp [iotaU, Pi.norm_single]

theorem mslice_eq_chart (G : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N))
    (e : Link (Torus L)) : Lib.Taylor.mslice G U e = chart G (Lib.Torus.UL L) U ∘ iotaU L e := by
  funext Y
  simp only [Lib.Taylor.mslice, chart, Function.comp, extendZero_iotaU]

/-- The derivative of the multiplicative slice through the chart of all links. -/
theorem fderiv_mslice_apply {G : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (hG : DifferentiableAt ℝ (chart G (Lib.Torus.UL L) U) 0) (e : Link (Torus L)) (Y : Lie N) :
    DifferentiableAt ℝ (Lib.Taylor.mslice G U e) 0 ∧
      fderiv ℝ (Lib.Taylor.mslice G U e) 0 Y = derivX G (Lib.Torus.UL L) U 1 (fun _ => iotaU L e Y) := by
  have hG' : DifferentiableAt ℝ (chart G (Lib.Torus.UL L) U) (iotaU L e 0) := by rw [map_zero]; exact hG
  have hd := hG'.hasFDerivAt.comp (0 : Lie N) (iotaU L e).hasFDerivAt
  rw [mslice_eq_chart]
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, map_zero]
  unfold derivX
  rw [iteratedFDeriv_one_apply]

theorem dependsOn_chart {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) {W W' : Field ℤ (SU N)} (h : ∀ e ∈ X, W e = W' e) :
    chart f X W = chart f X W' := by
  funext b
  unfold chart
  apply hf
  intro e he
  simp only [expMul]
  rw [h e he]

/-- The torus distance of the images of two links of `ℤ⁴` is at most their distance. -/
theorem ldist_linkMap_le (x : Pt (Torus L)) (e₀ e₁ : Link ℤ) :
    ldist (Lib.SUChart.tau L x e₀) (Lib.SUChart.tau L x e₁) ≤ ldist e₀ e₁ := by
  unfold ldist pdist Lib.SUChart.tau projLink proj
  refine Finset.sup_mono_fun fun i _ => ?_
  refine Lib.Misc.cabs_le_natAbs _ (e₀.1 i - e₁.1 i) ?_
  simp

open Classical in
/-- The weight of a far term of the torus sum: it reads `e` and has diameter at least `R`. -/
def farW (e : Link (Torus L)) (R : ℕ) (x : Pt (Torus L)) (X : Finset (Link ℤ)) : ℝ :=
  if (∃ e₀ ∈ X, Lib.SUChart.tau L x e₀ = e) ∧ R ≤ dOrigin X then 1 else 0

/-- **One term of the torus sum.** -/
theorem term_diff_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (U V : Field (Torus L) (SU N))
    (e : Link (Torus L)) (R : ℕ) (hUV : ∀ f, ldist e f < R → U f = V f) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) (Y : Lie N) :
    |derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U 1 (fun _ => iotaU L e Y) -
        derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) V 1 (fun _ => iotaU L e Y)| ≤
      2 * farW e R x X * (cNorm (W.a X) X 1).toReal * ‖Y‖ := by
  classical
  have hbd : ∀ U' : Field (Torus L) (SU N),
      |derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1 (fun _ => iotaU L e Y)| ≤
        (cNorm (W.a X) X 1).toReal * ‖Y‖ := by
    intro U'
    rw [← Real.norm_eq_abs]
    refine ((derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1).le_opNorm _).trans ?_
    have h1 := Lib.Torus.norm_derivX_tTerm_le W x X U' (n := 1) (m := 1) le_rfl
    have h2 : ∏ _i : Fin 1, ‖iotaU L e Y‖ ≤ ‖Y‖ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, norm_iotaU, le_refl]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  -- the chart of the term
  have hch : ∀ U' : Field (Torus L) (SU N), derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1
      (fun _ => iotaU L e Y) =
      fderiv ℝ (chart (W.a X) X (fun e' => U' (Lib.SUChart.tau L x e'))) 0
        (Lib.Torus.readL N L x X (iotaU L e Y)) := by
    intro U'
    unfold derivX
    rw [iteratedFDeriv_one_apply, Lib.Torus.chart_tTerm W.a x X (W.dep X) U']
    have hd : DifferentiableAt ℝ (chart (W.a X) X (fun e' => U' (Lib.SUChart.tau L x e')))
        (Lib.Torus.readL N L x X 0) := by
      rw [map_zero]
      exact ((W.smooth X) _).differentiableAt (by simp)
    rw [fderiv_comp _ hd (Lib.Torus.readL N L x X).differentiableAt, map_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
  by_cases hread : ∃ e₀ ∈ X, Lib.SUChart.tau L x e₀ = e
  · by_cases hnear : ∀ e₁ ∈ X, ldist e (Lib.SUChart.tau L x e₁) < R
    · have heq : chart (W.a X) X (fun e' => U (Lib.SUChart.tau L x e')) =
          chart (W.a X) X (fun e' => V (Lib.SUChart.tau L x e')) :=
        dependsOn_chart (W.dep X) fun e₁ he₁ => hUV _ (hnear e₁ he₁)
      rw [hch U, hch V, heq, sub_self, abs_zero]
      unfold farW
      split_ifs <;> positivity
    · push Not at hnear
      obtain ⟨e₁, he₁, hfar⟩ := hnear
      obtain ⟨e₀, he₀, hx⟩ := hread
      have hR : R ≤ dOrigin X := by
        refine hfar.trans ?_
        rw [← hx]
        exact (ldist_linkMap_le x e₀ e₁).trans (Lib.Critical.ldist_le_dOrigin he₀ he₁)
      have hw : farW e R x X = 1 := by
        unfold farW; rw [if_pos ⟨⟨e₀, he₀, hx⟩, hR⟩]
      rw [hw]
      have := abs_sub (derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U 1 (fun _ => iotaU L e Y))
        (derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) V 1 (fun _ => iotaU L e Y))
      linarith [hbd U, hbd V]
  · have h0 : Lib.Torus.readL N L x X (iotaU L e Y) = 0 := by
      funext e₀
      push Not at hread
      have hne : (⟨Lib.SUChart.tau L x e₀.1, Finset.mem_univ _⟩ : Lib.Torus.UL L) ≠ ⟨e, Finset.mem_univ e⟩ :=
        fun h => hread e₀.1 e₀.2 (congrArg Subtype.val h)
      simp [Lib.Torus.readL, iotaU, Pi.single_eq_of_ne hne]
    rw [hch U, hch V, h0, map_zero, map_zero, sub_self, abs_zero]
    unfold farW
    split_ifs <;> positivity

theorem sum_farW_le (e : Link (Torus L)) (R : ℕ) (X : Finset (Link ℤ)) :
    ∑ x, farW e R x X ≤ if R ≤ dOrigin X then (X.card : ℝ) else 0 := by
  classical
  split_ifs with hR
  · have h1 : ∑ x, farW e R x X ≤
        ∑ x, (if ∃ e₀ ∈ X, Lib.SUChart.tau L x e₀ = e then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => by unfold farW; split_ifs <;> simp_all
    refine h1.trans ?_
    rw [Finset.sum_boole]
    have hsub : Finset.univ.filter (fun x : Pt (Torus L) => ∃ e₀ ∈ X, Lib.SUChart.tau L x e₀ = e) ⊆
        X.image (fun e₀ => e.1 - proj L e₀.1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨e₀, he₀, hx⟩ := hx
      refine Finset.mem_image.2 ⟨e₀, he₀, ?_⟩
      have h1 : proj L (e₀.1 + liftPt x) = e.1 := congrArg Prod.fst hx
      rw [Lib.Misc.proj_add, Lib.Torus.proj_liftPt] at h1
      rw [← h1]; abel
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    exact_mod_cast this
  · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
    unfold farW
    rw [if_neg]
    exact fun h => hR h.2

/-- **The torus sum.** -/
theorem torusSum_diff_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (U V : Field (Torus L) (SU N))
    (e : Link (Torus L)) (R : ℕ) (hUV : ∀ f, ldist e f < R → U f = V f) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice (torusSum (L := L) W.a) U e) 0 Y -
        fderiv ℝ (Lib.Taylor.mslice (torusSum (L := L) W.a) V e) 0 Y| ≤
      2 * (∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
        (cNorm (W.a X) X 1).toReal) * ‖Y‖ := by
  classical
  have hdiff : ∀ U' : Field (Torus L) (SU N), DifferentiableAt ℝ (chart (torusSum (L := L) W.a) (Lib.Torus.UL L) U') 0 :=
    fun U' => ((Lib.Torus.isCk_torusSum W) U').differentiableAt (by simp)
  have hrep : ∀ U' : Field (Torus L) (SU N), fderiv ℝ (Lib.Taylor.mslice (torusSum (L := L) W.a) U' e) 0 Y =
      ∑ x : Pt (Torus L), ∑' X, derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1 (fun _ => iotaU L e Y) := by
    intro U'
    rw [(fderiv_mslice_apply (hdiff U') e Y).2]
    unfold derivX
    rw [Lib.Torus.iteratedFDeriv_chart_torusSum W U' 1, _root_.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ContinuousMultilinearMap.tsum_eval]
    exact (Lib.Torus.torus_series W x U').2.2 1 |>.of_norm
  have hsum : ∀ (U' : Field (Torus L) (SU N)) (x : Pt (Torus L)),
      Summable fun X => derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1 (fun _ => iotaU L e Y) := by
    intro U' x
    refine Summable.of_norm_bounded ((Lib.OneStep.summable_cNorm W 1).mul_right ‖Y‖) fun X => ?_
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine ((derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U' 1).le_opNorm _).trans ?_
    refine mul_le_mul (Lib.Torus.norm_derivX_tTerm_le W x X U' le_rfl) ?_ (by positivity) (by positivity)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, norm_iotaU, le_refl]
  rw [hrep U, hrep V, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : Pt (Torus L), |∑' X, derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) U 1 (fun _ => iotaU L e Y) -
      ∑' X, derivX (Lib.Torus.tTerm W.a L x X) (Lib.Torus.UL L) V 1 (fun _ => iotaU L e Y)| ≤
      ∑' X, 2 * farW e R x X * (cNorm (W.a X) X 1).toReal * ‖Y‖ := by
    intro x
    rw [← (hsum U x).tsum_sub (hsum V x)]
    have hs2 : Summable fun X => 2 * farW e R x X * (cNorm (W.a X) X 1).toReal * ‖Y‖ := by
      refine Summable.of_nonneg_of_le (fun X => by unfold farW; split_ifs <;> positivity)
        (fun X => ?_) ((Lib.OneStep.summable_cNorm W 1).mul_left 2 |>.mul_right ‖Y‖)
      unfold farW
      split_ifs <;> first | (simp; done) | (simp; positivity)
    have hn := norm_tsum_le_tsum_norm ((hsum U x).sub (hsum V x)).norm
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans ?_
    exact Summable.tsum_le_tsum (fun X => term_diff_le W U V e R hUV x X Y)
      ((hsum U x).sub (hsum V x)).abs hs2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
  have hs2 : ∀ x : Pt (Torus L), Summable fun X => 2 * farW e R x X * (cNorm (W.a X) X 1).toReal * ‖Y‖ :=
    fun x => Summable.of_nonneg_of_le (fun X => by unfold farW; split_ifs <;> positivity)
      (fun X => by unfold farW; split_ifs <;> first | (simp; done) | (simp; positivity))
      ((Lib.OneStep.summable_cNorm W 1).mul_left 2 |>.mul_right ‖Y‖)
  rw [← Summable.tsum_finsetSum fun x _ => hs2 x, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  have hs3 : Summable fun X : Finset (Link ℤ) => 2 * ((if R ≤ dOrigin X then (X.card : ℝ) else 0) *
      (cNorm (W.a X) X 1).toReal * ‖Y‖) := by
    refine Summable.mul_left 2 (Summable.mul_right ‖Y‖ ?_)
    obtain ⟨K₀, hK₀, hK⟩ := Lib.Graphs.pow_le_mul_exp W.c_pos 1
    refine Summable.of_nonneg_of_le (fun X => by split_ifs <;> positivity) (fun X => ?_)
      ((Lib.OneStep.summable_cNorm_weight W 1).mul_left K₀)
    split_ifs
    · have h1 : (X.card : ℝ) ≤ K₀ * Real.exp (c * dOrigin X) := by
        have := hK (dOrigin X); rw [pow_one] at this
        exact le_trans (by exact_mod_cast Lib.Graphs.card_le_dOrigin X) this
      calc (X.card : ℝ) * (cNorm (W.a X) X 1).toReal
          ≤ K₀ * Real.exp (c * dOrigin X) * (cNorm (W.a X) X 1).toReal := by gcongr
        _ = _ := by ring
    · simp only [zero_mul]; positivity
  refine Summable.tsum_le_tsum (fun X => ?_) (summable_sum fun x _ => hs2 x) hs3
  have hs := sum_farW_le e R X
  have e1 : ∑ x : Pt (Torus L), 2 * farW e R x X * (cNorm (W.a X) X 1).toReal * ‖Y‖ =
      2 * ((∑ x : Pt (Torus L), farW e R x X) * (cNorm (W.a X) X 1).toReal * ‖Y‖) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  gcongr

end YMFlow.M2.Proofs.BypartsP
