module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Proofs.Kcompare.Event
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Torus.RM1

/-!
# Kcompare, helper: chart derivatives, gauge invariance and coordinates (Step 3(a))

* `adSU` lemmas (copied from the Sbar helper);
* `chart_gauge`, `derivX_gauge_le`: for a gauge invariant `f`, `‖D^i f(gU)‖ ≤ ‖D^i f(U)‖` on the
  fields supported on a set `X` of links;
* `derivX_le_coord`: `‖D^i f(U)‖` on `X` is at most the sum of the absolute values of the coordinate
  derivatives `D^i[A ↦ f(exp(A)U)](0)` in the basis directions `X_a δ_e`, `e ∈ X`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ}

variable {R : Type} [CommRing R] [DecidableEq R]

/-- `b ↦ (Ad_{g(e.1)⁻¹} b_e)_e` on the variables `X → 𝔰𝔲(N)`. -/
def adG (g : Gauge R N) (X : Finset (Link R)) : (X → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun e => (Lib.SUChart.adLin (g e.1.1)⁻¹).comp (LinearMap.proj e))

omit [CommRing R] [DecidableEq R] in
theorem adG_apply (g : Gauge R N) (X : Finset (Link R)) (b : X → Lie N) (e : X) :
    adG g X b e = adSU (g e.1.1)⁻¹ (b e) := rfl

omit [CommRing R] in
theorem extendZero_adG (g : Gauge R N) (X : Finset (Link R)) (b : X → Lie N) :
    extendZero X (adG g X b) = fun e => adSU (g e.1)⁻¹ (extendZero X b e) := by
  funext e
  by_cases he : e ∈ X
  · simp [extendZero, he, adG_apply]
  · simp [extendZero, he, Lib.SUChart.adSU_zero]

/-- The chart of a gauge invariant function at `gU` is the chart at `U` composed with `Ad_g⁻¹`. -/
theorem chart_gauge (f : Field R (SU N) → ℝ) (hf : GaugeInv f) (g : Gauge R N) (U : Field R (SU N))
    (X : Finset (Link R)) (b : X → Lie N) :
    chart f X (gaugeAct g U) b = chart f X U (adG g X b) := by
  have h : expMul (extendZero X b) (gaugeAct g U) =
      gaugeAct g (expMul (extendZero X (adG g X b)) U) := by
    funext e
    simp only [expMul, gaugeAct, extendZero_adG, Lib.SUChart.expSU_adSU]
    group
  unfold chart
  rw [h]
  exact hf _ _

omit [CommRing R] [DecidableEq R] in
theorem norm_adG_le (g : Gauge R N) (X : Finset (Link R)) : ‖adG g X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun e => ?_
  rw [adG_apply, Lib.SUChart.norm_adSU]
  exact norm_le_pi_norm b e

/-- `‖D^i f(gU)‖ ≤ ‖D^i f(U)‖` for a gauge invariant `f`. -/
theorem derivX_gauge_le (f : Field R (SU N) → ℝ) (hf : GaugeInv f) (g : Gauge R N)
    (U : Field R (SU N)) (X : Finset (Link R)) (i : ℕ) (hc : ContDiffAt ℝ i (chart f X U) 0) :
    ‖derivX f X (gaugeAct g U) i‖ ≤ ‖derivX f X U i‖ := by
  have e1 : chart f X (gaugeAct g U) = chart f X U ∘ adG g X := funext (chart_gauge f hf g U X)
  unfold derivX
  rw [e1]
  have hc' : ContDiffAt ℝ i (chart f X U) (adG g X 0) := by rw [map_zero]; exact hc
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 (hc'.eventually (by simp))
  have hon : ContDiffOn ℝ i (chart f X U) t := fun y hy => (ht y hy).contDiffWithinAt
  have hu : IsOpen (adG g X ⁻¹' t) := hto.preimage (adG g X).continuous
  have h1 := (adG g X).iteratedFDerivWithin_comp_right hon hto.uniqueDiffOn hu.uniqueDiffOn hxt le_rfl
  rw [iteratedFDerivWithin_of_isOpen i hu hxt, iteratedFDerivWithin_of_isOpen i hto hxt] at h1
  rw [h1, map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _ : Fin i, ‖adG g X‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) fun _ _ => norm_adG_le g X
  calc ‖iteratedFDeriv ℝ i (chart f X U) 0‖ * ∏ _ : Fin i, ‖adG g X‖
      ≤ ‖iteratedFDeriv ℝ i (chart f X U) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _

/-- The restriction to all links, `A ↦ (A_e)_{e ∈ univ}`. -/
def resU (L : ℕ+) : Field (Torus L) (Lie N) →L[ℝ] (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A e => A e.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- `f(exp(A)U)` as a function of the Lie field `A`. -/
def coordFn {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) :
    Field (Torus L) (Lie N) → ℝ := fun A => f (expMul A U)

theorem coordFn_eq {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) :
    coordFn f U = chart f Finset.univ U ∘ resU L := by
  funext A
  simp only [coordFn, chart, Function.comp]
  congr 2
  funext e
  simp [extendZero, resU]

theorem chart_eq_coordFn {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N))
    (X : Finset (Link (Torus L))) : chart f X U = coordFn f U ∘ Lib.Torus.ezL X := rfl

/-- `IsCk` on all links gives the smoothness of `A ↦ f(exp(A)U)` at `0`. -/
theorem coordFn_contDiffAt {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} {k : ℕ}
    (hf : IsCk (k : WithTop ℕ∞) f Finset.univ) (U : Field (Torus L) (SU N)) :
    ContDiffAt ℝ k (coordFn f U) 0 := by
  rw [coordFn_eq]
  have h : ContDiffAt ℝ k (chart f Finset.univ U) (resU L 0) := by rw [map_zero]; exact hf U
  exact h.comp 0 (resU L).contDiff.contDiffAt

theorem chart_contDiffAt {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} {k : ℕ}
    (hf : IsCk (k : WithTop ℕ∞) f Finset.univ) (U : Field (Torus L) (SU N))
    (X : Finset (Link (Torus L))) : ContDiffAt ℝ k (chart f X U) 0 := by
  rw [chart_eq_coordFn]
  have h : ContDiffAt ℝ k (coordFn f U) (Lib.Torus.ezL X 0) := by rw [map_zero]; exact coordFn_contDiffAt hf U
  exact h.comp 0 (Lib.Torus.ezL X).contDiff.contDiffAt

/-- The expansion of `extendZero X a` in the basis directions at the links of `X`. -/
theorem extendZero_expand {L : ℕ+} (X : Finset (Link (Torus L))) (a : X → Lie N) :
    extendZero X a = ∑ p : X × LieIdx N, inner ℝ (lieBasis N p.2) (a p.1) • atLink p.1.1 (lieBasis N p.2) := by
  funext e
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  by_cases he : e ∈ X
  · rw [Finset.sum_eq_single (⟨e, he⟩ : X)]
    · simp only [extendZero, he, dif_pos, Pi.smul_apply, atLink, Pi.single_eq_same]
      exact ((lieBasis N).sum_repr' (a ⟨e, he⟩)).symm
    · intro x _ hx
      refine Finset.sum_eq_zero fun k _ => ?_
      have : e ≠ x.1 := fun h => hx (Subtype.ext h.symm)
      simp [atLink, this]
    · simp
  · simp only [extendZero, he, dif_neg, not_false_eq_true]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    have : e ≠ x.1 := fun h => he (h ▸ x.2)
    simp [atLink, this]

/-- **The coordinate bound**: `‖D^i f(U)‖` on the fields supported on `X` is at most the sum of the
absolute values of the coordinate derivatives in the basis directions at the links of `X`. -/
theorem derivX_le_coord {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} {i : ℕ}
    (hf : IsCk (i : WithTop ℕ∞) f Finset.univ) (U : Field (Torus L) (SU N))
    (X : Finset (Link (Torus L))) :
    ‖derivX f X U i‖ ≤ ∑ t : Fin i → X × LieIdx N,
      |iteratedFDeriv ℝ i (coordFn f U) 0 (fun k => atLink (t k).1.1 (lieBasis N (t k).2))| := by
  unfold derivX
  rw [chart_eq_coordFn]
  have hc : ContDiffAt ℝ i (coordFn f U) (Lib.Torus.ezL X 0) := by
    rw [map_zero]; exact coordFn_contDiffAt hf U
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor (Lib.Torus.ezL X) hc, map_zero]
  set M := iteratedFDeriv ℝ i (coordFn f U) 0
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Lib.Torus.ezL_apply]
  rw [show (fun k => extendZero X (v k)) = fun k => ∑ p : X × LieIdx N,
      inner ℝ (lieBasis N p.2) (v k p.1) • atLink p.1.1 (lieBasis N p.2) from
    funext fun k => extendZero_expand X (v k)]
  rw [ContinuousMultilinearMap.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1, one_mul]
  exact norm_le_pi_norm (v k) (t k).1

end YMFlow.M1.Kcompare
