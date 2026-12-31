module

public import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import KPZ.Proofs.Common.GaussianKernels

/-!
# Upper means for pieces with a fixed endpoint

The heat-kernel cost makes the box estimates summable over squares of side
`√(t B)`, as in the proof of Lemma 9.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace KPZ.SampledIntervalProof

private theorem abs_int_exp_summable {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℤ => Real.exp (-(c * |(j : ℝ)|)) := by
  let q := Real.exp (-c)
  have hq : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr hc)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  have he (j : ℤ) : Real.exp (-(c * |(j : ℝ)|)) = q ^ j.natAbs := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  refine Summable.of_nat_of_neg_add_one (hg.congr ?_) (((summable_nat_add_iff 1).2 hg).congr ?_)
  · intro j
    rw [he, Int.natAbs_natCast]
  · intro j
    rw [he]
    rfl

private theorem lattice_exp_summable {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℤ × ℤ => Real.exp (-(c * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / 2))) := by
  have hs := abs_int_exp_summable (show 0 < c / 2 by positivity)
  let G (j : ℤ) := Real.exp (-(c / 2 * |(j : ℝ)|))
  have hsG : Summable G := hs
  have hp : Summable (fun j : ℤ × ℤ => G j.1 * G j.2) :=
    (summable_prod_of_nonneg (f := fun j : ℤ × ℤ => G j.1 * G j.2)
      (fun j => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).2
      ⟨fun j => hsG.mul_left (G j), (hsG.mul_right (∑' j, G j)).congr fun j => by
        exact (tsum_mul_left (a := G j)).symm⟩
  refine hp.congr fun j => ?_
  dsimp only [G]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem measurable_exists_excess {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] {f : E → Ω → ℝ}
    (hm : ∀ x, Measurable (f x)) (hc : ∀ ω, Continuous fun x => f x ω) (u : ℝ) :
    MeasurableSet {ω | ∃ x, u < f x ω} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have he : {ω | ∃ x, u < f x ω} = ⋃ x : D, {ω | u < f x ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨?_, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hDy, hy⟩ := hDd.exists_mem_open
      (isOpen_lt continuous_const (hc ω)) (show {y | u < f y ω}.Nonempty from ⟨x, hx⟩)
    exact ⟨⟨y, hDy⟩, hy⟩
  rw [he]
  have := hDc.to_subtype
  exact MeasurableSet.iUnion fun x => measurableSet_lt measurable_const (hm x)

private theorem square_cover_with_cost {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (x : Plane) :
    ∃ j : ℤ × ℤ,
      x ∈ closedSquare (WithLp.toLp 2 (fun k : Fin 2 => Real.sqrt (t * B) *
        ((if k = 0 then j.1 else j.2 : ℤ) + (1 / 2 : ℝ)))) (Real.sqrt (t * B)) ∧
      B * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / 2 - 2) ≤ ‖x‖ ^ 2 / (2 * t) := by
  let L := Real.sqrt (t * B)
  have hL : 0 < L := Real.sqrt_pos.2 (mul_pos ht hB)
  have hLsq : L ^ 2 = t * B := Real.sq_sqrt (mul_nonneg ht.le hB.le)
  let m (k : Fin 2) := ⌊x k / L⌋
  have hm₁ (k : Fin 2) : (m k : ℝ) ≤ x k / L := Int.floor_le _
  have hm₂ (k : Fin 2) : x k / L < (m k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨(m 0, m 1), ?_, ?_⟩
  · intro k
    have he : (if k = 0 then m 0 else m 1) = m k := by fin_cases k <;> simp
    rw [show (WithLp.toLp 2 (fun k : Fin 2 => L *
      ((if k = 0 then m 0 else m 1 : ℤ) + (1 / 2 : ℝ)))) k =
        L * ((m k : ℝ) + 1 / 2) by rw [PiLp.toLp_apply, he]]
    have h₁ := (le_div_iff₀ hL).1 (hm₁ k)
    have h₂ := (div_lt_iff₀ hL).1 (hm₂ k)
    exact abs_le.2 ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · have hb (k : Fin 2) : |(m k : ℝ)| ≤ (x k / L) ^ 2 + 2 := by
      have hh : |(m k : ℝ) - x k / L| ≤ 1 :=
        abs_le.2 ⟨by linarith [hm₂ k], by linarith [hm₁ k]⟩
      have H := abs_add_le ((m k : ℝ) - x k / L) (x k / L)
      rw [sub_add_cancel] at H
      calc
        _ ≤ 1 + |x k / L| := H.trans (add_le_add_left hh _)
        _ ≤ _ := by
          have h := sq_nonneg (|x k / L| - 1)
          have hh := abs_nonneg (x k / L)
          nlinarith only [h, hh, sq_abs (x k / L), sq_nonneg (x k / L)]
    have H := add_le_add (hb 0) (hb 1)
    rw [div_pow, div_pow, hLsq] at H
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h := (le_div_iff₀ (mul_pos ht hB)).1 (show |(m 0 : ℝ)| + |(m 1 : ℝ)| - 4 ≤
      ((x 0) ^ 2 + (x 1) ^ 2) / (t * B) by rw [add_div]; linarith only [H])
    apply (le_div_iff₀ (by positivity)).2
    convert h using 1
    ring

/-- Apply the box estimate to a random endpoint under a coupling with noise marginal `P`. -/
public theorem mean_freeHeight_le_of_box (h : BoxUpper.Stmt) (η : Mollifier) (Cw : ℝ)
    (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ t B : ℝ, 4 ≤ t → 1 ≤ B → hatGrowthSize η d v P ξ t + Real.log t ≤ B →
    ∀ (μ : Measure (Ω × Path)) [IsProbabilityMeasure μ], μ.map Prod.fst = P →
    ∀ (left : Bool) (X : Ω × Path → Plane),
      let a := fun p => if left then X p else 0
      let b := fun p => if left then 0 else X p
      let F := fun p => freeHeight η d v ξ 0 t (a p) (b p) p.1
      Measurable X → Integrable F μ →
      (∫ p, F p ∂μ) ≤ velocity η d v P ξ * t + K * B := by
  obtain ⟨C, c, hC, hc, hbox⟩ := h η Cw hCw 1 le_rfl
  let w (j : ℤ × ℤ) := (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / 2
  let g (j : ℤ × ℤ) := Real.exp (-(c * w j))
  have hg : Summable g := lattice_exp_summable hc
  let T := ∑' j, g j
  have hT : 0 ≤ T := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨2 + C * T / c, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t B ht hB hsize μ _ hm left X a b F hX hF
  let γ := velocity η d v P ξ
  have ht₂ : 0 + 2 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hB₀ : 0 < B := by linarith
  have hCvx := Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 t ht₂
  let H (x : Plane) (ω : Ω) :=
    twoEndedHeight η d v ξ 0 t (if left then x else 0) (if left then 0 else x) ω
  have hHm (x : Plane) : Measurable (H x) := hCvx.2.1 _ _
  have hHc (ω : Ω) : Continuous fun x => H x ω := by
    have hh : Continuous (fun x : Plane => ((if left then x else 0), (if left then 0 else x))) := by
      cases left
      · exact continuous_const.prodMk continuous_id
      · exact continuous_id.prodMk continuous_const
    have Hc : Continuous (fun z : Plane × Plane => twoEndedHeight η d v ξ 0 t z.1 z.2 ω) :=
      hCvx.2.2.2 ω
    have Hcomp := Hc.comp hh
    exact Hcomp
  have hFform (p : Ω × Path) :
      F p = H (X p) p.1 - Real.log (2 * Real.pi * t) - ‖X p‖ ^ 2 / (2 * t) := by
    dsimp only [F, a, b, H, freeHeight]
    rw [sub_zero, KPZ.log_heatKernel ht₀]
    cases left <;> simp only [Bool.false_eq_true, ite_true, ite_false, sub_zero,
      zero_sub, norm_neg] <;> ring
  have hL : 0 ≤ Real.sqrt (t * B) := Real.sqrt_nonneg _
  let center (j : ℤ × ℤ) : Plane :=
    WithLp.toLp 2 (fun k : Fin 2 => Real.sqrt (t * B) *
      ((if k = 0 then j.1 else j.2 : ℤ) + (1 / 2 : ℝ)))
  let f (p : Ω × Path) := max ((F p - (γ * t + 2 * B)) / B) 0
  have hfm : Measurable f := by
    rw [show f = fun p => max ((H (X p) p.1 - Real.log (2 * Real.pi * t) -
      ‖X p‖ ^ 2 / (2 * t) - (γ * t + 2 * B)) / B) 0 by funext p; rw [← hFform]]
    have hjoint : Measurable (Function.uncurry H) :=
      measurable_uncurry_of_continuous_of_measurable hHc hHm
    have hM := hjoint.comp
      (hX.prodMk measurable_fst)
    exact (((hM.sub_const _).sub ((hX.norm.pow_const 2).div_const _)).sub_const _).div_const _ |>.max
      measurable_const
  have htail (z : ℝ) (hz : 0 ≤ z) :
      μ {p | z < f p} ≤ ENNReal.ofReal ((C * T) * Real.exp (-c * z)) := by
    let E (j : ℤ × ℤ) := {ω | ∃ x ∈ closedSquare (center j) (Real.sqrt (t * B)),
      γ * t + (z + w j) * B < H x ω}
    have hE (j : ℤ × ℤ) : MeasurableSet (E j) := by
      have HH := measurable_exists_excess
        (E := closedSquare (center j) (Real.sqrt (t * B)))
        (fun x => hHm x) (fun ω => (hHc ω).comp continuous_subtype_val) (γ * t + (z + w j) * B)
      have he : E j = {ω | ∃ x : closedSquare (center j) (Real.sqrt (t * B)),
          γ * t + (z + w j) * B < H x ω} := by
        ext ω
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, hh⟩
          exact ⟨⟨x, hx⟩, hh⟩
        · rintro ⟨x, hx⟩
          exact ⟨x, x.property, hx⟩
      exact he ▸ HH
    have hEb (j : ℤ × ℤ) : P (E j) ≤ ENNReal.ofReal ((C * Real.exp (-c * z)) * g j) := by
      have hwj : 0 ≤ w j := by unfold w; positivity
      have he : Real.exp (-(c * (z + w j))) = Real.exp (-c * z) * g j := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← ofReal_measureReal (μ := P)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← he]
      have hzero : (0 : Plane) ∈ closedSquare 0 0 := by
        intro j
        simp
      have hmain := hbox Ω P ξ hξ d v hw t B ht hB (by simpa only [one_mul] using hsize)
      cases left
      · refine le_trans (measureReal_mono ?_) (hmain 0 (center j) 0 (Real.sqrt (t * B))
          le_rfl hL hL le_rfl (z + w j) (add_nonneg hz hwj))
        rintro ω ⟨x, hx, hh⟩
        exact ⟨0, hzero, x, hx, hh⟩
      · refine le_trans (measureReal_mono ?_) (hmain (center j) 0 (Real.sqrt (t * B)) 0
          hL le_rfl le_rfl hL (z + w j) (add_nonneg hz hwj))
        rintro ω ⟨x, hx, hh⟩
        exact ⟨x, hx, 0, hzero, hh⟩
    have hsub : {p | z < f p} ⊆ Prod.fst ⁻¹' (⋃ j, E j) := by
      intro p hp
      obtain ⟨j, hj, hjcost⟩ := square_cover_with_cost ht₀ hB₀ (X p)
      have hh : z * B < F p - (γ * t + 2 * B) :=
        (lt_div_iff₀ hB₀).1 ((lt_max_iff.1 hp).resolve_right (not_lt.mpr hz))
      rw [hFform] at hh
      have hπ : 0 ≤ Real.log (2 * Real.pi * t) := Real.log_nonneg (by
        nlinarith only [ht, Real.pi_gt_three, mul_nonneg (show 0 ≤ t - 4 by linarith)
          (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])])
      exact mem_iUnion.2 ⟨j, X p, hj, by
        change B * (w j - 2) ≤ _ at hjcost
        linarith only [hh, hπ, hjcost]⟩
    calc
      _ ≤ μ (Prod.fst ⁻¹' (⋃ j, E j)) := measure_mono hsub
      _ = P (⋃ j, E j) := by rw [← Measure.map_apply measurable_fst (MeasurableSet.iUnion hE), hm]
      _ ≤ ∑' j, P (E j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal ((C * Real.exp (-c * z)) * g j) := ENNReal.tsum_le_tsum hEb
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold g; positivity) (hg.mul_left _),
          tsum_mul_left]
        change ENNReal.ofReal ((C * Real.exp (-c * z)) * T) = _
        rw [mul_right_comm]
  obtain ⟨hfi, hfb⟩ := integrable_of_exp_tail hfm (fun _ => le_max_right _ _) (by positivity) hc htail
  have hU : Integrable (fun p => γ * t + 2 * B + B * f p) μ :=
    (integrable_const _).add (hfi.const_mul _)
  have hle (p : Ω × Path) : F p ≤ γ * t + 2 * B + B * f p := by
    have H : (F p - (γ * t + 2 * B)) / B ≤ f p := le_max_left _ _
    have H' := (div_le_iff₀ hB₀).1 H
    linarith only [H']
  calc
    _ ≤ _ := integral_mono hF hU hle
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (show Integrable (fun p => B * f p) μ from hfi.const_mul _),
        integral_const, integral_const_mul]
      simp only [probReal_univ, one_smul]
      have hh := mul_le_mul_of_nonneg_left hfb hB₀.le
      linarith only [hh]

end KPZ.SampledIntervalProof
