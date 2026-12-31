module

public import KPZ.Proofs.Sec11.Kernels.Modulus
public import KPZ.Proofs.Sec11.Kernels.CutMeas
import KPZ.Proofs.Sec11.Kernels.CutLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Paper 2, Lemma 8.2(ii): the confinement radius `N_T` and its `L^p` bound

In the proof of Lemma 11.2(ii) of the original paper (`KernelEstimates.cut_limit`,
`Proofs/Sec11/Kernels/CutLimit.lean`) the maximisers are confined to `B_{M+N}` with
`N = 1 + c V`, where `V` is the gain envelope of the two pieces (`gainEnvelope`), whose `L^p` norms
are bounded for large `n` by `envelope_bound`, for every `p`. That proof records only that `N` is
bounded in probability (from the `L¹` bound). Here the construction and the confinement are copied
from `cut_limit` (with its private lemma `radius_bounded`), and the `L^p` bound on `N` is added:
paper 2, `08-limits.tex:84–100`, "`N_T` is a random variable with `limsup_T ‖N_T‖_p < ∞`".
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Strong.KernelClauses

open KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

open Classical in
private theorem radius_bounded {S : ℕ → KernelScale Cw} {V : (n : ℕ) → (S n).Ω → ℝ≥0∞}
    {B c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ n in atTop, Measurable (V n) ∧ eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B) :
    let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
    IsBoundedInProbability (fun n => (S n).P) N := by
  classical
  let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
  have hm (n : ℕ) : Measurable (N n) := by
    by_cases h : Measurable (V n)
    · simp only [N, ite_eq_left h]
      exact ((ENNReal.measurable_toReal.comp h).const_mul c).const_add 1
    · simpa only [N, ite_eq_right h] using (measurable_const (a := (0 : ℝ)))
  refine ⟨fun n => (hm n).aemeasurable, ?_⟩
  have hRT : Tendsto (fun R : ℝ => (R - 1) / c) atTop atTop := by
    simpa only [sub_eq_add_neg, div_eq_mul_inv, id_eq] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).atTop_mul_const (inv_pos.2 hc)
  refine tendsto_const_nhds.squeeze' ((tail_majorant_tendsto B).comp hRT)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hV] with n hn
  refine (measure_mono ?_).trans (tail_one hn.1 (div_pos (sub_pos.2 hR) hc) hn.2)
  intro ω hω
  change R < N n ω at hω
  rw [show N n ω = 1 + c * (V n ω).toReal by simp only [N, ite_eq_left hn.1]] at hω
  have hh : (R - 1) / c < (V n ω).toReal := (div_lt_iff₀ hc).2 (by linarith)
  change ENNReal.ofReal ((R - 1) / c) < V n ω
  by_cases hf : V n ω = ∞
  · rw [hf]
    exact ENNReal.ofReal_lt_top
  · exact (ENNReal.ofReal_lt_ofReal_iff ((div_pos (sub_pos.2 hR) hc).trans hh)).2 hh |>.trans_eq
      (ENNReal.ofReal_toReal hf)

open Classical in
/-- The `L^p` norm of `N = 1 + c V` from that of `V`. -/
private theorem norm_radius {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p c B : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hB0 : 0 ≤ B)
    {V : Ω → ℝ≥0∞} (hV : Measurable V)
    (hB : eLpNorm V (ENNReal.ofReal p) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => if Measurable V then 1 + c * (V ω).toReal else 0)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (1 + c * B) := by
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hN : (fun ω => if Measurable V then 1 + c * (V ω).toReal else 0) =
      (fun _ : Ω => (1 : ℝ)) + fun ω => c * (V ω).toReal := by
    funext ω
    simp only [ite_eq_left hV, Pi.add_apply]
  have h2 : eLpNorm (fun ω => c * (V ω).toReal) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal c * eLpNorm V (ENNReal.ofReal p) P := by
    refine (eLpNorm_mono_enorm (g := fun ω => ENNReal.ofReal c * V ω)
      ((ENNReal.measurable_toReal.comp hV).const_mul c).aestronglyMeasurable
      fun ω => ?_).trans (norm_scaled hV.aestronglyMeasurable _ _)
    rw [Function.comp_apply, Real.enorm_of_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg),
      enorm_eq_self, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  rw [hN]
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' (NeZero.ne P), measure_univ,
    ENNReal.one_rpow, mul_one, enorm_one, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul hc.le]
  exact add_le_add le_rfl (h2.trans (mul_le_mul_right hB _))

/-- The confinement of Lemma 11.2(ii) of the original paper, with the `L^p` bounds on the radius `N`. -/
public theorem cut_confinement_Lp (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {M s u t : ℝ} (hM : 1 ≤ M) (hs : s < u) (ht : u < t) :
    ∃ N : (n : ℕ) → (S n).Ω → ℝ,
      IsBoundedInProbability (fun n => (S n).P) N ∧
      (∀ p : ℝ, 1 ≤ p → ∃ B : ℝ, ∀ᶠ n in atTop,
        eLpNorm (N n) (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal B) ∧
      (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, 0 ≤ N n ω ∧
        ∀ x y : Plane, ‖x‖ < M → ‖y‖ < M →
          IsAttainedMax (fun z => (S n).landscape η s u x z ω + (S n).landscape η u t z y ω)
            (cutMaximum (S n) η s u t x y ω) ∧
          ∀ z, (S n).landscape η s u x z ω + (S n).landscape η u t z y ω =
            cutMaximum (S n) η s u t x y ω → ‖z‖ < M + N n ω) := by
  classical
  let D := max 1 (t - s)
  let ε := min (min 1 (min (u - s) (t - u))) (1 / D)
  let α := δ / (2 + 2 * cStar)
  let β := 3 * δ / 4
  let q := δ / 4
  have hts : 0 < t - s := sub_pos.2 (hs.trans ht)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD := zero_lt_one.trans_le hD1
  have hε : 0 < ε := lt_min (lt_min one_pos (lt_min (sub_pos.2 hs) (sub_pos.2 ht))) (one_div_pos.2 hD)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεs : ε ≤ u - s := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεt : ε ≤ t - u := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεD : D ≤ 1 / ε := by
    apply (le_div_iff₀ hε).2
    simpa only [mul_comm] using (le_div_iff₀ hD).1 (show ε ≤ 1 / D from min_le_right _ _)
  have hα : α ≤ 1 := by
    have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
    exact (div_le_iff₀ (by positivity)).2 (by linarith [hg.2.1])
  have hβ : 0 ≤ β := by dsimp [β]; linarith [hg.1]
  have hβ' : β ≤ 1 := by dsimp [β]; linarith [hg.2.1, hg.2.2.1]
  have hq : 0 < q := by dsimp [q]; linarith [hg.1]
  let I : Finset (ℝ × ℝ) := {(s, u), (u, t)}
  have hI₁ : (s, u) ∈ I := Finset.mem_insert_self _ _
  have hI₂ : (u, t) ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hIs : u - s ≤ D := by linarith [le_max_right 1 (t - s)]
  have hIt : t - u ≤ D := by linarith [le_max_right 1 (t - s)]
  have hI (w : ℝ × ℝ) (hw : w ∈ I) : 0 < w.2 - w.1 ∧ w.2 - w.1 ≤ 1 / ε := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨sub_pos.2 hs, hIs.trans hεD⟩
    · rw [Finset.mem_singleton.1 hw]
      exact ⟨sub_pos.2 ht, hIt.trans hεD⟩
  obtain ⟨C, hC, henv⟩ := envelope_bound hbox hCw hg (p := 1) le_rfl hε hε1
  let B := 1 + I.card * C
  let V := fun n => gainEnvelope (S n) η α β I
  have hV : ∀ᶠ n in atTop, Measurable (V n) ∧ eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B := by
    simpa only [ENNReal.ofReal_one] using henv S hS I hI
  have hfinite : ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, V n ω ≠ ∞ :=
    hV.mono fun _ hn => ae_finite_enorm one_ne_zero ENNReal.one_ne_top (hn.2.trans_lt ENNReal.ofReal_lt_top)
  have hlong (n : ℕ) (ω : (S n).Ω) (hf : V n ω ≠ ∞) :
      weightedGain α (fun x z => (S n).gain η s u x z ω) ≤ ENNReal.ofReal (D * (V n ω).toReal) ∧
      weightedGain α (fun z y => (S n).gain η u t z y ω) ≤ ENNReal.ofReal (D * (V n ω).toReal) := by
    have hh (a b : ℝ) (hab : (a, b) ∈ I) (ha : a < b) (hb : b - a ≤ D) :=
      (gain_le_real_envelope (S n) η hab ha ω hf).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (duration_weight hβ hβ' (sub_pos.2 ha) hD1 hb) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)))
    exact ⟨hh s u hI₁ hs hIs, hh u t hI₂ ht hIt⟩
  let c := 20 * (t - s) * M * D
  have hc : 0 < c := by dsimp [c]; positivity
  let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
  refine ⟨N, radius_bounded hc hV, fun p hp => ?_, ?_⟩
  · obtain ⟨Cp, hCp, henvp⟩ := envelope_bound hbox hCw hg hp hε hε1
    refine ⟨1 + c * (1 + I.card * Cp), ?_⟩
    filter_upwards [henvp S hS I hI] with n hn
    exact norm_radius hp hc (by positivity) hn.1 hn.2
  · filter_upwards [hV, hfinite, hS.1.eventually_ge_atTop 1, eventually_admissible S hS hs,
      eventually_admissible S hS ht] with n hn hf hT hsu hut
    filter_upwards [hf] with ω hw
    have hT' := zero_lt_one.trans_le hT
    have hN : N n ω = 1 + c * (V n ω).toReal := by simp only [N, ite_eq_left hn.1]
    refine ⟨hN ▸ zero_le_one.trans (le_add_of_nonneg_right (mul_nonneg hc.le ENNReal.toReal_nonneg)), ?_⟩
    intro x y hx hy
    obtain ⟨ha, hb, _⟩ := cut_laplace (S n) hT' hsu hut hM (mul_nonneg hD.le ENNReal.toReal_nonneg)
      hα (hlong n ω hw).1 (hlong n ω hw).2 hx hy
    refine ⟨ha, fun z hz => (hb z hz).trans_le ?_⟩
    rw [hN]
    dsimp [c]
    apply le_of_eq
    ring

end KPZ.Strong.KernelClauses
