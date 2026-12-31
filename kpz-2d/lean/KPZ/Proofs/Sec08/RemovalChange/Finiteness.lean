module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Profile.Moments
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finiteness after integrating out a positive weight

A weight with mean one and a uniform second moment retains a uniformly positive fraction
of its mean on events with probability sufficiently close to one. Apply this to a sublevel
set of the reweighted mass, then use Tonelli to bound the original mass.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.Removal

/-- Uniform second moment for the exponential weight at a fixed path. -/
public theorem lintegral_weight_sq {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X : Path) :
    (∫⁻ ω, (ENNReal.ofReal (weight η d v ξ J X ω)) ^ 2 ∂P) =
      ENNReal.ofReal (Real.exp (∫ _ in J, periodize l (pairPotential η d v) 0)) := by
  have h := Foundations.moments η d v l hd hv hdl Ω P ξ hξ 2
    (fun _ => J) (fun _ => hJ) (fun _ => hJf) (fun _ => X)
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
    Finset.sum_empty, Set.inter_self, sub_self, add_zero] at h
  have hp (ω : Ω) : 0 ≤ weight η d v ξ J X ω := (Real.exp_pos _).le
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall fun ω => mul_nonneg (hp ω) (hp ω))]
  exact lintegral_congr fun ω => by rw [pow_two, ENNReal.ofReal_mul (hp ω)]

private theorem exists_small_tail {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∀ᵐ ω ∂P, F ω ≠ ⊤) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n : ℕ, P {ω | (n : ℝ≥0∞) < F ω} < δ := by
  let S : ℕ → Set Ω := fun n => {ω | (n : ℝ≥0∞) < F ω}
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hF
  have hanti : Antitone S := by
    intro i j hij ω hj
    exact (show (i : ℝ≥0∞) ≤ j from Nat.cast_le.2 hij).trans_lt hj
  have hzero : P (⋂ n, S n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hfin)
    intro ω hω hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    exact hn.not_gt (Set.mem_iInter.1 hω n)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  exact (ht.eventually (gt_mem_nhds hδ)).exists

private theorem lintegral_restrict_ge_half {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S)
    {w : Ω → ℝ≥0∞} (hw : Measurable w) (hm : ∫⁻ ω, w ω ∂P = 1)
    {C R : ℝ≥0∞} (hC : (∫⁻ ω, w ω ^ 2 ∂P) ≤ C)
    (hR : R ≠ 0) (hRt : R ≠ ⊤) (hCR : R⁻¹ * C ≤ 1 / 4)
    (hP : R * P Sᶜ ≤ 1 / 4) :
    1 / 2 ≤ ∫⁻ ω in S, w ω ∂P := by
  have hp (ω : Ω) :
      w ω ≤ S.indicator w ω + Sᶜ.indicator (fun _ => R) ω + R⁻¹ * w ω ^ 2 := by
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, Set.indicator_of_notMem
        (show ω ∉ Sᶜ from not_not_intro hω), add_zero, le_self_add]
    · simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem
        (show ω ∈ Sᶜ from hω), zero_add]
      by_cases hlt : w ω ≤ R
      · exact hlt.trans le_self_add
      · have hb : 1 ≤ R⁻¹ * w ω :=
          (ENNReal.inv_mul_cancel hR hRt).symm.le.trans (mul_le_mul_right (le_of_not_ge hlt) _)
        calc
          w ω ≤ (R⁻¹ * w ω) * w ω := by simpa only [one_mul] using mul_le_mul_left hb (w ω)
          _ ≤ R + R⁻¹ * w ω ^ 2 := by rw [mul_assoc, ← pow_two]; exact le_add_self
  have hi := lintegral_mono (μ := P) hp
  have hsum : Measurable (fun ω => S.indicator w ω + Sᶜ.indicator (fun _ => R) ω) :=
    (hw.indicator hS).add (measurable_const.indicator hS.compl)
  rw [hm, lintegral_add_left hsum,
    lintegral_add_left (hw.indicator hS), lintegral_indicator hS,
    lintegral_indicator_const hS.compl, lintegral_const_mul _ (hw.pow_const 2)] at hi
  have hle : 1 ≤ (∫⁻ ω in S, w ω ∂P) + (1 / 2 : ℝ≥0∞) := by
    calc
      1 ≤ ((∫⁻ ω in S, w ω ∂P) + R * P Sᶜ) +
          R⁻¹ * ∫⁻ ω, w ω ^ 2 ∂P := hi
      _ ≤ ((∫⁻ ω in S, w ω ∂P) + 1 / 4) + 1 / 4 :=
        add_le_add (add_le_add_right hP _) ((mul_le_mul_right hC _).trans hCR)
      _ = _ := by
        rw [add_assoc, ENNReal.div_add_div_same]
        congr 1
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num)).1
        norm_num [ENNReal.toReal_div]
  have hnum : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [ENNReal.div_add_div_same, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  exact (ENNReal.add_le_add_iff_right (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)).1
    (hnum.trans_le hle)

/-- Finite reweighted mass almost surely implies finite base mass, for any measurable
nonnegative path factor and a positive weight of uniformly bounded second moment. -/
public theorem finite_mass_of_reweight {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ≥0∞} (hg : Measurable g) {w : X × Ω → ℝ≥0∞} (hw : Measurable w)
    (hmean : ∀ x, (∫⁻ ω, w (x, ω) ∂P) = 1)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ x, (∫⁻ ω, w (x, ω) ^ 2 ∂P) ≤ C)
    (hfin : ∀ᵐ ω ∂P, (∫⁻ x, g x * w (x, ω) ∂μ) ≠ ⊤) :
    (∫⁻ x, g x ∂μ) ≠ ⊤ := by
  let F : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, g x * w (x, ω) ∂μ
  have hm : Measurable F := ((hg.comp measurable_fst).mul hw).lintegral_prod_left'
  let R : ℝ≥0∞ := 4 * (C + 1)
  have hR : R ≠ 0 := by positivity
  have hRt : R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hCt, by simp⟩)
  have hCR : R⁻¹ * C ≤ 1 / 4 := by
    calc
      R⁻¹ * C ≤ R⁻¹ * (C + 1) := mul_le_mul_right le_self_add _
      _ = 1 / 4 := by
        have hne : C + 1 ≠ 0 := by positivity
        have hnt : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCt, by simp⟩
        rw [show R = 4 * (C + 1) from rfl, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hne), mul_assoc,
          ENNReal.inv_mul_cancel hne hnt, mul_one, one_div]
  have hδ : 0 < (4 * R)⁻¹ := ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by norm_num) hRt)
  obtain ⟨n, hn⟩ := exists_small_tail hm hfin hδ
  let S := {ω | F ω ≤ (n : ℝ≥0∞)}
  have hS : MeasurableSet S := measurableSet_le hm measurable_const
  have hP : R * P Sᶜ ≤ 1 / 4 := by
    have hs : P Sᶜ ≤ (4 * R)⁻¹ := by
      simpa only [S, Set.compl_ofPred, not_le] using hn.le
    refine (mul_le_mul_right hs R).trans_eq ?_
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hR), mul_left_comm, ENNReal.mul_inv_cancel hR hRt, mul_one, one_div]
  have hhalf (x : X) : 1 / 2 ≤ ∫⁻ ω in S, w (x, ω) ∂P :=
    lintegral_restrict_ge_half hS (hw.comp measurable_prodMk_left) (hmean x) (hC x)
      hR hRt hCR hP
  have hbound : (∫⁻ ω in S, F ω ∂P) ≤ n := by
    refine (lintegral_mono_ae (g := fun _ => (n : ℝ≥0∞)) ?_).trans ?_
    · exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun _ h => h)
    · rw [setLIntegral_const]
      exact mul_le_of_le_one_right' (prob_le_one (μ := P))
  have hswap : (∫⁻ ω in S, F ω ∂P) =
      ∫⁻ x, g x * (∫⁻ ω in S, w (x, ω) ∂P) ∂μ := by
    unfold F
    have hwg : Measurable (Function.uncurry (fun ω x => g x * w (x, ω))) :=
      (hg.comp measurable_snd).mul (hw.comp measurable_swap)
    rw [lintegral_lintegral_swap hwg.aemeasurable]
    apply lintegral_congr
    intro x
    exact lintegral_const_mul _ (hw.comp measurable_prodMk_left)
  have hfinal : (∫⁻ x, g x ∂μ) * (1 / 2) ≤ n := by
    rw [← lintegral_mul_const _ hg]
    exact (lintegral_mono fun x => mul_le_mul_right (hhalf x) _).trans (hswap ▸ hbound)
  intro hinf
  rw [hinf, ENNReal.top_mul (by norm_num)] at hfinal
  exact (ENNReal.natCast_ne_top n) (top_le_iff.1 hfinal)

end KPZ.Removal
