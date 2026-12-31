module

public import SigmaModel.Statements.Cal.FailureSteps
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Measurability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# `CalFailureCount.proof_of`, P2:L4617–4632
The union over the records, and the geometric sum over their lengths. The word law on a
selection is the image of the full law with the other labels compelled to succeed.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist

private theorem exists_log_small (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, K*(1+Real.log b)^K ≤ δ*b := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := K)).def
    (show 0 < δ/((K+1 : ℝ)*2^K) by positivity)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h
  refine ⟨max B (Real.exp 1), (Real.one_le_exp zero_le_one).trans (le_max_right _ _),
    fun b hb => ?_⟩
  have h1 : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le ((le_max_right _ _).trans hb))]
    exact (le_max_right _ _).trans hb
  have hb0 : 0 < b := (Real.exp_pos 1).trans_le ((le_max_right _ _).trans hb)
  have h2 := hB b ((le_max_left _ _).trans hb)
  simp only [id, Real.norm_eq_abs, abs_of_pos hb0, abs_of_nonneg (pow_nonneg
    (zero_le_one.trans h1) K)] at h2
  have h3 : (1+Real.log b)^K ≤ 2^K*Real.log b^K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) K
  calc (K : ℝ)*(1+Real.log b)^K ≤ (K+1 : ℝ)*(2^K*Real.log b^K) := by
        refine mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    _ ≤ (K+1 : ℝ)*(2^K*(δ/((K+1 : ℝ)*2^K)*b)) := by gcongr
    _ = δ*b := by field_simp

private theorem measurableSet_shape {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (d : StepData X Y (Site R R) J n) (p : Shape J d.budget → Prop) :
    MeasurableSet {z : State X Y n × d.Word | p z.2.1} := by
  have h : MeasurableSet {g : d.Word | p g.1} := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
    change MeasurableSet {x : (s.1 → ℝ) × Marks d.rules s | p s}
    exact MeasurableSet.const _
  exact measurable_snd h

private theorem sum_tail {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1/2) (a N : ℕ) :
    ∑ t ∈ Finset.Ico a N, x^t ≤ 2*x^a := by
  refine (geom_sum_Ico_le_of_lt_one hx.le (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_pos hx a]

theorem CalFailureCount.proof_of (run : HistoryRestrictedRun.Stmt)
    (mass : CalTraceMass.Stmt) (cover : CalTraceCover.Stmt) : CalFailureCount.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨c, b₁, hc, hb₁, mass⟩ := mass n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨K, cover⟩ := cover n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨b₂, hb₂, hlog⟩ := exists_log_small K (c/2) (by positivity)
  refine ⟨c/4, max b₁ (max b₂ (4*Real.log 2/c)), by positivity, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hr hs hom S I hIS
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb3 : 4*Real.log 2/c ≤ d.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hbpos : 0 < d.b := one_pos.trans_le (hb₁.trans hb1)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hprob, -, hmap⟩ := run n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hr hs S ∅
  have hE := measurableSet_shape d fun s => I ⊆ s.failures
  refine ⟨hprob, hE, ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  have ha : 1 ≤ I.card := hI.card_pos
  let F := ∅ ∪ d.forceOutside S
  have hres : Measurable fun g : d.Word => g.restrict S := fun t ht =>
    MovesMixture.measurableSet_sigma_iff.mpr fun s => HistoryRunLaw.measurable_restrict s S ht
  have hmeas : Measurable (fun z : State X Y n × d.Word => (z.1, z.2.restrict S)) :=
    measurable_fst.prodMk (hres.comp measurable_snd)
  obtain ⟨Q, hQ, hcover⟩ := cover R hR X Y J d hr hs F I hI
  let x := Real.exp (-(c/2)*d.b)
  have hx0 : 0 < x := Real.exp_pos _
  have hhalf : Real.exp (-(c/4)*d.b) ≤ 1/2 := by
    rw [div_le_iff₀ hc] at hb3
    rw [show (1/2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsq : x = Real.exp (-(c/4)*d.b)*Real.exp (-(c/4)*d.b) := by
    change Real.exp (-(c/2)*d.b) = _
    rw [← Real.exp_add]; congr 1; ring
  have hx2 : x ≤ 1/2 := by
    rw [hsq]; nlinarith [Real.exp_pos (-(c/4)*d.b)]
  have hterm : ∀ t, 1 ≤ t → ∑ q ∈ Q t, d.runLaw F (Cal.traceEvent d F q) ≤
      ENNReal.ofReal (x^t) := by
    intro t ht
    calc ∑ q ∈ Q t, d.runLaw F (Cal.traceEvent d F q)
        ≤ ∑ _q ∈ Q t, ENNReal.ofReal (Real.exp (-c*d.b*t)) :=
          Finset.sum_le_sum fun q _ => mass R hR X Y J d hb1 hr hs hom F t ht q
      _ = ENNReal.ofReal ((Q t).card*Real.exp (-c*d.b*t)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (x^t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_right (hQ t) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_right (hlog d.b hb2) (Nat.cast_nonneg (α := ℝ) t)
          linarith
  have hrun := HistoryPrefixRun.ae_run (d := d) hr.normalized F
    (HistoryPrefixEndpoints.measurable_inWeight hr)
  have hle : d.restrictedRunLaw S ∅ {z | I ⊆ z.2.1.failures} ≤
      ENNReal.ofReal (2*x^I.card) := by
    rw [← hmap, Measure.map_apply hmeas hE]
    calc d.runLaw F ((fun z : State X Y n × d.Word => (z.1, z.2.restrict S)) ⁻¹'
          {z | I ⊆ z.2.1.failures})
        ≤ d.runLaw F (⋃ t ∈ Finset.Ico I.card (d.budget+1), ⋃ q ∈ Q t,
            Cal.traceEvent d F q) := by
          refine measure_mono_ae ?_
          filter_upwards [hrun] with z hz hzI
          have hzI' : I ⊆ (z.2.restrict S).1.failures := hzI
          rw [HistoryRunLaw.failures_restrict] at hzI'
          obtain ⟨t, hat, q, hq, hzq⟩ := hcover z hz.1 hz.2.1.1 hz.2.1.2 hz.2.2
            (hzI'.trans Finset.inter_subset_left)
          have htb : t ≤ d.budget := by
            obtain ⟨-, sel, hnd, -, -, hsel⟩ := hzq
            have h1 : sel.length = t := by simpa using congrArg List.length hsel
            have h2 := hnd.length_le_card
            rw [Fintype.card_fin, h1] at h2
            have h3 := z.2.1.2.1.isLt
            omega
          exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Ico.mpr ⟨hat, by omega⟩,
            Set.mem_iUnion₂.mpr ⟨q, hq, hzq⟩⟩
      _ ≤ ∑ t ∈ Finset.Ico I.card (d.budget+1), ENNReal.ofReal (x^t) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          exact (measure_biUnion_finset_le _ _).trans
            (hterm t (ha.trans (Finset.mem_Ico.mp ht).1))
      _ ≤ ENNReal.ofReal (2*x^I.card) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => (pow_pos hx0 t).le]
          exact ENNReal.ofReal_le_ofReal (sum_tail hx0 hx2 _ _)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), hsq, mul_pow]
  have he : Real.exp (-(c/4)*d.b*I.card) = Real.exp (-(c/4)*d.b)^I.card := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he]
  have h0 : 0 < Real.exp (-(c/4)*d.b)^I.card := pow_pos (Real.exp_pos _) _
  have h1 : Real.exp (-(c/4)*d.b)^I.card ≤ 1/2 :=
    (pow_le_of_le_one (Real.exp_pos _).le (hhalf.trans (by norm_num)) (by omega)).trans hhalf
  nlinarith

end SigmaModel
