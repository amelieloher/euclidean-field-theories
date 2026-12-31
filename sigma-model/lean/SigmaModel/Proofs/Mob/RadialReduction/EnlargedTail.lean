module

public import SigmaModel.Proofs.Mob.RadialReduction.WindowBudget
public import SigmaModel.Proofs.Spin.Prediction.Tail
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales

/-! L5196–L5212. The exceptional chord event on every enlarged output is small. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- A lifted window with at most b sites has superpolynomial chord tails.
Only the marginal estimates for its bonds enter the bound. -/
theorem enlarged_window_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n : ℕ}, ∀ b ≥ b₀, ∀ (S : Finset Lattice),
      (S.card:ℝ) ≤ b → ∀ μ : Measure (Config S n),
      (∀ e ∈ spinBonds S, μ {q | Real.log b / 3 <
        Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ (3/2 : ℝ)))) →
      μ {q | ¬ spinGood b 1 q} ≤ ENNReal.ofReal (b^(-M)) := by
  obtain ⟨t,ht,H⟩ := SpinPredictionBounds.superpolynomial_tail
    (M := M+2) hc hC 0
  refine ⟨max t (Real.exp 1),ht.trans_le (le_max_left _ _),?_⟩
  intro n b hb S hS μ htail
  have hbpos : 0 < b := zero_lt_one.trans (ht.trans_le ((le_max_left _ _).trans hb))
  have hlog : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
  have he (q : Config S n) (h : ¬ spinGood b 1 q) :
      q ∈ ⋃ e ∈ spinBonds S, {q : Config S n | Real.log b / 3 <
        Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} := by
    unfold spinGood at h
    push Not at h
    obtain ⟨e,he,h⟩ := h
    have hg := Real.sqrt_pos.mpr hbpos
    have hh := mul_lt_mul_of_pos_left h hg
    rw [one_mul,spinNoise,← mul_assoc,mul_inv_cancel₀ hg.ne',one_mul] at hh
    have hl : Real.log b / 3 ≤ Real.log b^2 := by nlinarith
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,hl.trans_lt hh⟩⟩
  have hcard : ((spinBonds S).card:ℝ) ≤ b^2 := by
    have h := Finset.card_filter_le (Finset.univ : Finset (S×S))
      (fun e => ∃ j : Fin 2, e.2.1 = e.1.1+unitStep j)
    have h' : (spinBonds S).card ≤ S.card^2 := by
      simpa [spinBonds,Fintype.card_prod,pow_two] using h
    exact (by exact_mod_cast h' : ((spinBonds S).card:ℝ) ≤ (S.card:ℝ)^2).trans
      (pow_le_pow_left₀ (by positivity) hS _)
  refine (measure_mono he).trans ((measure_biUnion_finset_le (μ := μ) _ _).trans
    ((Finset.sum_le_sum htail).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have htail' := H b ((le_max_left _ _).trans hb)
  simp only [pow_zero,mul_one] at htail'
  calc
    _ ≤ b^2 * (C * Real.exp (-c * Real.log b ^ (3/2:ℝ))) := by gcongr
    _ ≤ b^2 * b^(-(M+2)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hbpos]
      congr 1
      push_cast
      ring

/-- Convert the spatial chord moments to the cutoff tail of any enlarged
output window. This works directly with the period marginal. -/
theorem cutoff_tail_from_chords (Kc : ℝ) (hKc : 1 ≤ Kc) (p : ℝ≥0) (hp : 1 ≤ p)
    (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n : ℕ} {G : Type} [Fintype G] [AddCommGroup G]
      (ν : Measure (Config G n)) [IsProbabilityMeasure ν] (T : Periods G)
      (b : ℝ), b₀ ≤ b → ∀ S : Finset Lattice, (S.card:ℝ) ≤ b →
      (∀ (x : Lattice) (d : Fin 2) (m : ℕ), Even m → 2 ≤ m →
        (m:ℝ) ≤ Real.log b^(3/2:ℝ) →
        eLpNorm (fun q => (q (T.proj (x+unitStep d)) : Amb n)-q (T.proj x))
          (ENNReal.ofReal m) ν ≤ ENNReal.ofReal (Kc*(Real.sqrt m+1)*spinNoise b)) →
      (ν {q | ¬ spinGood b 1 (spinRestrict T S q)})^(p:ℝ)⁻¹ ≤ ENNReal.ofReal (b^(-M)) := by
  obtain ⟨c,C,t, hc,hC,ht,hbond⟩ := SpinPredictionBounds.bond_tail Kc hKc
  obtain ⟨s,hs,hwindow⟩ := enlarged_window_tail hc hC (M*(p:ℝ))
  refine ⟨max s t,hs.trans_le (le_max_left _ _),?_⟩
  intro n G _ _ ν _ T b hb S hS hmoment
  have hbpos : 0 < b := zero_lt_one.trans (hs.trans_le ((le_max_left _ _).trans hb))
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
  let ι := spinRestrict (n := n) T S
  have hι : Measurable ι := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let ν' := ν.map ι
  have hchord (e : S×S) (he : e ∈ spinBonds S) :
      ν' {q | Real.log b/3 < Real.sqrt b * ‖(q e.2 : Amb n)-q e.1‖} ≤
        ENNReal.ofReal (C*Real.exp (-c*Real.log b^(3/2:ℝ))) := by
    obtain ⟨d,hd⟩ := (Finset.mem_filter.mp he).2
    have hmeas : MeasurableSet {q : Config S n | Real.log b/3 <
        Real.sqrt b * ‖(q e.2 : Amb n)-q e.1‖} := by
      apply measurableSet_lt measurable_const
      fun_prop
    rw [Measure.map_apply hι hmeas]
    let f := fun q : Config G n => (q (T.proj (e.1.1+unitStep d)) : Amb n)-q (T.proj e.1.1)
    have hf : StronglyMeasurable f := by dsimp only [f]; fun_prop
    have hh := hbond ν b f ((le_max_right _ _).trans hb) hf
      (fun m hm hm' hm'' => hmoment e.1.1 d m hm hm' hm'')
    have heq : ι ⁻¹' {q : Config S n | Real.log b/3 <
        Real.sqrt b * ‖(q e.2 : Amb n)-q e.1‖} =
        {q : Config G n | Real.log b/3 < Real.sqrt b * ‖f q‖} := by
      ext q
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,ι,spinRestrict,f,hd]
    rw [heq]
    exact hh
  have hh := hwindow b ((le_max_left _ _).trans hb) S hS ν' hchord
  have hbad : MeasurableSet {q : Config S n | ¬spinGood b 1 q} :=
    (SpinPredictionBounds.spinGood_measurable b 1).compl
  change (ν.map ι) {q | ¬spinGood b 1 q} ≤ _ at hh
  rw [Measure.map_apply hι hbad] at hh
  have heq : ι ⁻¹' {q | ¬spinGood b 1 q} = {q | ¬spinGood b 1 (spinRestrict T S q)} := by
    rfl
  rw [heq,← neg_mul] at hh
  exact SpinPredictionBounds.tail_power hbpos hpp hh

end SigmaModel.MobRadialReduction
