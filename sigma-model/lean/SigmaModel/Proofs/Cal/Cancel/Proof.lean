module

public import SigmaModel.Proofs.Cal.CancelGood
public import SigmaModel.Proofs.Cal.CancelRecur
public import SigmaModel.Proofs.Cal.Cancel.Estimates

/-!
# CalCancel, l.cal.cancel, P2:L4878-4884

From `CalCancelAnalytic` (L4889-4961). The good patches are bounded by `Cal.cancelGood_of`,
which solves the recurrence (L4963-4971). The test is bounded on the support, and the bad
patches have small probability by the bond moments of the starting level, taken at a high
order.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

namespace CalCancel

/-- The level of a restarted run has the law of the start. -/
theorem restart_map_v {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
    {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) (ν : Measure (Level s true i))
    (hν : ν (levelSupport D r.t true i)ᶜ = 0) :
    (E.restart i ν).map (Run.v i) = ν := by
  have hM : IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1 i
  have hlaw := hE.2.2.2.2.2.1.2.2.2.1
  have hv : Measurable (Run.v (s := s) (ref := true) i) := by
    unfold Run.v
    fun_prop
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true i := hν
  refine Measure.ext fun T hT => ?_
  unfold Reference.restart
  rw [Measure.map_apply hv hT, Measure.bind_apply (hv hT) (E.givenV i).aemeasurable,
    ← lintegral_indicator_one hT]
  refine lintegral_congr_ae (hae.mono fun V hV => ?_)
  have h := hlaw i V hV
  by_cases hVT : V ∈ T
  · rw [Set.indicator_of_mem hVT, Pi.one_apply]
    refine (mem_ae_iff_prob_eq_one (hv hT)).mp (h.mono fun z hz => ?_)
    rw [hz.1]
    exact hVT
  · rw [Set.indicator_of_notMem hVT]
    refine measure_eq_zero_iff_ae_notMem.mpr (h.mono fun z hz => ?_)
    change Run.v i z ∉ T
    rw [hz.1]
    exact hVT

end CalCancel

/-- l.cal.cancel, P2:L4878-4884, from the analytic statement. -/
theorem CalCancel.proof_of (ha : CalCancelAnalytic.Stmt) : CalCancel.Stmt := by
  have hg := Cal.cancelGood_of ha CalCancelRecur.proof
  unfold CalCancel.Stmt
  apply Cal.forLargeRules_mono _ hg
  intro r hr ⟨H₀, hH₀, hg⟩
  have hCL : 0 < r.CL := by
    unfold Rules.Valid at hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  refine ⟨H₀, hH₀, fun Cp hCp p hp N hN l B C c P hB hC hc => ?_⟩
  obtain ⟨Dmin, hDmin, hg⟩ := hg N hN l B C c P hB hC hc
  refine ⟨Dmin, hDmin, fun Dlag hD => ?_⟩
  have hDpos : 0 < Dlag := hDmin.trans_le hD
  obtain ⟨m₁, b₁, C₁, hm₁, hb₁, hC₁, hg⟩ := hg Dlag hD
  -- the order of the Markov inequality
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  have hNp : 0 ≤ N*(p : ℝ) := mul_nonneg hN.le hp0
  let q : ℝ≥0 := (4*(N*(p : ℝ)+1)).toNNReal
  have hqr : (q : ℝ) = 4*(N*(p : ℝ)+1) := Real.coe_toNNReal _ (by positivity)
  have hq : 1 ≤ q := by
    rw [← NNReal.coe_le_coe, hqr, NNReal.coe_one]
    linarith
  have hCq : 0 < Cp q := hCp q hq
  -- the constants
  let K : ℝ := 2*Cp q*r.CL/3
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hCq.le) hCL.le)
    (by norm_num)
  let M : ℝ := 2*(2*m₁+3)^2*K^(q : ℝ)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg hK _)
  have hev : ∀ᶠ b : ℝ in atTop, b₁ ≤ b ∧ 1 ≤ b ∧ (1+logScale b)^2 ≤ 1*b ∧
      (1+logScale b)^2 ≤ 1/(2*r.CL*(Dlag+2))*b := by
    filter_upwards [eventually_ge_atTop b₁, eventually_ge_atTop 1,
      CalCancel.eventually_logScale_sq_le 1 one_pos,
      CalCancel.eventually_logScale_sq_le (1/(2*r.CL*(Dlag+2)))
        (one_div_pos.mpr (mul_pos (mul_pos two_pos hCL) (by linarith)))] with b h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hev
  refine ⟨max 1 b₀, C₁ + B*M^(1/(p : ℝ)), le_max_left _ _,
    add_pos_of_pos_of_nonneg hC₁ (mul_nonneg hB.le (Real.rpow_nonneg hM _)), ?_⟩
  intro s hs D hH E hE i₀ i₁ hi b hb hlag mode child F hF hT hvan ν hν μ hbond y
  obtain ⟨hbb, hb1, hlog1, hlog2⟩ := hb₀ b ((le_max_right _ _).trans hb)
  have hbpos : 0 < b := by linarith
  have _inst := s.levelNeZero hs true i₁
  have _instν : IsProbabilityMeasure ν := hν.1
  have _instE : IsMarkovKernel (E.givenV i₁) := hE.2.2.2.1.2.2.2.2.2.2.1 i₁
  have _instμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (E.givenV i₁ ∘ₘ ν)
    infer_instance
  have hmap : μ.map (Run.v i₁) = ν := CalCancel.restart_map_v hE i₁ ν hν.2
  have hv : Measurable (Run.v (s := s) (ref := true) i₁) := by
    unfold Run.v
    fun_prop
  -- the lag
  have hls : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  have hlb : Real.log b ≤ logScale b := Real.log_le_log hbpos (by linarith)
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hh : ((i₁.val-i₀.val : ℕ) : ℝ) ≤ (Dlag+2)*(1+logScale b)^2 := by
    have h1 : (i₁.val-i₀.val) ≤ ⌈Dlag*logScale b + logScale b^2⌉₊ := by
      rcases hlag with e | e
      · rw [e]
        have := mul_le_mul_of_nonneg_left hlb hDpos.le
        exact Nat.ceil_mono (by linarith [sq_nonneg (logScale b)])
      · rw [e]
        exact Nat.ceil_mono (by linarith [mul_nonneg hDpos.le hls])
    have h2 := (Nat.cast_le (α := ℝ)).mpr h1
    have h3 := Nat.ceil_lt_add_one
      (show 0 ≤ Dlag*logScale b + logScale b^2 by positivity)
    nlinarith [mul_nonneg hDpos.le hls, mul_nonneg hDpos.le (sq_nonneg (logScale b))]
  -- the strength at the start of the reverse run
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hi' : i₀.val < i₁.val := hi
  have hJ : i₁.val ≤ s.J := Nat.le_of_lt_succ i₁.isLt
  have h0 := hclock.2.2.2.2.1 i₀.val (hi'.le.trans hJ)
  have h1 := hclock.2.2.2.2.1 i₁.val hJ
  have hH1 : 1 ≤ s.H := hs.2.2.2.2.1
  have hstr : b/(4*r.CL^2) ≤ D.b i₁.val := by
    have hsplit : s.J-i₀.val = (s.J-i₁.val) + (i₁.val-i₀.val) := by omega
    have hup : b ≤ r.CL*(s.H+((s.J-i₁.val + (i₁.val-i₀.val) : ℕ) : ℝ)) := by
      rw [← hsplit]
      exact h0.2.2
    refine CalCancel.strength_across hCL hup h1.2.1 ?_
    have hD2 : 0 < Dlag+2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hCL.le hD2.le)
    have h3 : r.CL*(Dlag+2)*(1/(2*r.CL*(Dlag+2))*b) = b/2 := by
      field_simp
    rw [h3, mul_assoc] at h2
    exact (mul_le_mul_of_nonneg_left hh hCL.le).trans h2
  -- the bonds of the start
  have hchord : ∀ e : Bond (s.sideAt true i₁),
      euclidLp ν q (fun V => chord V e) ≤ Cp q * (2*r.CL/Real.sqrt b) := by
    intro e
    have h2 : euclidLp ν q (fun V => chord V e) = euclidLp μ q (fun z => chord (z.v i₁) e) := by
      unfold euclidLp
      rw [← hmap, eLpNorm_map_measure (CalCancel.measurable_chord e).aestronglyMeasurable
        hv.aemeasurable]
      rfl
    have h3 : euclidLp μ q (fun z => chord (z.v i₁) e) ≤ bondLp true i₁ hs μ q := by
      unfold bondLp
      exact le_ciSup (f := fun e => euclidLp μ q (fun z => chord (z.v i₁) e))
        (Set.finite_range _).bddAbove e
    rw [h2]
    refine h3.trans ((hbond q hq).trans ?_)
    exact mul_le_mul_of_nonneg_left (CalCancel.spinNoise_le hCL hbpos hstr) hCq.le
  -- the bad patches
  let t : ℝ := 3*b^(-(1/4 : ℝ))
  have ht : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos hbpos _)
  let m : ℕ := ⌈m₁*logScale b⌉₊
  let S : Set (Level s true i₁) :=
    ⋃ e ∈ Compact.ball y m ×ˢ (Finset.univ : Finset (Fin 2)),
      {V : Level s true i₁ | t ≤ chord V e}
  have hS : MeasurableSet S := Finset.measurableSet_biUnion _ fun e _ =>
    measurableSet_le measurable_const (CalCancel.measurable_chord e)
  have hratio : Cp q * (2*r.CL/Real.sqrt b) / t ≤ K*b^(-(1/4 : ℝ)) := by
    have h2 : Real.sqrt b = b^(-(1/4 : ℝ)) * b^(-(1/4 : ℝ)) * b := by
      rw [← Real.rpow_add hbpos, ← Real.rpow_add_one hbpos.ne', Real.sqrt_eq_rpow]
      norm_num
    have h3 : (b^(-(1/4 : ℝ)))^4 * b = 1 := by
      rw [← Real.rpow_mul_natCast hbpos.le, ← Real.rpow_add_one hbpos.ne']
      norm_num
    have h4 : 0 < b^(-(1/4 : ℝ)) := Real.rpow_pos_of_pos hbpos _
    apply le_of_eq
    simp only [t, K]
    rw [h2]
    generalize b^(-(1/4 : ℝ)) = u at h3 h4
    field_simp
    linear_combination (-1 : ℝ) * h3
  have hPS : ν S ≤ ENNReal.ofReal (M*b^(-(N*(p : ℝ)))) := by
    refine (CalCancel.measure_long_bond_le ν y m hq ht hchord).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact CalCancel.patch_probability_le hm₁ hK hb1 hqr hlog1
      (div_nonneg (mul_nonneg hCq.le (by positivity)) ht.le) hratio
  -- the test
  have hmeas : Measurable (F i₁ y) := (hT i₁ hi.le le_rfl y).1
  have hsupp : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true i₁ := hν.2
  have hall : ∀ᵐ V ∂ν, ‖F i₁ y V‖ ≤ B :=
    hsupp.mono fun V hV => ((hT i₁ hi.le le_rfl y).2.1 V hV).1
  have hgood : ∀ᵐ V ∂ν, V ∉ S → ‖F i₁ y V‖ ≤ C₁*b^(-N) := by
    refine hsupp.mono fun V hV hVS => ?_
    refine hg s hs D hH E hE i₀ i₁ hi hbb hlag mode child F hF hT hvan y V hV ?_
    intro e he _
    by_contra hcon
    refine hVS (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩)
    exact (not_le.mp hcon).le
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hA : 0 ≤ C₁*b^(-N) := mul_nonneg hC₁.le (Real.rpow_nonneg hbpos.le _)
  have hroot : ν S ^ (1/(p : ℝ)) ≤ ENNReal.ofReal (M^(1/(p : ℝ)) * b^(-N)) := by
    have hpp : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans_le hp)
    have h2 : 0 ≤ 1/(p : ℝ) := by positivity
    refine (ENNReal.rpow_le_rpow hPS h2).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM (Real.rpow_nonneg hbpos.le _)) h2,
      Real.mul_rpow hM (Real.rpow_nonneg hbpos.le _), ← Real.rpow_mul hbpos.le]
    congr 3
    field_simp
  have hmain : eLpNorm (F i₁ y) (p : ℝ≥0∞) ν ≤
      ENNReal.ofReal ((C₁ + B*M^(1/(p : ℝ)))*b^(-N)) := by
    refine (CalCancel.eLpNorm_le_of_small_set ν hp1 hmeas.aestronglyMeasurable hS hA hB.le
      hgood hall).trans ?_
    rw [ENNReal.coe_toReal]
    refine (add_le_add le_rfl (mul_le_mul_right hroot _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_add hA
      (mul_nonneg hB.le (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hbpos.le _)))]
    congr 1
    ring
  have hmem : MemLp (F i₁ y) (p : ℝ≥0∞) ν :=
    MemLp.of_bound hmeas.aestronglyMeasurable B hall
  have htr : eLpNorm (fun z => F i₁ y (z.v i₁)) (p : ℝ≥0∞) μ =
      eLpNorm (F i₁ y) (p : ℝ≥0∞) ν := by
    rw [← hmap, eLpNorm_map_measure hmeas.aestronglyMeasurable hv.aemeasurable]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hmap] at hmem
    exact hmem.comp_of_map hv.aemeasurable
  · unfold euclidLp
    rw [htr]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg ?_ (Real.rpow_nonneg hbpos.le _)) hmain
    exact add_nonneg hC₁.le (mul_nonneg hB.le (Real.rpow_nonneg hM _))

end SigmaModel
