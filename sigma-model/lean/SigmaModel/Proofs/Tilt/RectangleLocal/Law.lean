module

public import SigmaModel.Defs.Tilt.Rectangles
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Cal.ReferenceDraws.History
public import SigmaModel.Proofs.Prob.Prescribed.Kernel
public import SigmaModel.Proofs.Prob.Prescribed.Support

/-!
# The conditional vertex law of the reference experiment, for `TiltRectangleLocalization`
P2:L5310–5314, L5778. The terminal energy is bounded on sampled outputs and the piece
normalisers lie in a fixed interval, so every conditional law of the vertex draws is a
probability measure; it keeps the prescribed values and is a kernel in them.
-/

public section

namespace SigmaModel.TiltRectangleLocalization

open MeasureTheory ProbabilityTheory Compact Stiff Cal Tilt Hist
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

/-- The vertex weight is measurable and bounded between two positive numbers, and the output of
the samplers is measurable. -/
theorem vertexWeight_bounds (E : Cal.Reference D true) (hr : r.Valid) (hE : E.Valid r)
    (i : Fin (s.J + 1)) [NeZero (s.sideAt true i / s.mesh)] :
    Measurable (Cal.output (K := s.mesh) E.samplers : VArray s true i → Level s true i) ∧
    Measurable (vertexWeight E r i) ∧
    ∃ lo hi : ℝ≥0∞, 0 < lo ∧ hi < ∞ ∧ ∀ ω, lo ≤ vertexWeight E r i ω ∧
      vertexWeight E r i ω ≤ hi := by
  have _ := s.levelNeZero hs true i
  have hD := hE.1
  have hmesh : s.mesh = r.t.mesh := hD.2.2.1
  have hr' := hr
  obtain ⟨hn', -, -, -, ht, -, -, -, -, -, -, ha, hm', -⟩ := hr'
  have hn : 3 ≤ s.n := hD.1.symm ▸ hn'
  have hK : 2 ≤ s.mesh := hmesh.symm ▸ hm'
  have hcell : 3 ≤ s.sideAt true i / s.mesh := by
    rw [hmesh]
    exact hD.2.2.2.2.2.1 true i (by omega)
  have hR : 3 ≤ s.sideAt true i := hcell.trans (Nat.div_le_self _ _)
  obtain ⟨cK, hcK, hS⟩ := hE.2.2.1
  let := (E.appended i).order
  set d := (E.appended i).data with hd
  obtain ⟨hp, hsm, -, hstep, hb, -⟩ := hE.2.1.2 i
  -- admissible outputs lie in the chart
  have hguard : ∀ q : Level s true i, outputAdmissible (K := r.t.mesh) r.a₂ q →
      q ∈ chart r.t.τ := by
    intro q hq
    have hg := (hD.2.2.2.2.2.2.2.2.2.2.2.1 true i).2.2
    have hτ : 0 < r.t.τ := ht.2.2.2.2.1
    have he (e : Bond (s.sideAt true i)) : chord q e ≤ 2 * r.a₂ / s.mesh := by
      rw [hmesh]
      refine (hq e).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      split_ifs <;> linarith
    exact fun e => ((hg q he).2 e).trans_le (by linarith)
  obtain ⟨hWm, ⟨B, hB⟩, heq, -⟩ :=
    CalReferenceDraws.samplingEnergy_facts hn hR hp hsm hstep hguard
  rw [← hmesh] at hB
  have h := CalSamplingLaw.proof s.n hn s.mesh (s.sideAt true i) hK hcell r.a₂ r.cut ha.le cK
    hcK E.samplers hS (CalReferenceDraws.samplingEnergy d) hWm ⟨B, hB⟩
  have hmo := h.1
  have hme := h.2.1
  have hpt := h.2.2.2.2.1
  have hW : ∀ ω : VArray s true i, vertexWeight E r i ω =
      ENNReal.ofReal (Real.exp (-Cal.energy (K := s.mesh) E.samplers
        (CalReferenceDraws.samplingEnergy d) r.a₂ r.cut ω)) := by
    intro ω
    have hq := hguard (Cal.output E.samplers ω) (hmesh ▸ (hpt ω).1)
    have hw : E.W r.t i (Cal.output E.samplers ω) =
        CalReferenceDraws.samplingEnergy d (Cal.output E.samplers ω) := by
      rw [heq _ hq, hb]
      rfl
    unfold vertexWeight Cal.energy
    rw [hw]
  refine ⟨hmo, ?_, ?_⟩
  · rw [funext hW]
    exact hme.neg.exp.ennreal_ofReal
  have hlog : ∀ z : ℝ, cK ≤ z → z ≤ 1 → |Real.log z| ≤ |Real.log cK| := by
    intro z h1 h2
    have hz : 0 < z := hcK.trans_le h1
    rw [abs_of_nonpos (Real.log_nonpos hz.le h2),
      abs_of_nonpos (Real.log_nonpos hcK.le (h1.trans h2))]
    exact neg_le_neg (Real.log_le_log hcK h1)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = B +
      (Fintype.card (Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh)) : ℝ) *
        (2 * |Real.log cK|) +
      (Fintype.card (Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh)) : ℝ) *
        |Real.log cK| := ⟨_, rfl⟩
  have hbound : ∀ ω : VArray s true i, |Cal.energy (K := s.mesh) E.samplers
      (CalReferenceDraws.samplingEnergy d) r.a₂ r.cut ω| ≤ M := by
    intro ω
    unfold Cal.energy
    rw [hM]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hB _ (hpt ω).1
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * |Real.log cK|) fun y _ => ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hlog _ ((hpt ω).2.2.1 y 0).1 ((hpt ω).2.2.1 y 0).2)
        (hlog _ ((hpt ω).2.2.1 y 1).1 ((hpt ω).2.2.1 y 1).2)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (|Real.log cK|) fun y _ => ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
      exact hlog _ ((hpt ω).2.2.2 y).1 ((hpt ω).2.2.2 y).2
  refine ⟨ENNReal.ofReal (Real.exp (-M)), ENNReal.ofReal (Real.exp M),
    ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top, fun ω => ?_⟩
  have h' := abs_le.mp (hbound ω)
  rw [hW]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg h'.2)),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h'.1]))⟩

/-- The conditional vertex law with the values on `F` prescribed is a Markov kernel in the
prescribed values, and it keeps them. -/
theorem conditional_kernel (E : Cal.Reference D true) (hr : r.Valid) (hE : E.Valid r)
    (i : Fin (s.J + 1)) [NeZero (s.sideAt true i / s.mesh)]
    (F : Finset (Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh))) :
    ∃ K : Kernel (VArray s true i) (VArray s true i), IsMarkovKernel K ∧
      (∀ ω, K ω = vertexGiven E r i F ω) ∧ ∀ ω, ∀ᵐ ω' ∂K ω, ∀ z ∈ F, ω' z = ω z := by
  have hn : 0 < s.n := hs.1.trans_lt' (by norm_num)
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨-, hwm, lo, hi, hlo, hhi, hb⟩ := vertexWeight_bounds E hr hE i
  obtain ⟨K, hK, hKe⟩ := ProbPrescribedKernel.proof
    (Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh)) (fun _ => Vertex s.n)
    (fun _ => (sphUnif s.n).prod (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval)))
    (vertexWeight E r i) lo hi hlo hhi hwm hb
  refine ⟨K F, hK F, hKe F, fun ω => ?_⟩
  have h := (ProbPrescribedSupport.proof
    (Site (s.sideAt true i / s.mesh) (s.sideAt true i / s.mesh)) (fun _ => Vertex s.n)
    (fun _ => (sphUnif s.n).prod (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval)))
    (vertexWeight E r i) lo hi hlo hhi hwm hb F ω ω).2
  rw [← hKe F ω] at h
  have := hK F
  have hA : MeasurableSet {ω' : VArray s true i | ∀ z ∈ F, ω' z = ω z} := by
    have he : {ω' : VArray s true i | ∀ z ∈ F, ω' z = ω z} =
        ⋂ z ∈ F, (fun ω' : VArray s true i => ω' z) ⁻¹' {ω z} := by
      ext ω'
      simp
    rw [he]
    exact Finset.measurableSet_biInter _ fun z _ =>
      (measurable_pi_apply z) (measurableSet_singleton _)
  exact (mem_ae_iff_prob_eq_one hA).mpr h

end SigmaModel.TiltRectangleLocalization
