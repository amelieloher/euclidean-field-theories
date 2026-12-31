module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.EntropyJoint.Proof
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Cal.TestsLimit.Reference

/-!
# The two window comparisons used by `CalTestsLimit` (P2:L5176–5183)

Joint-window stability replaces the law `T` of the appended output on windows by the one under
`T₀`. Entropy transfer through the appended reverse step, with the coupled appended output
retained, compares the pair of appended output and level field under `T₀` with the completed law
`S` in which the level field is drawn by the appended reverse kernel.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {s : Schedule}

private theorem measurable_restrict {n : ℕ} {I : Type*} (A : Finset I) :
    Measurable (restrictField (X := Sph n) A) :=
  Measurable.of_eval fun x => measurable_pi_apply (X := fun _ => Sph n) x.val

private theorem tv_ne_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (Bg.TotalVariation.le_iff_event.mpr fun A _ => ?_)
  exact ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

/-- Stability of the windows of the appended output under `T₀`. -/
theorem window_marginals (transfer : CalEntropyTransfer.Stmt.{0,0}) :
    ForLargeRules fun r => ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (m₀ : ℕ) (β₀ δ : ℝ), 0 < m₀ ∧ H ≤ β₀ ∧ 0 < δ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
      ∀ E : Reference D true, E.Valid r → ∀ i : Fin (s.J+1), depth i = k →
      ∀ m ≥ m₀, ∀ A : Fin m → Finset (s.LevelSite true i),
      (∀ a, (A a).Nonempty ∧
        Hist.setDiameter ((A a).image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) →
      (∀ y : s.LevelSite true (Fin.last s.J), (Finset.univ.filter fun a =>
        y ∈ (A a).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ mult) →
      ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P →
        klDiv T E.P ≤ ENNReal.ofReal (δ*m) →
      (∑ a : Fin m, (Bg.tv (T.map fun z => restrictField (A a) (z.M E.samplers i))
        ((E.T0 T).map fun z => restrictField (A a) (z.M E.samplers i))).toReal) / m ≤ ε := by
  have joint : CalEntropyJoint.Stmt :=
    CalEntropyJoint.proof_of transfer CalTiltProjection.proof
  unfold CalEntropyJoint.Stmt at joint
  refine Cal.forLargeRules_mono (fun r _ h => ?_) joint
  obtain ⟨H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH k diam mult ε hε => ?_⟩
  obtain ⟨m₀, β₀, δ, hm₀, hβ₀, hδ, h⟩ := h H hH k diam mult ε hε
  refine ⟨m₀, β₀, δ, hm₀, hβ₀, hδ, fun s hs D hsH hβ E hE i hi m hm A hA hmult T hT hTP
    hkl => ?_⟩
  set A' : Fin m → JointWindows s true i := fun a => (fun _ => ∅, A a) with hA'
  have hproj : ∀ a, (A' a).project = (A a).image (Cal.ancestor s true i (Fin.last s.J)) := by
    intro a
    ext y
    simp [hA', JointWindows.project]
  have hvalid : JointWindows.valid A' diam mult := by
    constructor
    · intro a
      rw [hproj]
      exact ⟨(hA a).1.image _, (hA a).2⟩
    · intro y
      simp_rw [hproj]
      exact hmult y
  have hbound := h s hs D hsH hβ E hE i hi m hm A' hvalid T hT hTP hkl (E.T0 T) (Or.inl rfl)
  refine le_trans ?_ hbound
  have h0p : IsProbabilityMeasure (E.T0 T) := (T0_facts hE T hTP).1
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  have hread : Measurable ((A' a).read E) := by
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) ?_
    · exact (measurable_restrict _).comp (measurable_level j.val)
    · exact (measurable_restrict _).comp (measurable_appendedOutput hE i)
  have : IsProbabilityMeasure (T.map ((A' a).read E)) :=
    (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((E.T0 T).map ((A' a).read E)) :=
    (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).mpr inferInstance
  refine ENNReal.toReal_mono
    (tv_ne_top (T.map ((A' a).read E)) ((E.T0 T).map ((A' a).read E))) ?_
  have hmap : ∀ μ : Measure (Run s true),
      μ.map (fun z => restrictField (A a) (z.M E.samplers i)) =
        (μ.map ((A' a).read E)).map Prod.snd := by
    intro μ
    rw [Measure.map_map measurable_snd hread]
    rfl
  rw [hmap, hmap]
  exact Bg.TotalVariation.map _ _ measurable_snd

/-- The appended reverse step as a Markov step which retains the appended output. -/
private theorem markov_append {r : Cal.Rules} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) :
    E.P.map (fun z => ((z.M E.samplers i, z.M E.samplers i), z.v i)) =
      (E.P.map fun z => (z.M E.samplers i, z.M E.samplers i)) ⊗ₘ
        (E.appendReverse i).comap Prod.fst measurable_fst := by
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.2.2.2.2.1 i
  have := hMk.1
  have hM := measurable_appendedOutput hE i
  have hv := measurable_level (s := s) i
  have hlaw := CalTestsPosteriorIdentity.law_output_level hE i (measurable_output_draws hE i)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun q : Level s true i × Level s true i => g ((q.1, q.1), q.2) :=
    hg.comp ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)
  have hg2 : Measurable fun m : Level s true i =>
      ∫⁻ v, g ((m, m), v) ∂E.appendReverse i m := by
    exact hg1.lintegral_kernel_prod_right'
  rw [lintegral_map hg ((hM.prodMk hM).prodMk hv), Measure.lintegral_compProd hg]
  simp only [Kernel.comap_apply]
  have h2 : (∫⁻ p, ∫⁻ v, g (p, v) ∂E.appendReverse i p.1
      ∂E.P.map fun z => (z.M E.samplers i, z.M E.samplers i)) =
      ∫⁻ z, ∫⁻ v, g ((z.M E.samplers i, z.M E.samplers i), v)
        ∂E.appendReverse i (z.M E.samplers i) ∂E.P := by
    have hG : Measurable fun p : Level s true i × Level s true i =>
        ∫⁻ v, g (p, v) ∂E.appendReverse i p.1 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := (E.appendReverse i).comap Prod.fst measurable_fst) hg
    exact lintegral_map hG (hM.prodMk hM)
  rw [h2, ← lintegral_map hg1 (hM.prodMk hv), hlaw, Measure.lintegral_compProd hg1,
    lintegral_map hg2 hM]

/-- The windows of the appended output and of the level field under `T₀` and under the law in
which the level field is drawn by the appended reverse kernel. -/
theorem window_coupling (transfer : CalEntropyTransfer.Stmt.{0,0}) :
    ForLargeRules fun r => ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ radius : ℕ, 1 ≤ radius → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r → ∀ i : Fin (s.J+1), depth i ≤ k →
      ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true i),
      (∀ a, (A a).Nonempty ∧
        Hist.setDiameter ((A a).image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) →
      (∀ y : s.LevelSite true (Fin.last s.J), (Finset.univ.filter fun a =>
        y ∈ (A a).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ mult) →
      ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P →
      ∀ δ : ℝ, 0 ≤ δ → klDiv T E.P ≤ ENNReal.ofReal (δ*m) →
      ∃ S : Measure (Run s true), IsProbabilityMeasure S ∧
        S.map (fun z => (z.M E.samplers i, z.v i)) =
          ((E.T0 T).map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i ∧
        (∑ a : Fin m, (Bg.tv
          ((E.T0 T).map fun z =>
            (restrictField (A a) (z.M E.samplers i), restrictField (A a) (z.v i)))
          (S.map fun z =>
            (restrictField (A a) (z.M E.samplers i), restrictField (A a) (z.v i)))).toReal) / m ≤
          C * Real.exp (-c*radius) + Real.sqrt (2*Cs*δ) := by
  unfold CalEntropyTransfer.Stmt at transfer
  refine Cal.forLargeRules_mono (fun r _ h => ?_) transfer
  obtain ⟨H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH k diam mult => ?_⟩
  obtain ⟨C, c, hC, hc, h⟩ := h H hH k diam mult
  refine ⟨C, c, hC, hc, fun radius hρ => ?_⟩
  obtain ⟨Cs, hCs, h⟩ := h radius hρ
  refine ⟨Cs, hCs, fun s hs D hsH E hE i hik m hm A hA hmult T hT hTP δ hδ hkl => ?_⟩
  obtain ⟨h0p, h0ac, h0kl, -⟩ := T0_facts hE T hTP
  obtain ⟨S, hSp, hSac, hSkl, hSM, hSpair⟩ := exists_completion hE i (E.T0 T) h0ac
  refine ⟨S, hSp, hSpair, ?_⟩
  have hkl0 : klDiv (E.T0 T) E.P ≤ ENNReal.ofReal (δ*m) := h0kl.trans hkl
  have hklS : klDiv S E.P ≤ ENNReal.ofReal (δ*m) := hSkl.trans hkl0
  have hbound := h s hs D hsH E hE (Transition.append i true) hik hik m hm A ⟨hA, hmult⟩
    (Level s true i) (Run.M E.samplers i) (measurable_appendedOutput hE i)
    (markov_append hE i) (fun a => Config (A a) s.n) (fun a => restrictField (A a))
    (fun a => measurable_restrict _) (E.T0 T) S h0p hSp h0ac hSac
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl0)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hklS)
  dsimp only [Transition.input, Transition.result] at hbound
  have hzero : ∀ a, Bg.tv
      ((E.T0 T).map fun z => (restrictField (A a) (z.M E.samplers i),
        restrictField ((Transition.append i true).inputWindow hs true (A a) (2*radius))
          (z.M E.samplers i)))
      (S.map fun z => (restrictField (A a) (z.M E.samplers i),
        restrictField ((Transition.append i true).inputWindow hs true (A a) (2*radius))
          (z.M E.samplers i))) = 0 := by
    intro a
    set g : Level s true i → _ := fun q => (restrictField (A a) q,
      restrictField ((Transition.append i true).inputWindow hs true (A a) (2*radius)) q) with hg
    have hgm : Measurable g := (measurable_restrict _).prodMk (measurable_restrict _)
    have hmap : ∀ μ : Measure (Run s true), μ.map (fun z => g (z.M E.samplers i)) =
        (μ.map (Run.M E.samplers i)).map g := fun μ =>
      (Measure.map_map hgm (measurable_appendedOutput hE i)).symm
    change Bg.tv ((E.T0 T).map fun z => g (z.M E.samplers i))
      (S.map fun z => g (z.M E.samplers i)) = 0
    rw [hmap, hmap, hSM]
    exact Bg.TotalVariation.self _
  simp only [hzero, ENNReal.toReal_zero, Finset.sum_const_zero, zero_div, zero_add] at hbound
  refine hbound.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hδm : 0 ≤ δ*m := mul_nonneg hδ hm'.le
  have h1 := ENNReal.toReal_le_of_le_ofReal hδm hkl0
  have h2 := ENNReal.toReal_le_of_le_ofReal hδm hklS
  rw [div_le_iff₀ hm']
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCs.le]

end SigmaModel.CalTestsLimit
