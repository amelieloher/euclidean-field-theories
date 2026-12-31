module

public import SigmaModel.Proofs.Tilt.WordAssembly.Restriction
public import SigmaModel.Proofs.Tilt.Assembled.TiltReplay

/-!
# `TiltWordCoupling` from its parts
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.WordAsm

noncomputable section

/-- The law of a function of a point and of a common random seed. -/
theorem exists_kernel {P Ω Q : Type*} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : P × Ω → Q} (hG : Measurable G) :
    ∃ κ : Kernel P Q, IsMarkovKernel κ ∧ ∀ p, κ p = μ.map fun ω => G (p,ω) := by
  refine ⟨(Kernel.id ×ₖ Kernel.const P μ).map G, Kernel.IsMarkovKernel.map _ hG, fun p => ?_⟩
  rw [Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hG measurable_prodMk_left]
  rfl

instance : IsProbabilityMeasure Hist.priorityReference := by
  refine ⟨?_⟩
  unfold Hist.priorityReference
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance {J : Type} [Fintype J] {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)] (N : ℕ) :
    IsProbabilityMeasure (seedLaw ν N) := by
  unfold seedLaw; infer_instance

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (d : StepData g.X g.Y g.Y g.TestLabel n)

theorem measurable_margin {Ω : g.TestLabel → Type} [∀ j, MeasurableSpace (Ω j)]
    (E : Finset g.TestLabel → Set (Two g n × Seeds g.TestLabel Ω d.budget))
    (hE : ∀ A, Hist.connected d.rules A → MeasurableSet (E A)) (C B : ℝ) :
    Measurable (margin d E C B) := by
  refine Measurable.of_eval fun A => ?_
  unfold margin
  by_cases hA : Hist.connected d.rules A
  · refine Measurable.ite ?_ ?_ measurable_const
    · exact (congrArg MeasurableSet (Set.ext fun z => (and_iff_right hA).symm)).mp (hE A hA)
    · have h1 : Measurable fun z : Two g n × Seeds g.TestLabel Ω d.budget =>
          discrepancy d A z.1.1 z.1.2 := (measurable_disc d A).comp measurable_fst
      exact measurable_const.max (measurable_const.div (measurable_const.mul h1))
  · refine (congrArg Measurable (funext fun z => ?_)).mp (measurable_const (a := (1:ℝ≥0∞)))
    exact (ite_eq_right fun h => hA h.1).symm

theorem constants {C₂ L : ℝ} (hC₂ : 1 ≤ C₂) (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    1 + 2*ENNReal.ofReal (C₂*L*k) ≤ ENNReal.ofReal ((1+2*C₂)*L*k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have h1 : (1:ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  have hLk : 1 ≤ L*k := one_le_mul_of_one_le_of_one_le hL hk'
  rw [h2, h1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

theorem _root_.SigmaModel.TiltWordCoupling.proof_of (hS : TiltOutcomeSampler.Stmt)
    (hLaw : TiltSharedLaw.Stmt) (hRes : TiltSharedRestrict.Stmt) (hCmp : TiltSharedCompare.Stmt)
    (hSplit : TiltSharedSplit.Stmt) : TiltWordCoupling.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨C₁, hC₁, hCmp⟩ := hCmp n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨C₂, P₂, hC₂, hSplit⟩ := hSplit n hn C P c₀ cPath 2 hC hc₀ hcP two_pos
  refine ⟨max C₁ C₂, P₂, fun _ => 1+2*C₂, hC₁.trans (le_max_left _ _),
    fun _ _ _ => by linarith, fun g hg _ d hd hs hblock hobs => ?_⟩
  have hb : 1 ≤ d.b := hd.positive.2.1
  have hB : 1 ≤ d.b^P₂ := one_le_pow₀ hb
  have hlog : 1 ≤ (1+Real.log d.b)^P₂ :=
    one_le_pow₀ (by linarith [Real.log_nonneg hb])
  have hC' : 1 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  choose Ω mΩ ν out differ hsam using fun j : g.TestLabel =>
    hS g.X g.Y g.Y n d.block d.obsBlock (d.rules j) C hC (hd.normalized j)
      (fun r mark => hd.failBound j r mark)
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hsam j).prob
  obtain ⟨W, hWm, hW⟩ := hLaw n hn C P c₀ cPath hC hc₀ hcP g.coarse hg.1 g.X g.Y g.TestLabel d
    hd hs Ω ν out differ 2 hsam
  have hsplit := hSplit g hg d hd hs hblock hobs Ω ν out differ hsam
  set E : Finset g.TestLabel → Set (Two g n × Seeds g.TestLabel Ω d.budget) :=
    fun A => splitEvent d out differ A with hEdef
  have hMm := measurable_margin d E (fun A hA => (hsplit A hA).1) (max C₁ C₂) (d.b^P₂)
  let G : Two g n × Seeds g.TestLabel Ω d.budget →
      (d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞) := fun z =>
    ((W (z.1.1,z.2), W (z.1.2,z.2)), margin d E (max C₁ C₂) (d.b^P₂) z)
  have hG : Measurable G :=
    ((hWm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hWm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk hMm
  obtain ⟨κ, hκ, hκG⟩ := exists_kernel (seedLaw ν d.budget) hG
  refine ⟨κ, hκ, fun r r' hr hr' => ?_⟩
  have hGr : Measurable fun ω => G ((r,r'),ω) := hG.comp measurable_prodMk_left
  rw [hκG]
  refine ⟨⟨?_, ?_⟩, fun A hA a _ ha1 => ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) hGr]
    exact (hW r hr).2
  · rw [Measure.map_map measurable_snd measurable_fst,
      Measure.map_map (measurable_snd.comp measurable_fst) hGr]
    exact (hW r' hr').2
  · -- the moments of a margin
    have hcard : 1 ≤ A.card := Finset.card_pos.mpr hA.1
    have hfm : Measurable fun z : (d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞) =>
        (z.2 A)^a := ((measurable_pi_apply A).comp measurable_snd).pow_const a
    rw [lintegral_map hfm hGr]
    refine (margin_moment (seedLaw ν d.budget) (S := {ω | ((r,r'),ω) ∈ E A})
      (measurable_prodMk_left (hsplit A hA).1)
      (L := ENNReal.ofReal (C₂*(1+Real.log d.b)^P₂*A.card))
      (x := factor (max C₁ C₂) (d.b^P₂) A * discrepancy d A r r')
      (k := ENNReal.ofReal (C₂*d.b^P₂) * discrepancy d A r r') ?_ ?_
      ((hsplit A hA).2 r hr r' hr') ha1 _ ?_ ?_).trans (constants hC₂ hlog hcard)
    · unfold factor
      gcongr
      calc C₂ ≤ (max C₁ C₂)^1 := by rw [pow_one]; exact le_max_right _ _
        _ ≤ _ := pow_le_pow_right₀ hC' hcard
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (disc_ne_top d A r r')
    · intro ω hω; exact ite_eq_left ⟨hA, hω⟩
    · intro ω hω; exact ite_eq_right fun h => hω h.2
  · -- the recurrence
    have hset : MeasurableSet {z : (d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞) |
        ReplayAsm.WordClause d (max C₁ C₂) (d.b^P₂) r.1 r'.1 ((r.2,r'.2),z)} :=
      measurable_prodMk_left
        (ReplayAsm.measurableSet_wordClause d hd.normalized (max C₁ C₂) (d.b^P₂) r.1 r'.1)
    refine (ae_map_iff hGr.aemeasurable hset).mpr ?_
    have hzero : ∀ A : Finset g.TestLabel, Hist.connected d.rules A → discrepancy d A r r' = 0 →
        ∀ᵐ ω ∂seedLaw ν d.budget, ((r,r'),ω) ∉ E A := by
      intro A hA h0
      have h := (hsplit A hA).2 r hr r' hr'
      rw [h0, mul_zero, min_eq_right zero_le, mul_zero] at h
      exact measure_eq_zero_iff_ae_notMem.mp (le_antisymm h zero_le)
    have hzero' : ∀ᵐ ω ∂seedLaw ν d.budget, ∀ A : Finset g.TestLabel,
        Hist.connected d.rules A → ((r,r'),ω) ∈ E A → discrepancy d A r r' ≠ 0 := by
      refine ae_all_iff.mpr fun A => ?_
      by_cases hA : Hist.connected d.rules A ∧ discrepancy d A r r' = 0
      · filter_upwards [hzero A hA.1 hA.2] with ω h _ h1 using absurd h1 h
      · exact Filter.Eventually.of_forall fun ω h1 _ h2 => hA ⟨h1, h2⟩
    filter_upwards [(hW r hr).1, (hW r' hr').1, hzero'] with ω h1 h2 h0
    intro y
    change edist ((runState r (W (r,ω)).attempts).2 y) ((runState r' (W (r',ω)).attempts).2 y) ≤ _
    have hF1 := failures_eq d _ h1.1
    have hF2 := failures_eq d _ h2.1
    refine (output_le d E (le_max_left C₁ C₂) hC' hB hd.locality hobs r r' ω _ _ h0
      ?_ y).trans (le_of_eq ?_)
    · intro A hA hsep y hy
      rw [h1.2.2, h2.2.2] at hsep ⊢
      have hreads := fun j => (hsam j).reads
      have hsupp := fun j => (hsam j).support
      have e1 := hRes n hn C P c₀ cPath hC hc₀ hcP g.coarse hg.1 g.X g.Y g.TestLabel d hd Ω out
        hreads hsupp ω r hr A (fun a ha h => by
          obtain ⟨x, hx⟩ := h
          have hx := (@Finset.mem_inter _ (_) _ _ _).mp hx
          exact hsep a (Finset.mem_union_left _ ha) x hx.1 hx.2)
      have e2 := hRes n hn C P c₀ cPath hC hc₀ hcP g.coarse hg.1 g.X g.Y g.TestLabel d hd Ω out
        hreads hsupp ω r' hr' A (fun a ha h => by
          obtain ⟨x, hx⟩ := h
          have hx := (@Finset.mem_inter _ (_) _ _ _).mp hx
          exact hsep a (Finset.mem_union_right _ ha) x hx.1 hx.2)
      have hy' := hy
      simp only [componentPatch, Finset.mem_biUnion] at hy'
      obtain ⟨j, hj, hyj⟩ := hy'
      have hb : d.blockOf (Sum.inr y) ∈ (d.rules j).patch := by
        have e : d.blockOf (Sum.inr y) = y := congrFun hobs y
        rw [e]; exact hyj
      have s1 : (runState r (sharedRun d out Finset.univ ω r d.budget)).2 y =
          (runState r (sharedRun d out (Hist.neighbourhood d.rules A) ω r d.budget)).2 y :=
        e1.2.2 j hj (Sum.inr y) hb
      have s2 : (runState r' (sharedRun d out Finset.univ ω r' d.budget)).2 y =
          (runState r' (sharedRun d out (Hist.neighbourhood d.rules A) ω r' d.budget)).2 y :=
        e2.2.2 j hj (Sum.inr y) hb
      rw [s1, s2]
      exact (hCmp g hg d hd hs hblock hobs Ω out differ hsupp (fun j => (hsam j).agree) ω r hr r' hr'
        A hA.1 e1.2.1 e2.2.1).imp id fun h => h y hy
    · congr 1
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← hF1, ← hF2]
      rfl

end
end SigmaModel.Tilt.WordAsm
