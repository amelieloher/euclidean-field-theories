module

public import SigmaModel.Proofs.Cal.ReverseMGF.Residual
public import SigmaModel.Defs.Cal.Setup

/-!
# Supports of the laws used by `CalReverseMGF` (P2:L4756–4777)

The compact laws and the cutoff outputs are carried by the chart. The residual field and the pinned
residual fields lie within `2σ` of the predicted centre.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

open Compact Stiff Cal

/-- A density which vanishes off a measurable set is carried by that set. -/
theorem ae_withDensity_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ≥0∞) {p : Ω → Prop} (hp : MeasurableSet {q | p q}) (h : ∀ q, ¬ p q → w q = 0) :
    ∀ᵐ q ∂μ.withDensity w, p q := by
  rw [ae_iff]
  change μ.withDensity w {q | p q}ᶜ = 0
  rw [withDensity_apply _ hp.compl]
  exact setLIntegral_eq_zero hp.compl fun q hq => h q hq

theorem measurableSet_chart {R n : ℕ} (τ : ℝ) :
    MeasurableSet (chart τ : Set (Config (Site R R) n)) := by
  have h : (chart τ : Set (Config (Site R R) n)) = ⋂ e, {q | chord q e < τ} := by
    ext q
    simp [chart]
  rw [h]
  refine MeasurableSet.iInter fun e => IsOpen.measurableSet (isOpen_lt ?_ continuous_const)
  unfold chord
  fun_prop

theorem measurableSet_admissible {g : Grid} {n : ℕ} (c : Config g.X n) (σ : ℝ) :
    MeasurableSet {q : Config g.X n | Admissible c σ q} := by
  have h : {q : Config g.X n | Admissible c σ q} =
      ⋂ x, {q | ‖(q x : Amb n) - (c x : Amb n)‖ ≤ 2*σ} := by
    ext q
    simp [Admissible]
  rw [h]
  refine MeasurableSet.iInter fun x => IsClosed.measurableSet (isClosed_le ?_ continuous_const)
  fun_prop

/-- The closed support of the compact law at a level lies in the chart. -/
theorem levelSupport_subset_chart {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {t : Tests} {ref : Bool} (i : Fin (s.J+1))
    (hg : letI := s.levelNeZero hs ref i
      Hist.CutoffGuards (R := s.sideAt ref i) (n := s.n) t) :
    levelSupport D t ref i ⊆ chart t.τ := by
  have : NeZero (s.sideAt ref i) := s.levelNeZero hs ref i
  obtain ⟨ht, hT, hE⟩ := hg
  unfold Tests.Valid at ht
  obtain ⟨-, -, -, -, hτ, -, -, hT0, -⟩ := ht
  have key : levelSupport D t ref i ⊆
      {q | ∀ e : Bond (s.sideAt ref i), chord q e ^ Compact.p ≤ 3*t.T} := by
    refine closure_minimal (fun q hq e => ?_) ?_
    · have hw : 0 < compactWeight t (D.b i.val) ((D.laws ref).U i) q := hq
      have hχ : ∀ x, t.χ q x ≠ 0 := by
        intro x hx
        unfold compactWeight at hw
        split at hw
        · rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero] at hw
          exact lt_irrefl _ hw
        · exact lt_irrefl _ hw
      have hz : t.Ezero q e.1 < 2*t.T := by
        by_contra h
        refine hχ e.1 (t.cut.zero _ ?_)
        rw [ge_iff_le, le_div_iff₀ hT0]
        linarith
      have h1 := (hE q e.1).2
      have h2 : chord q e ^ Compact.p ≤ weightedEnergy t.rate q e.1 := by
        have h0 : bondDistance e.1 e = 0 := by
          have : siteDist e.1 e.1 = 0 := by simp [siteDist]
          simp [bondDistance, this]
        unfold weightedEnergy
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun e' => Real.exp (-t.rate * bondDistance e.1 e') * chord q e' ^ Compact.p)
          (fun e' _ => mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ e))
        simp [h0]
      linarith
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
      refine Continuous.rpow_const ?_ fun _ => Or.inr (by unfold Compact.p; norm_num)
      unfold chord
      fun_prop
  intro q hq e
  have h := key hq e
  have h3 : chord q e ^ Compact.p < t.τ ^ Compact.p := by linarith
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hτ.le
    (by unfold Compact.p; norm_num)).mp h3

/-- Chords of supported outputs are at most twice the terminal scale. -/
theorem chord_le_of_mem_outputSupport {s : Schedule} {ref : Bool} {i : Fin (s.J+1)} {a₂ : ℝ}
    (ha : 8 < a₂) (hmesh : 0 < s.mesh) (cut : PassProfile 1 2) {V : Level s ref i}
    (hV : V ∈ outputSupport s ref i a₂ cut) (e : Bond (s.sideAt ref i)) :
    chord V e ≤ 2*a₂/s.mesh := by
  have hm : (0 : ℝ) < s.mesh := by exact_mod_cast hmesh
  have key : outputSupport s ref i a₂ cut ⊆ {q | chord q e ≤ 2*a₂/s.mesh} := by
    refine closure_minimal (fun q hq => ?_) (isClosed_le (by unfold chord; fun_prop)
      continuous_const)
    have h := hq e
    change chord q e ≤ 2*a₂/s.mesh
    unfold terminalPass at h
    simp only at h
    rw [le_div_iff₀ hm]
    by_contra hlt
    rw [not_le] at hlt
    refine h.ne' (cut.zero _ ?_)
    have h8 : ∀ (p : Prop) [Decidable p],
        0 < (if p then (8 : ℝ) else a₂) ∧ (if p then (8 : ℝ) else a₂) ≤ a₂ := fun p _ => by
      split
      · exact ⟨by norm_num, ha.le⟩
      · exact ⟨by linarith, le_rfl⟩
    rw [ge_iff_le, le_div_iff₀ (h8 _).1]
    nlinarith [(h8 ((if e.2 = 0 then e.1.2.val else e.1.1.val) ∈
      terminalAxis s.mesh (s.sideAt ref i))).2]
  exact key hV

/-- The residual field is a probability carried by admissible fields in the chart. -/
theorem residual_facts {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (i : Fin s.J) (V : Config (s.grid hs true i).Y s.n)
    (hfac : 0 < (s.grid hs true i).regularFactor r.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V)
    (hZ : ∀ q ∈ chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q, V)) (hσ : 0 < r.t.σ) :
    let ν := (s.grid hs true i).conditionalFine r.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V
    IsProbabilityMeasure ν ∧
    (∀ᵐ q ∂ν, q ∈ chart r.t.τ) ∧
    (∀ᵐ q ∂ν, Admissible ((D.laws true).centres i V) r.t.σ q) := by
  intro ν
  obtain ⟨I, hI⟩ : ∃ I : Config (s.grid hs true i).X s.n → ℝ, I = fun q =>
      (s.grid hs true i).regularIntegrand r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.laws true).Zstep i) q V := ⟨_, rfl⟩
  obtain ⟨Fac, hFac⟩ : ∃ Fac : ℝ, Fac =
      (s.grid hs true i).regularFactor r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.laws true).Zstep i) V := ⟨_, rfl⟩
  rw [← hFac] at hfac
  have hν : ν = ((productUnif (s.grid hs true i).X s.n).restrict (chart r.t.τ)).withDensity
      fun q => ENNReal.ofReal (I q / Fac) := by
    rw [hI, hFac]
    rfl
  have hchart : MeasurableSet (chart r.t.τ : Set (Config (s.grid hs true i).X s.n)) :=
    measurableSet_chart _
  have hξ : ∀ u, 0 ≤ r.t.ξ u := fun u => by
    unfold Tests.ξ
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hI0 : ∀ q ∈ chart r.t.τ, 0 ≤ I q := fun q hq => by
    rw [hI]
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (hZ q hq)) ?_
    exact Finset.prod_nonneg fun x _ => hξ _
  have hFacI : Fac =
      ∫ q, I q ∂(productUnif (s.grid hs true i).X s.n).restrict (chart r.t.τ) := by
    rw [hI, hFac]
    rfl
  have hint : Integrable I
      ((productUnif (s.grid hs true i).X s.n).restrict (chart r.t.τ)) := by
    by_contra h
    rw [integral_undef h] at hFacI
    exact hfac.ne' hFacI
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _), integral_div, ← hFacI,
      div_self hfac.ne', ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem hchart] with q hq
    exact div_nonneg (hI0 q hq) hfac.le
  · rw [hν]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hchart)
  · rw [hν]
    refine ae_withDensity_of_eq_zero _ _ (measurableSet_admissible _ _) fun q hq => ?_
    obtain ⟨x, hx⟩ := not_forall.mp hq
    have h0 : r.t.ξ (residualChord q ((D.laws true).centres i V) x) = 0 := by
      unfold Tests.ξ
      refine ite_eq_right fun h => hx ?_
      have h1 : residualChord q ((D.laws true).centres i V) x < 2*r.t.σ := by
        have h0 : 0 ≤ residualChord q ((D.laws true).centres i V) x := norm_nonneg _
        nlinarith
      exact h1.le
    have : I q = 0 := by
      simp only [hI, Grid.regularIntegrand]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, mul_zero]
    simp [this]

/-- A pinned residual field keeps the assignment and is admissible. -/
theorem pinned_support {g : Grid} {n : ℕ} (B : Finset g.Y) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n)
    (a : Config (fixedSites g B) n) (ha : pinnedAdmissible B t S V a) (hσ : 0 < t.σ) :
    ∀ᵐ q ∂pinnedLaw B φ t b U S Z V a,
      fixedRead B q = a ∧ Admissible (S V) t.σ q := by
  have hfill : Measurable fun u : Config (freeSites g B) n => pinnedFill B u a := by
    refine Measurable.of_eval fun x => ?_
    unfold pinnedFill
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hfixed : ∀ u, fixedRead B (pinnedFill B u a) = a := fun u => by
    funext x
    have hx : x.val ∉ freeSites g B := by
      have := x.property
      simp only [fixedSites, Finset.mem_sdiff] at this
      exact this.2
    simp only [fixedRead, pinnedFill, dite_eq_right hx]
  have hmeas : MeasurableSet {q : Config g.X n |
      fixedRead B q = a ∧ Admissible (S V) t.σ q} :=
    ((measurable_fixedRead B) (measurableSet_singleton a)).inter (measurableSet_admissible _ _)
  unfold pinnedLaw
  rw [ae_map_iff hfill.aemeasurable hmeas]
  unfold normalize
  refine Measure.ae_smul_measure ?_ _
  have hadm : MeasurableSet {u : Config (freeSites g B) n |
      Admissible (S V) t.σ (pinnedFill B u a)} := hfill (measurableSet_admissible _ _)
  have h := ae_withDensity_of_eq_zero (productUnif (freeSites g B) n)
    (fun u => ENNReal.ofReal (pinnedWeight B φ t b U S Z V a u)) hadm fun u hu => by
      obtain ⟨x, hx⟩ := not_forall.mp hu
      have hfree : x ∈ freeSites g B := by
        by_contra hfree
        refine hx ?_
        have h := ha ⟨x, by simp [fixedSites, hfree]⟩
        simpa only [pinnedFill, dite_eq_right hfree] using h
      have h0 : t.ξ (residualChord (pinnedFill B u a) (S V) x) = 0 := by
        unfold Tests.ξ
        refine ite_eq_right fun h => hx ?_
        have h1 : residualChord (pinnedFill B u a) (S V) x < 2*t.σ := by
          have h0 : 0 ≤ residualChord (pinnedFill B u a) (S V) x := norm_nonneg _
          nlinarith
        exact h1.le
      have : pinnedWeight B φ t b U S Z V a u = 0 := by
        unfold pinnedWeight
        dsimp only
        split
        · rw [Finset.prod_eq_zero hfree h0, mul_zero]
        · rfl
      rw [this, ENNReal.ofReal_zero]
  exact h.mono fun u hu => ⟨hfixed u, hu⟩

end SigmaModel.CalReverseMGF
