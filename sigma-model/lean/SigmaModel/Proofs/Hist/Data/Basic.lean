module

public import SigmaModel.Statements.Hist.DataFacts

/-!
# Elementary facts for the step data of the rule families (P2:L1724, L1878)

Path equivalences, one compact set of preimages for all moves with the chord margin, and
monotonicity of the bounds in their constants.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ContDiff

namespace SigmaModel.Hist

noncomputable section

theorem exists_pathEquivs {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B]
    {block : X → B} {obs : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obs n} {C : ℝ}
    {paths : Bool} (h : paths = true → ∀ j, (rules j).PathMaps C) :
    ∃ E : PathEquivs rules, paths = true → ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r,
      E j mark s r = (rules j).path mark s r := by
  classical
  rcases paths with _ | _
  · exact ⟨fun _ _ _ => Equiv.refl _, by simp⟩
  · have h' : ∀ j mark s, ∃ e : State X Y n ≃ State X Y n, 0 ≤ s → s ≤ 1 → ∀ r,
        e r = (rules j).path mark s r := by
      intro j mark s
      by_cases hs : 0 ≤ s ∧ s ≤ 1
      · obtain ⟨f, g, hfg, -⟩ := (h rfl j).2.1 mark s hs.1 hs.2
        exact ⟨triangular f g, fun _ _ r => ((hfg r).1).symm⟩
      · exact ⟨Equiv.refl _, fun h0 h1 => absurd ⟨h0, h1⟩ hs⟩
    choose E hE using h'
    exact ⟨E, fun _ => hE⟩

theorem ball_card_le {R : ℕ} (x : Site R R) (k : ℕ) : (ball x k).card ≤ (2 * k + 1) ^ 2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])

theorem ball_sub {R : ℕ} (x : Site R R) {r r' : ℕ} (h : r ≤ r') : ball x r ⊆ ball x r' := by
  intro y hy
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy ⊢
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(a + m, b + m), ⟨by simp only at ha ⊢; omega, by simp only at hb ⊢; omega⟩, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring

/-- One compact set for all moves with the margin. -/
theorem compactPreimage_of_margin {N n : ℕ} [NeZero N] {Y : Type*} [Fintype Y] {τ : ℝ}
    (hτ : 0 < τ) (K : Set (Config (Site N N) n × Config Y n)) (hK : IsCompact K)
    (hKc : K ⊆ {r | r.1 ∈ chart τ}) :
    ∃ K' : Set (Config (Site N N) n × Config Y n), IsCompact K' ∧ K' ⊆ {r | r.1 ∈ chart τ} ∧
      ∀ r r', r' ∈ K → (∀ e : Bond N, (r.1 e.1 = r'.1 e.1 ∧ r.1 e.tip = r'.1 e.tip) ∨
        (chord r.1 e ≤ τ / 8 ∧ chord r'.1 e ≤ τ / 8)) → r ∈ K' := by
  have hcont : ∀ e : Bond N, Continuous fun r : Config (Site N N) n × Config Y n =>
      chord r.1 e := by
    intro e
    unfold chord
    fun_prop
  have hbound : ∀ e : Bond N, ∃ ρ < τ, ∀ r ∈ K, chord r.1 e ≤ ρ := by
    intro e
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, hτ, by simp⟩
    · obtain ⟨r₀, h₀, hmax⟩ := hK.exists_isMaxOn hne (hcont e).continuousOn
      exact ⟨chord r₀.1 e, hKc h₀ e, fun r hr => hmax hr⟩
  choose ρ hρ hle using hbound
  refine ⟨{r | ∀ e, chord r.1 e ≤ max (τ / 8) (ρ e)}, ?_, ?_, ?_⟩
  · apply IsClosed.isCompact
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le (hcont e) continuous_const
  · intro r hr e
    exact (hr e).trans_lt (max_lt (by linarith) (hρ e))
  · intro r r' hr' h e
    rcases h e with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine le_max_of_le_right ?_
      have : chord r.1 e = chord r'.1 e := by simp only [chord, h1, h2]
      exact this ▸ hle e r' hr'
    · exact le_max_of_le_left h1

theorem supported_append {X Y B J : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
    {rules : J → MoveRule X Y B block obs n} {r : Config X n × Config Y n}
    {word : List (Attempt rules)} (h : SupportedWord r word) {a : Attempt rules}
    (ha : Supported a (runState r word)) : SupportedWord r (word ++ [a]) := by
  intro k
  rcases Nat.lt_or_ge k.val word.length with hk | hk
  · have h' := h ⟨k.val, hk⟩
    simpa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] using h'
  · have he : k.val = word.length := by
      have := k.isLt
      simp only [List.length_append, List.length_singleton] at this
      omega
    simpa [he] using ha

/-- Larger constants keep the fixed volume smoothness. -/
theorem RuleSmooth.mono {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
    {C C' : ℝ} {P P' : ℕ} (h : RuleSmooth d C P) (hC : C ≤ C') (hC0 : 0 ≤ C) (hP : P ≤ P')
    (hb : 1 ≤ d.b) : RuleSmooth d C' P' := by
  have hpow : C * d.b ^ P ≤ C' * d.b ^ P' :=
    mul_le_mul hC (pow_le_pow_right₀ hb hP) (pow_nonneg (by linarith) _) (hC0.trans hC)
  refine ⟨h.factors, h.jacMeasurable, h.maps, ?_, ?_, h.allOrders⟩
  · intro m I v r h1 h9 hv
    obtain ⟨hc, hj⟩ := h.quantitative m I v r h1 h9 hv
    refine ⟨fun z => (hc z).trans hpow, fun j mark => ?_⟩
    obtain ⟨hp, hf, hi⟩ := hj j mark
    exact ⟨hp.trans hpow, hf.trans hpow, hi.trans hC⟩
  · intro m I v r h1 h10 hv j mark z
    obtain ⟨hf, hg⟩ := h.mapBound m I v r h1 h10 hv j mark z
    exact ⟨hf.trans hC, hg.trans hC⟩

theorem smoothBound_mono {X E : Type*} [Fintype X] {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Config X n → E} {m : ℕ} {C C' : ℝ} (h : smoothBound F m C)
    (hC : C ≤ C') : smoothBound F m C' :=
  ⟨h.1, fun q k hk => (h.2 q k hk).trans hC⟩

variable {X Y B : Type*} [Fintype X] [Fintype Y] [DecidableEq B] {block : X → B}
  {obs : Y → B} {n : ℕ} {j : MoveRule X Y B block obs n}

theorem smoothMaps_mono {C C' : ℝ} (h : j.SmoothMaps C) (hC0 : 0 < C) (hC : C ≤ C') :
    j.SmoothMaps C' := by
  refine ⟨fun mark => ?_, h.2⟩
  obtain ⟨h1, h2, h3⟩ := h.1 mark
  have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ hC0 hC
  refine ⟨smoothBound_mono h1 hC, smoothBound_mono h2 hC, fun r => ?_⟩
  obtain ⟨a, b, c, d⟩ := h3 r
  exact ⟨hinv.trans a, b.trans hC, hinv.trans c, d.trans hC⟩

theorem weightBounds_mono {b C C' : ℝ} (h : j.WeightBounds b C) (hb : 1 ≤ b) (hC0 : 0 ≤ C)
    (hC : C ≤ C') : j.WeightBounds b C' := by
  have hpow : C * b ^ C ≤ C' * b ^ C' :=
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hb hC)
      (Real.rpow_nonneg (by linarith) _) (hC0.trans hC)
  exact ⟨smoothBound_mono h.1 hpow, fun r mark => (h.2.1 r mark).trans hC,
    fun mark => smoothBound_mono (h.2.2.1 mark) hpow, h.2.2.2⟩

end

end SigmaModel.Hist
