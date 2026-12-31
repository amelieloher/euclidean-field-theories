module

public import SigmaModel.Proofs.Hist.BirthScore.Tracked
public import SigmaModel.Proofs.Hist.BirthScore.Factors
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The score of the history weight

On active collections the score is the derivative of the exponent plus the sum of
the logarithmic derivatives of the local factors. Adding a history changes it by
the score of the rate (P2:L2110–2130).
-/

public section

open SigmaModel.Compact SigmaModel.Hist MeasureTheory
open scoped Topology

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-! ### Differentiability on the joint chart -/

/-- The normalized extension of `f` is differentiable at `r`. -/
@[expose] def DiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : State X Y n → E) (r : State X Y n) : Prop :=
  DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) (amb r)

/-- All spins of `T q` are differentiable at `r`. -/
@[expose] def DiffMap (T : State X Y n → State X Y n) (r : State X Y n) : Prop :=
  ∀ y, DiffAt (fun q => (joinState (T q) y : Amb n)) r

omit [DecidableEq X] [DecidableEq Y] in
theorem amb_nonzero_nhds (r : State X Y n) :
    ∀ᶠ p in 𝓝 (amb r), ∀ y, p y ≠ 0 := by
  have h := (isOpen_split (X := X) (Y := Y) (n := n) isOpen_univ).mem_nhds
    (amb_mem (Set.mem_univ r))
  filter_upwards [h] with p hp
  exact hp.1

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State X Y n → E} {T : State X Y n → State X Y n} {r : State X Y n}
    (hf : DiffAt f (T r)) (hT : DiffMap T r) : DiffAt (fun q => f (T q)) r := by
  unfold DiffAt at hf ⊢
  let T' : (X ⊕ Y → Amb n) → X ⊕ Y → Amb n := fun p y =>
    normalizedExtension ((fun q => (joinState (T q) y : Amb n)) ∘ splitState) p
  have h1 : DifferentiableAt ℝ T' (amb r) := differentiableAt_pi.mpr hT
  have h2 : T' (amb r) = amb (T r) := funext fun y =>
    normalizedExtension_amb (fun q => (joinState (T q) y : Amb n)) r
  have hf' : DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) (T' (amb r)) := by
    rw [h2]
    exact hf
  refine (hf'.comp (amb r) h1).congr_of_eventuallyEq ?_
  filter_upwards [amb_nonzero_nhds r] with p hp
  have h3 : T' p = amb (T (splitState fun x => unitSpin (p x) (hp x))) := by
    funext y
    simp only [T', normalizedExtension, dite_eq_left hp]
    rfl
  rw [Function.comp_apply, h3, normalizedExtension_amb, normalizedExtension,
    dite_eq_left hp]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem diffMap_id (r : State X Y n) : DiffMap (fun q => q) r := by
  intro y
  unfold DiffAt
  have h0 : amb r y ≠ 0 := by
    intro h
    have := norm_amb r y
    simp [h] at this
  have h1 : DifferentiableAt ℝ (fun p : X ⊕ Y → Amb n => p y) (amb r) :=
    (differentiableAt_pi.mp differentiableAt_id) y
  have h2 : DifferentiableAt ℝ (fun p : X ⊕ Y → Amb n => ‖p y‖⁻¹ • p y) (amb r) :=
    ((h1.norm ℝ h0).inv (norm_ne_zero_iff.mpr h0)).smul h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [amb_nonzero_nhds r] with p hp
  rw [normalizedExtension, dite_eq_left hp]
  change (joinState (splitState fun x => unitSpin (p x) (hp x)) y : Amb n) = _
  cases y <;> rfl

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem diffMap_inv (h : RuleSmooth d C P) (L : List (Attempt d.rules)) (r : State X Y n) :
    DiffMap (inv L) r := by
  induction L generalizing r with
  | nil => exact diffMap_id r
  | cons a L ih =>
    have hstep : DiffMap (fun q => (attemptMap a).symm q) r := by
      obtain ⟨j, m⟩ := a
      cases m with
      | none => exact diffMap_id r
      | some mark =>
        intro y
        exact differentiableAt_ext isOpen_univ
          (f := fun q => (joinState (((d.rules j).map mark).symm q) y : Amb n))
          (h.maps j mark y _ (Or.inr rfl)) (Set.mem_univ r)
    intro y
    exact DiffAt.comp (ih _ y) hstep

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.add {f g : State X Y n → ℝ} {r : State X Y n} (hf : DiffAt f r)
    (hg : DiffAt g r) : DiffAt (fun q => f q + g q) r := by
  refine (DifferentiableAt.add hf hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, normalizedExtension, Function.comp_apply]
  split <;> simp

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.sub {f g : State X Y n → ℝ} {r : State X Y n} (hf : DiffAt f r)
    (hg : DiffAt g r) : DiffAt (fun q => f q - g q) r := by
  refine (DifferentiableAt.sub hf hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, normalizedExtension, Function.comp_apply]
  split <;> simp

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.const_mul {f : State X Y n → ℝ} {r : State X Y n} (hf : DiffAt f r)
    (c : ℝ) : DiffAt (fun q => c * f q) r := by
  refine (DifferentiableAt.const_mul hf c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [normalizedExtension, Function.comp_apply]
  split <;> simp

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.log {f : State X Y n → ℝ} {r : State X Y n} (hf : DiffAt f r)
    (h0 : f r ≠ 0) : DiffAt (fun q => Real.log (f q)) r := by
  have h1 : normalizedExtension (f ∘ splitState) (amb r) ≠ 0 := by
    rwa [normalizedExtension_amb]
  refine (DifferentiableAt.log hf h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [normalizedExtension, Function.comp_apply]
  split <;> simp

omit [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.list_sum {ι : Type*} (L : List ι) (f : ι → State X Y n → ℝ)
    (r : State X Y n) (hf : ∀ i ∈ L, DiffAt (f i) r) :
    DiffAt (fun q => (L.map fun i => f i q).sum) r := by
  induction L with
  | nil =>
    refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => ?_)
    simp [normalizedExtension]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem DiffAt.continuousAt {f : State X Y n → ℝ} {r : State X Y n} (hf : DiffAt f r) :
    ContinuousAt f r := by
  have h1 : Continuous (amb : State X Y n → X ⊕ Y → Amb n) := by
    refine continuous_pi fun y => ?_
    cases y with
    | inl x =>
      exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    | inr y =>
      exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
  have h2 := (DifferentiableAt.continuousAt hf).comp h1.continuousAt
  exact h2.congr (Filter.Eventually.of_forall fun q => normalizedExtension_amb f q)

/-- Functions which agree near `r` have the same first jets. -/
theorem jointJet_congr {f g : State X Y n → ℝ} {r : State X Y n} (h : f =ᶠ[𝓝 r] g)
    (z : X ⊕ Y) (v : Amb n) : jointJet f r ![z] ![v] = jointJet g r ![z] ![v] := by
  obtain ⟨U, hU, hUo, hrU⟩ := eventually_nhds_iff.mp h
  have he : normalizedExtension (f ∘ splitState) =ᶠ[𝓝 (amb r)]
      normalizedExtension (g ∘ splitState) := by
    filter_upwards [(isOpen_split hUo).mem_nhds (amb_mem hrU)] with p hp
    obtain ⟨hnz, hpU⟩ := hp
    rw [normalizedExtension, normalizedExtension, dite_eq_left hnz, dite_eq_left hnz]
    exact hU _ hpU
  have hf := he.fderiv_eq (𝕜 := ℝ)
  simp only [jointJet, jet, iteratedFDeriv_one_apply]
  change fderiv ℝ (normalizedExtension (f ∘ splitState)) (amb r) _ =
    fderiv ℝ (normalizedExtension (g ∘ splitState)) (amb r) _
  rw [hf]

/-! ### The score -/

/-- What the score needs from the statements on the history law at `r`. -/
structure Facts (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ)
    (r : State X Y n) : Prop where
  rules : RuleProperties d C P c₀ cPath
  smooth : RuleSmooth d C P
  chart : r ∈ d.chart
  factor : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ
  support : ∀ γ : d.Collection, Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, r ∈ d.closedSupport g) →
    Collection.undo γ r ∈ d.chart ∧
      ∀ g : d.Word, g.IsHistory d.cap → r ∈ d.closedSupport g →
        (∀ h ∈ memberList γ, g.compatible h) →
        c₀ * g.1.count ≤
          d.energy (Collection.undo (Collection.insert γ g) r) -
          d.energy (Collection.undo γ r)

variable {r : State X Y n} {E : Set d.Word}

theorem Facts.diffFactor (hF : Facts d C P c₀ cPath r) {g : d.Word}
    (hg : g.IsHistory d.cap) : DiffAt (d.localWeight g) r :=
  differentiableAt_ext isOpen_univ (hF.factor g hg) (Set.mem_univ r)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem closed_of_pos {g : d.Word} (h : 0 < d.localWeight g r) : r ∈ d.closedSupport g :=
  subset_closure h

theorem Facts.diffEnergy (hF : Facts d C P c₀ cPath r) {s : State X Y n}
    (hs : s ∈ d.chart) : DiffAt d.energy s :=
  differentiableAt_ext hF.rules.domains.1 hF.rules.energy.2 hs

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_fun (γ : d.Collection) : (fun q => Collection.undo γ q) =
    inv ((memberList γ).flatMap fun g => g.attempts.reverse) :=
  funext fun q => undoAll_eq γ q

theorem Facts.diffExponent (hF : Facts d C P c₀ cPath r) {γ : d.Collection}
    (hu : Collection.undo γ r ∈ d.chart) : DiffAt (fun q => d.exponent q γ) r := by
  have h1 : DiffAt (fun q => d.energy (Collection.undo γ q)) r := by
    have h2 : DiffMap (fun q => Collection.undo γ q) r := by
      rw [undo_fun]
      exact diffMap_inv hF.smooth _ r
    exact DiffAt.comp (hF.diffEnergy hu) h2
  exact (h1.sub (hF.diffEnergy hF.chart)).const_mul (-d.b)

theorem Facts.undo_mem (hF : Facts d C P c₀ cPath r) {γ : d.Collection}
    (hγ : d.active E r γ) : Collection.undo γ r ∈ d.chart :=
  (hF.support γ hγ.2.1 fun g hg => closed_of_pos (hγ.2.2 g hg).2).1

theorem Facts.active_nhds (hF : Facts d C P c₀ cPath r) {γ : d.Collection}
    (hγ : d.active E r γ) : ∀ᶠ q in 𝓝 r, d.active E q γ := by
  classical
  have h1 : ∀ᶠ q in 𝓝 r, q ∈ d.chart := hF.rules.domains.1.mem_nhds hF.chart
  have h2 : ∀ᶠ q in 𝓝 r, ∀ g ∈ (memberList γ).toFinset, 0 < d.localWeight g q := by
    rw [Filter.eventually_all_finset]
    intro g hg
    rw [List.mem_toFinset] at hg
    exact (hF.diffFactor (member_history hγ.2.1 hg)).continuousAt.eventually_const_lt
      (hγ.2.2 g hg).2
  filter_upwards [h1, h2] with q hq1 hq2
  exact ⟨hq1, hγ.2.1, fun g hg => ⟨(hγ.2.2 g hg).1, hq2 g (List.mem_toFinset.mpr hg)⟩⟩

/-- The derivative of the exponent. -/
@[expose] noncomputable def DE (d : StepData X Y (Site R R) J n) (r : State X Y n)
    (z : X ⊕ Y) (v : Amb n) (γ : d.Collection) : ℝ :=
  jointJet (fun q => d.exponent q γ) r ![z] ![v]

/-- The logarithmic derivative of a local factor. -/
@[expose] noncomputable def qf (d : StepData X Y (Site R R) J n) (r : State X Y n)
    (z : X ⊕ Y) (v : Amb n) (g : d.Word) : ℝ :=
  jointJet (d.localWeight g) r ![z] ![v] / d.localWeight g r

theorem hasDerivAt_log_factor (hF : Facts d C P c₀ cPath r) {g : d.Word}
    (hg : g.IsHistory d.cap) (hpos : 0 < d.localWeight g r) (z : X ⊕ Y) (v : Amb n) :
    HasDerivAt (fun t => Real.log (d.localWeight g (curve r z v t))) (qf d r z v g) 0 := by
  have h := hasDerivAt_jet (hF.diffFactor hg) z v
  have := h.log (by rw [curve_zero]; exact hpos.ne')
  rwa [curve_zero] at this

theorem hasDerivAt_log_list (hF : Facts d C P c₀ cPath r) (L : List d.Word)
    (hL : ∀ g ∈ L, g.IsHistory d.cap ∧ 0 < d.localWeight g r) (z : X ⊕ Y) (v : Amb n) :
    HasDerivAt (fun t => (L.map fun g => Real.log (d.localWeight g (curve r z v t))).sum)
      (L.map (qf d r z v)).sum 0 := by
  induction L with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hasDerivAt_log_factor hF (hL a List.mem_cons_self).1
      (hL a List.mem_cons_self).2 z v).add (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem log_prod_pos (L : List d.Word) (f : d.Word → ℝ) (hf : ∀ g ∈ L, 0 < f g) :
    0 < (L.map f).prod ∧ Real.log (L.map f).prod = (L.map fun g => Real.log (f g)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hf a List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_pos ha h1, by rw [Real.log_mul ha.ne' h1.ne', h2]⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem log_weight {q : State X Y n} {γ : d.Collection} (hγ : d.active E q γ) :
    Real.log (d.weight E q γ) =
      d.exponent q γ + ((memberList γ).map fun g => Real.log (d.localWeight g q)).sum := by
  obtain ⟨h1, h2⟩ := log_prod_pos (memberList γ) (fun g => d.localWeight g q)
    fun g hg => (hγ.2.2 g hg).2
  unfold StepData.weight
  rw [ite_eq_left hγ, Real.log_mul (Real.exp_ne_zero _) h1.ne', Real.log_exp, h2]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem weight_pos_iff (q : State X Y n) (γ : d.Collection) :
    0 < d.weight E q γ ↔ d.active E q γ := by
  unfold StepData.weight
  by_cases h : d.active E q γ
  · rw [ite_eq_left h]
    refine iff_of_true (mul_pos (Real.exp_pos _) ?_) h
    exact (log_prod_pos (memberList γ) (fun g => d.localWeight g q)
      fun g hg => (h.2.2 g hg).2).1
  · rw [ite_eq_right h]
    exact iff_of_false (lt_irrefl 0) h

omit [Fintype X] [Fintype Y] in
theorem tendsto_curve (r : State X Y n) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) :
    Filter.Tendsto (curve r z v) (𝓝 0) (𝓝 r) := by
  obtain ⟨W, hW, -⟩ := hasDerivAt_amb_curve r z v hv
  have h1 := hasDerivAt_pi.mp hW
  have h2 : ∀ y, ContinuousAt (fun t => joinState (curve r z v t) y) 0 := fun y =>
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (h1 y).continuousAt
  have h3 : ContinuousAt (curve r z v) 0 := by
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun x => ?_)
      (continuousAt_pi.mpr fun y => ?_)
    · exact h2 (Sum.inl x)
    · exact h2 (Sum.inr y)
  have := h3.tendsto
  rwa [curve_zero] at this

/-- The score of an active collection, as a derivative along the curve. -/
theorem score_facts (hF : Facts d C P c₀ cPath r) {γ : d.Collection}
    (hγ : d.active E r γ) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) :
    d.score E r z v γ = DE d r z v γ + ((memberList γ).map (qf d r z v)).sum ∧
    HasDerivAt (fun t => Real.log (d.weight E (curve r z v t) γ))
      (d.score E r z v γ) 0 := by
  set G : State X Y n → ℝ := fun q =>
    d.exponent q γ + ((memberList γ).map fun g => Real.log (d.localWeight g q)).sum with hG
  have hmem : ∀ g ∈ memberList γ, g.IsHistory d.cap ∧ 0 < d.localWeight g r :=
    fun g hg => ⟨member_history hγ.2.1 hg, (hγ.2.2 g hg).2⟩
  have hdE := hF.diffExponent (hF.undo_mem hγ)
  have hdG : DiffAt G r := by
    refine hdE.add (DiffAt.list_sum _ (fun g q => Real.log (d.localWeight g q)) r
      fun g hg => ?_)
    exact (hF.diffFactor (hmem g hg).1).log (hmem g hg).2.ne'
  have hev : (fun q => Real.log (d.weight E q γ)) =ᶠ[𝓝 r] G := by
    filter_upwards [hF.active_nhds hγ] with q hq
    exact log_weight hq
  have hD : HasDerivAt (fun t => G (curve r z v t))
      (DE d r z v γ + ((memberList γ).map (qf d r z v)).sum) 0 :=
    (hasDerivAt_jet hdE z v).add (hasDerivAt_log_list hF _ hmem z v)
  have hs : d.score E r z v γ = DE d r z v γ + ((memberList γ).map (qf d r z v)).sum := by
    unfold StepData.score
    rw [ite_eq_left hγ, jointJet_congr hev]
    exact (hasDerivAt_jet hdG z v).unique hD
  refine ⟨hs, ?_⟩
  rw [hs]
  refine hD.congr_of_eventuallyEq ?_
  exact (tendsto_curve r z hv).eventually hev

/-! ### Adding a history -/

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem active_insert {γ : d.Collection} {g : d.Word} (hg : d.admits E r γ g) :
    d.active E r (Collection.insert γ g) := by
  obtain ⟨hγ, hh, hE, hpos, hc⟩ := hg
  refine ⟨hγ.1, insert_valid hγ.2.1 hh hc, fun k hk => ?_⟩
  rw [(insert_perm hγ.2.1 hh hc).mem_iff, List.mem_cons] at hk
  rcases hk with rfl | hk
  · exact ⟨hE, hpos⟩
  · exact hγ.2.2 k hk

theorem birth_eq (hF : Facts d C P c₀ cPath r) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) (z : X ⊕ Y) (v : Amb n) :
    d.birthScore E r z v γ g =
      qf d r z v g + (DE d r z v (Collection.insert γ g) - DE d r z v γ) := by
  have hγ := hg.1
  have hh := hg.2.1
  have hpos := hg.2.2.2.1
  have hγ' := active_insert hg
  set G : State X Y n → ℝ := fun q => Real.log (d.localWeight g q) +
    (d.exponent q (Collection.insert γ g) - d.exponent q γ) with hG
  have hE1 := hF.diffExponent (hF.undo_mem hγ)
  have hE2 := hF.diffExponent (hF.undo_mem hγ')
  have hdG : DiffAt G r := ((hF.diffFactor hh).log hpos.ne').add (hE2.sub hE1)
  have hev : (fun q => Real.log (d.rate E q γ g)) =ᶠ[𝓝 r] G := by
    have h1 : ∀ᶠ q in 𝓝 r, 0 < d.localWeight g q :=
      (hF.diffFactor hh).continuousAt.eventually_const_lt hpos
    filter_upwards [hF.active_nhds hγ, h1] with q hq hq1
    have ha : d.admits E q γ g := ⟨hq, hh, hg.2.2.1, hq1, hg.2.2.2.2⟩
    unfold StepData.rate
    rw [ite_eq_left ha, Real.log_mul hq1.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hD : HasDerivAt (fun t => G (curve r z v t))
      (qf d r z v g + (DE d r z v (Collection.insert γ g) - DE d r z v γ)) 0 :=
    (hasDerivAt_log_factor hF hh hpos z v).add
      ((hasDerivAt_jet hE2 z v).sub (hasDerivAt_jet hE1 z v))
  unfold StepData.birthScore
  rw [ite_eq_left hg, jointJet_congr hev]
  exact (hasDerivAt_jet hdG z v).unique hD

theorem score_insert (hF : Facts d C P c₀ cPath r) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) :
    d.score E r z v (Collection.insert γ g) - d.score E r z v γ =
      d.birthScore E r z v γ g := by
  have hγ := hg.1
  rw [(score_facts hF (active_insert hg) z hv).1, (score_facts hF hγ z hv).1,
    birth_eq hF hg,
    ((insert_perm hγ.2.1 hg.2.1 hg.2.2.2.2).map (qf d r z v)).sum_eq,
    List.map_cons, List.sum_cons]
  ring

/-! ### Measurability -/

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_active (hw : Measurable (Function.uncurry (d.weights E).weight))
    (q : State X Y n) : MeasurableSet {γ : d.Collection | d.active E q γ} := by
  have h : Measurable fun γ => d.weight E q γ := hw.comp measurable_prodMk_left
  have : {γ : d.Collection | d.active E q γ} = {γ | 0 < d.weight E q γ} :=
    Set.ext fun γ => (weight_pos_iff q γ).symm
  rw [this]
  exact measurableSet_lt measurable_const h

theorem measurable_score (hF : Facts d C P c₀ cPath r)
    (hw : Measurable (Function.uncurry (d.weights E).weight)) (z : X ⊕ Y) {v : Amb n}
    (hv : ‖v‖ ≤ 1) : Measurable (d.score E r z v) := by
  classical
  let u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let f : ℕ → d.Collection → ℝ := fun k γ =>
    if d.active E r γ then
      (u k)⁻¹ * (Real.log (d.weight E (curve r z v (u k)) γ) - Real.log (d.weight E r γ))
    else 0
  have hm : ∀ q : State X Y n, Measurable fun γ => d.weight E q γ := fun q =>
    hw.comp measurable_prodMk_left
  have hf : ∀ k, Measurable (f k) := fun k =>
    Measurable.ite (measurableSet_active hw r)
      (((hm _).log.sub (hm _).log).const_mul _) measurable_const
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun γ => ?_)
  by_cases hγ : d.active E r γ
  · have h := (score_facts hF hγ z hv).2.tendsto_slope_zero
    have hu : Filter.Tendsto u Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Filter.Eventually.of_forall fun k => by
        simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity
    refine (h.comp hu).congr fun k => ?_
    simp only [Function.comp_apply, zero_add, curve_zero, smul_eq_mul, f, ite_eq_left hγ]
  · have h0 : d.score E r z v γ = 0 := by
      unfold StepData.score
      rw [ite_eq_right hγ]
    have : (fun k => f k γ) = fun _ => 0 := funext fun k => ite_eq_right hγ
    rw [this, h0]
    exact tendsto_const_nhds

end SigmaModel.HistoryBirthScore
