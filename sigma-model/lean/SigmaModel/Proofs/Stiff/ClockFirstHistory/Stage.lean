module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Symmetry
public import SigmaModel.Proofs.Stiff.TerminalInput.EmptyObservation
public import SigmaModel.Proofs.Stiff.ChainConditional
public import SigmaModel.Proofs.Cal.ScalarBump.Symmetry
public import SigmaModel.Proofs.Ends.Geometry

/-!
# The history weight of one first stage

For `ClockFirstHistory` (P2:L2440–2463, L2817, L2895, L2993). A first stage has no observation
spins and its block map is the identity, so its history partition function is a function of the
fine spins. Here: its smoothness, the passage from the joint jets of the history estimates to
its jets, the bounds of `InitialHistoryBound`, and the two forms of the increment bounds.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped ContDiff

namespace SigmaModel.ClockFirstHistory

variable {J : Type} [Fintype J] [LinearOrder J] {R R' n : ℕ} [NeZero R] [NeZero R']

omit [NeZero R] in
theorem spinState_eq (r : State (Site R R) Empty n) : spinState r.1 = r :=
  Prod.ext rfl (funext fun e => e.elim)

/-- The partition function as a function of the fine spins is smooth. -/
theorem smooth_end (d : StepData (Site R R) Empty (Site R R) J n)
    (h : SmoothOn (d.Z ∅) Set.univ) (D : Set (Config (Site R R) n)) :
    ContDiffOn ℝ ∞ (normalizedExtension (fun q => d.Z ∅ (spinState q))) (ambientChart D) := by
  let L : (Site R R → Amb n) →L[ℝ] (Site R R ⊕ Empty → Amb n) :=
    ContinuousLinearMap.pi (Sum.elim
      (fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb n) x)
      (fun e => e.elim))
  have hL : ∀ (p : Site R R → Amb n) (x : Site R R), L p (Sum.inl x) = p x := fun _ _ => rfl
  have he : normalizedExtension (fun q => d.Z ∅ (spinState q)) =
      normalizedExtension (d.Z ∅ ∘ splitState) ∘ L := by
    funext p
    rw [Function.comp_apply]
    unfold normalizedExtension
    by_cases hp : ∀ x, p x ≠ 0
    · have hp' : ∀ z, L p z ≠ 0 := fun z => by
        rcases z with x | e
        · rw [hL]; exact hp x
        · exact e.elim
      rw [dite_eq_left hp, dite_eq_left hp', Function.comp_apply]
      exact congrArg (d.Z ∅) (Prod.ext rfl (funext fun e => e.elim))
    · rw [dite_eq_right hp, dite_eq_right]
      exact fun h' => hp fun x => by rw [← hL p x]; exact h' _
  rw [he]
  refine h.comp L.contDiff.contDiffOn fun p hp => ?_
  obtain ⟨h0, -⟩ := hp
  refine ⟨fun z => ?_, Set.mem_univ _⟩
  rcases z with x | e
  · rw [hL]; exact h0 x
  · exact e.elim

theorem smooth_log_end (d : StepData (Site R R) Empty (Site R R) J n)
    (h : SmoothOn (d.Z ∅) Set.univ) (hpos : ∀ q, 0 < d.Z ∅ (spinState q))
    (D : Set (Config (Site R R) n)) :
    ContDiffOn ℝ ∞ (normalizedExtension (fun q => Real.log (d.Z ∅ (spinState q))))
      (ambientChart D) := by
  have he : normalizedExtension (fun q => Real.log (d.Z ∅ (spinState q))) =
      fun p => Real.log (normalizedExtension (fun q => d.Z ∅ (spinState q)) p) := by
    funext p
    unfold normalizedExtension
    split_ifs
    · rfl
    · exact Real.log_zero.symm
  rw [he]
  refine (smooth_end d h D).log fun p hp => ?_
  obtain ⟨h0, -⟩ := hp
  unfold normalizedExtension
  rw [dite_eq_left h0]
  exact (hpos _).ne'

/-- The logarithmic derivative of the history estimates is the jet of the logarithm. -/
theorem logJet_eq_jet (d : StepData (Site R R) Empty (Site R R) J n)
    (h : SmoothOn (d.Z ∅) Set.univ) (hpos : ∀ q, 0 < d.Z ∅ (spinState q)) {τ : ℝ}
    {q : Config (Site R R) n} (hq : q ∈ chart τ) {m : ℕ} (I : Fin m → Site R R)
    (w : Fin m → Amb n) :
    d.logJet ∅ (spinState q) (Sum.inl ∘ I) w =
      jet (fun q => Real.log (d.Z ∅ (spinState q))) q I w :=
  TerminalHistoryInput.jointJet_empty_eq (U := fun q => Real.log (d.Z ∅ (spinState q)))
    (E := fun r => Real.log (d.Z ∅ r)) (CompactLocalCentres.isOpen_chart τ)
    (smooth_log_end d h hpos _) (fun r _ => by rw [spinState_eq]) (r := spinState q) hq I w

/-- The bounds of `InitialHistoryBound` from the decay and the agreement of the logarithmic
derivatives. The agreement is stated on coordinate squares, whose radius is half the graph
distance, so the rate of agreement is halved. -/
theorem history_bound (d : StepData (Site R R) Empty (Site R R) J n) (hblock : d.block = id)
    (hchart : d.chart = Set.univ) (hsmooth : SmoothOn (d.Z ∅) Set.univ)
    (hpos : ∀ q, 0 < d.Z ∅ (spinState q)) {τ b C c v B₁ c₁ v₁ B₂ c₂ v₂ : ℝ}
    (hrot : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ,
      d.Z ∅ (spinState (rotConfig a q)) = d.Z ∅ (spinState q))
    (hdecay : ∀ r ∈ d.chart, ∀ m (I : Fin m → Site R R ⊕ Empty) (w : Fin m → Amb n),
      admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      |d.logJet ∅ r I w| ≤ B₁ * Real.exp (-c₁ * d.b - v₁ * diameter (d.blockOf ∘ I)))
    (hagree : ∀ r ∈ d.chart, ∀ r' ∈ d.chart,
      ∀ m (I : Fin m → Site R R ⊕ Empty) (w : Fin m → Amb n),
      admissibleJet I → (∀ i, ‖w i‖ ≤ 1) → ∀ i l, d.Agree (ball (d.blockOf (I i)) l) r r' →
      |d.logJet ∅ r I w - d.logJet ∅ r' I w| ≤ B₂ * Real.exp (-c₂ * d.b - v₂ * l))
    (hb : d.b = b) (hb0 : 0 ≤ b) (hB₁ : B₁ ≤ C) (hB₂0 : 0 ≤ B₂)
    (hB₂ : B₂ * Real.exp (v₂/2) ≤ C) (hC : 0 ≤ C) (hc₁ : c ≤ c₁) (hc₂ : c ≤ c₂)
    (hv₁ : v ≤ v₁) (hv₂ : v ≤ v₂/2) (hv₂0 : 0 ≤ v₂) :
    InitialHistoryBound τ b C c v (fun q => d.Z ∅ (spinState q)) := by
  have hmem : ∀ r, r ∈ d.chart := fun r => by rw [hchart]; trivial
  refine ⟨fun q _ => hpos q, smooth_end d hsmooth _, hrot,
    fun m hm hm8 I w hw q hq => ?_⟩
  have hadm : admissibleJet (Sum.inl (β := Empty) ∘ I) := ⟨hm, Or.inl hm8⟩
  have hsites : d.blockOf ∘ (Sum.inl ∘ I) = I := by
    funext i
    exact congrFun hblock (I i)
  have hc₁b : c * b ≤ c₁ * b := mul_le_mul_of_nonneg_right hc₁ hb0
  have hc₂b : c * b ≤ c₂ * b := mul_le_mul_of_nonneg_right hc₂ hb0
  refine ⟨?_, fun q' hq' j l hag => ?_⟩
  · have h := hdecay _ (hmem (spinState q)) m _ w hadm hw
    rw [logJet_eq_jet d hsmooth hpos hq, hsites, hb] at h
    refine h.trans (mul_le_mul hB₁ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC)
    have : v * (diameter I : ℝ) ≤ v₁ * diameter I :=
      mul_le_mul_of_nonneg_right hv₁ (Nat.cast_nonneg _)
    linarith
  · have h := hagree _ (hmem (spinState q)) _ (hmem (spinState q')) m _ w hadm hw j (l/2)
      (fun z hz => by
        rcases z with x | e
        · have h1 := ChainConditional.siteDist_le_of_mem_ball hz
          have h2 : d.blockOf (Sum.inl x) = x := congrFun hblock x
          have h3 : d.blockOf (Sum.inl (β := Empty) (I j)) = I j := congrFun hblock (I j)
          rw [Function.comp_apply, h2, h3, ChainConditional.siteDist_flip] at h1
          exact hag x (by omega)
        · exact e.elim)
    rw [logJet_eq_jet d hsmooth hpos hq, logJet_eq_jet d hsmooth hpos hq', hb] at h
    refine h.trans ?_
    have hl : (l : ℝ) - 1 ≤ 2 * ((l/2 : ℕ) : ℝ) := by
      have : l ≤ 2*(l/2) + 1 := by omega
      have : (l : ℝ) ≤ 2 * ((l/2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have he : Real.exp (-c₂ * b - v₂ * ((l/2 : ℕ) : ℝ)) ≤
        Real.exp (v₂/2) * Real.exp (-c * b - v * l) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : v * (l : ℝ) ≤ v₂/2 * l := mul_le_mul_of_nonneg_right hv₂ (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hl hv₂0
      linarith
    calc B₂ * Real.exp (-c₂ * b - v₂ * ((l/2 : ℕ) : ℝ))
        ≤ B₂ * (Real.exp (v₂/2) * Real.exp (-c * b - v * l)) :=
          mul_le_mul_of_nonneg_left he hB₂0
      _ = B₂ * Real.exp (v₂/2) * Real.exp (-c * b - v * l) := by ring
      _ ≤ C * Real.exp (-c * b - v * l) :=
          mul_le_mul_of_nonneg_right hB₂ (Real.exp_pos _).le

/-- With the identity as block map, a match of block patches is a match of the fine spins. -/
theorem exists_patchMap {block : Site R R → Site R R} {block' : Site R' R' → Site R' R'}
    (hblock : block = id) (hblock' : block' = id) (obs : Empty → Site R R)
    (obs' : Empty → Site R' R') {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    (m : Match A A' l) :
    ∃ p : RulePatchMap block obs block' obs' m,
      ∀ (q : Config (Site R R) n) (q' : Config (Site R' R') n),
        m.agree q q' → p.agree (spinState q) (spinState q') := by
  subst hblock hblock'
  have : IsEmpty {y : Empty // obs y ∈ neighbourhood A l} := ⟨fun y => y.1.elim⟩
  have : IsEmpty {y : Empty // obs' y ∈ neighbourhood A' l} := ⟨fun y => y.1.elim⟩
  exact ⟨⟨m.equiv, Equiv.equivOfIsEmpty _ _, fun _ => rfl, fun y => y.1.elim⟩,
    fun q q' h => ⟨fun x => h x, fun y => y.1.elim⟩⟩

/-- `IncrementMatch` at all margins from the bound for the history partition functions of two
first stages at nonempty patches. -/
theorem increment_match {J' : Type} [Fintype J'] [LinearOrder J']
    (d : StepData (Site R R) Empty (Site R R) J n)
    (d' : StepData (Site R' R') Empty (Site R' R') J' n)
    (hblock : d.block = id) (hblock' : d'.block = id) (hchart : d.chart = Set.univ)
    (hchart' : d'.chart = Set.univ) {same : Bool} {τ b C c v B c₀ v₀ : ℝ}
    (h : ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ), A.Nonempty →
      ∀ m : Match A A' l, m.sameGrid = same →
      ∀ p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m,
      ∀ r₀ ∈ d.chart, ∀ r₁ ∈ d.chart, ∀ r₀' ∈ d'.chart, ∀ r₁' ∈ d'.chart,
        d.Agree (Finset.univ \ A) r₀ r₁ → d'.Agree (Finset.univ \ A') r₀' r₁' →
        p.agree r₀ r₀' → p.agree r₁ r₁' →
        |(Real.log (d.Z ∅ r₁) - Real.log (d.Z ∅ r₀)) -
          (Real.log (d'.Z ∅ r₁') - Real.log (d'.Z ∅ r₀'))| ≤
          B * A.card * Real.exp (-c₀ * b - v₀ * l))
    (hb0 : 0 ≤ b) (hBC : B ≤ C) (hC : 0 ≤ C) (hc : c ≤ c₀) (hv : v ≤ v₀) :
    IncrementMatch same τ (C * Real.exp (-c * b)) v 0
      (fun q => Real.log (d.Z ∅ (spinState q)))
      (fun q => Real.log (d'.Z ∅ (spinState q))) := by
  intro A A' l _ m hm q₀ q₁ u₀ u₁ _ _ _ _ hq hu h0 h1
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hA' : ∀ y, y ∉ A' := fun y hy => by
      have hyn : y ∈ neighbourhood A' l :=
        mem_nbhd.mpr ⟨y, hy, by rw [(Bg.PathGeometry.dist_zero_iff y y).mpr rfl]; omega⟩
      have := (m.changed (m.equiv.symm ⟨y, hyn⟩)).mpr (by simpa using hy)
      simp [hA] at this
    have e1 : q₀ = q₁ := funext fun x => hq x (by simp [hA])
    have e2 : u₀ = u₁ := funext fun x => hu x (hA' x)
    simp [e1, e2, hA]
  obtain ⟨p, hp⟩ := exists_patchMap (n := n) hblock hblock' d.obsBlock d'.obsBlock m
  have hmem : ∀ r, r ∈ d.chart := fun r => by rw [hchart]; trivial
  have hmem' : ∀ r, r ∈ d'.chart := fun r => by rw [hchart']; trivial
  have key := h A A' l hA m hm p (spinState q₀) (hmem _) (spinState q₁) (hmem _)
    (spinState u₀) (hmem' _) (spinState u₁) (hmem' _)
    (fun z hz => by
      rcases z with x | e
      · have h2 : d.blockOf (Sum.inl x) = x := congrFun hblock x
        rw [h2] at hz
        exact hq x (Finset.mem_sdiff.mp hz).2
      · exact e.elim)
    (fun z hz => by
      rcases z with x | e
      · have h2 : d'.blockOf (Sum.inl x) = x := congrFun hblock' x
        rw [h2] at hz
        exact hu x (Finset.mem_sdiff.mp hz).2
      · exact e.elim)
    (hp _ _ h0) (hp _ _ h1)
  refine key.trans ?_
  have he : Real.exp (-c₀ * b - v₀ * l) ≤ Real.exp (-c * b) * Real.exp (-v * l) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : c * b ≤ c₀ * b := mul_le_mul_of_nonneg_right hc hb0
    have h3 : v * (l : ℝ) ≤ v₀ * l := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    linarith
  calc B * A.card * Real.exp (-c₀ * b - v₀ * l)
      ≤ C * A.card * (Real.exp (-c * b) * Real.exp (-v * l)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hBC (Nat.cast_nonneg _)) he (Real.exp_pos _).le
          (mul_nonneg hC (Nat.cast_nonneg _))
    _ = C * Real.exp (-c * b) * A.card * Real.exp (-v * l) := by ring

end SigmaModel.ClockFirstHistory
