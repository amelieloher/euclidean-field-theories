module

public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
General facts on `smoothBound` for passes which have an ambient formula, used for
`CompactEndpointPasses` and `CompactPassRatioJets` (P2:L1166, L1510–1512, L1760, L1815).
-/

public section

open SigmaModel.Compact Set Filter
open scoped Topology

namespace SigmaModel.CompactPassRatioJets

variable {X : Type*} [Fintype X] {n : ℕ}

omit [Fintype X] in
/-- The ambient points over unit spin configurations form a compact set. -/
theorem isCompact_units : IsCompact {w : X → Amb n | ∀ i, ‖w i‖ = 1} := by
  have h : {w : X → Amb n | ∀ i, ‖w i‖ = 1} =
      Set.pi Set.univ (fun _ : X => Metric.sphere (0 : Amb n) 1) := by
    ext w
    simp
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

omit [Fintype X] in
theorem ne_zero_of_unit {w : X → Amb n} (hw : ∀ i, ‖w i‖ = 1) (i : X) : w i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hw i]; norm_num)

omit [Fintype X] in
theorem unit_coe (q : Config X n) (i : X) : ‖(q i : Amb n)‖ = 1 := by simp

omit [Fintype X] in
/-- Membership in the chart of all configurations means that no vector vanishes. -/
theorem mem_ambientChart_univ {w : X → Amb n} :
    w ∈ ambientChart (Set.univ : Set (Config X n)) ↔ ∀ i, w i ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

theorem isOpen_nonzero : IsOpen {w : X → Amb n | ∀ i, w i ≠ 0} := by
  have h : {w : X → Amb n | ∀ i, w i ≠ 0} = ambientChart (Set.univ : Set (Config X n)) := by
    ext w
    exact mem_ambientChart_univ.symm
  rw [h]
  exact CompactLocalCentres.isOpen_ambientChart _ isOpen_univ

/-- Near a point without zero vectors the normalized extension is its ambient formula. -/
theorem normalizedExtension_eventuallyEq {E : Type*} [Zero E] {F : Config X n → E}
    {G : (X → Amb n) → E}
    (heq : ∀ w : X → Amb n, ∀ hw : ∀ i, w i ≠ 0, F (fun x => unitSpin (w x) (hw x)) = G w)
    {w : X → Amb n} (hw : ∀ i, w i ≠ 0) : normalizedExtension F =ᶠ[𝓝 w] G := by
  filter_upwards [isOpen_nonzero.mem_nhds (show w ∈ {w : X → Amb n | ∀ i, w i ≠ 0} from hw)]
    with v hv
  rw [normalizedExtension, dite_eq_left hv]
  exact heq v hv

/-- `smoothBound` from an ambient formula with jets bounded over unit configurations. -/
theorem smoothBound_of_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config X n → E} {G : (X → Amb n) → E} {m : ℕ} {C : ℝ}
    (heq : ∀ w : X → Amb n, ∀ hw : ∀ i, w i ≠ 0, F (fun x => unitSpin (w x) (hw x)) = G w)
    (hs : ∀ w : X → Amb n, (∀ i, w i ≠ 0) → ContDiffAt ℝ (↑(⊤ : ℕ∞)) G w)
    (hb : ∀ w : X → Amb n, (∀ i, ‖w i‖ = 1) → ∀ k ≤ m, ‖iteratedFDeriv ℝ k G w‖ ≤ C) :
    smoothBound F m C := by
  refine ⟨fun w hw => ?_, fun q k hk => ?_⟩
  · have hw' := mem_ambientChart_univ.mp hw
    exact ((hs w hw').congr_of_eventuallyEq
      (normalizedExtension_eventuallyEq heq hw')).contDiffWithinAt
  · have hu : ∀ i, ‖(q i : Amb n)‖ = 1 := unit_coe q
    rw [((normalizedExtension_eventuallyEq heq
      (ne_zero_of_unit hu)).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hb _ hu k hk

/-- A family of passes with one jointly smooth ambient formula in the trial ratio and the
spins has bounded jets of every order, uniformly in the ratio, and continuous jets. -/
theorem family_of_formula (F : ℝ → Config X n → ℝ) (H : ℝ × (X → Amb n) → ℝ)
    (hs : ∀ p : ℝ × (X → Amb n), (∀ i, p.2 i ≠ 0) → ContDiffAt ℝ (↑(⊤ : ℕ∞)) H p)
    (heq : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ w : X → Amb n, ∀ hw : ∀ i, w i ≠ 0,
      F θ (fun x => unitSpin (w x) (hw x)) = H (θ, w)) :
    (∀ m : ℕ, ∃ D : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, smoothBound (F θ) m D) ∧
    ∀ (m : ℕ) (r : Config X n), ContinuousOn (fun θ =>
      iteratedFDeriv ℝ m (normalizedExtension (F θ)) (fun x => (r x : Amb n)))
        (Set.Icc (1 / 2 : ℝ) 2) := by
  let s : Set (ℝ × (X → Amb n)) := {p | ∀ i, p.2 i ≠ 0}
  have hso : IsOpen s := isOpen_nonzero.preimage continuous_snd
  let inr := ContinuousLinearMap.inr ℝ ℝ (X → Amb n)
  -- the jets in the spins are the joint jets restricted to the spin directions
  have hjet (m : ℕ) (θ : ℝ) (w : X → Amb n) (hw : ∀ i, w i ≠ 0) :
      iteratedFDeriv ℝ m (fun v => H (θ, v)) w =
        (iteratedFDeriv ℝ m H (θ, w)).compContinuousLinearMap (fun _ => inr) := by
    let a : ℝ × (X → Amb n) := (θ, 0)
    let f : ℝ × (X → Amb n) → ℝ := fun p => H (a + p)
    have hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f s := by
      intro p hp
      have hp' : ∀ i, (a + p).2 i ≠ 0 := fun i => by simpa [a] using hp i
      exact ((hs _ hp').comp p (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
    have hpre : IsOpen (inr ⁻¹' s) := hso.preimage inr.continuous
    have hx : inr w ∈ s := hw
    have h := inr.iteratedFDerivWithin_comp_right hf hso.uniqueDiffOn hpre.uniqueDiffOn
      hx (i := m) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen m hpre hx,
      iteratedFDerivWithin_of_isOpen m hso hx] at h
    have hf1 : (f ∘ inr) = fun v => H (θ, v) := by
      funext v
      simp [f, a, inr]
    have hf2 : iteratedFDeriv ℝ m f (inr w) = iteratedFDeriv ℝ m H (θ, w) := by
      change iteratedFDeriv ℝ m (fun p => H (a + p)) (inr w) = _
      rw [iteratedFDeriv_comp_add_left]
      simp [a, inr]
    rwa [hf1, hf2] at h
  have hcont (m : ℕ) : ContinuousOn (fun p : ℝ × (X → Amb n) =>
      iteratedFDeriv ℝ m (fun v => H (p.1, v)) p.2) s := by
    have hH : ContinuousOn (iteratedFDeriv ℝ m H) s := by
      intro p hp
      exact ((hs p hp).continuousAt_iteratedFDeriv (k := m)
        (by exact_mod_cast le_top)).continuousWithinAt
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × (X → Amb n)) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => X → Amb n) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inr)
    have h := T.continuous.comp_continuousOn hH
    exact h.congr fun p hp => hjet m p.1 p.2 hp
  have hext (θ : ℝ) (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 2) (w : X → Amb n) (hw : ∀ i, w i ≠ 0)
      (k : ℕ) : iteratedFDeriv ℝ k (normalizedExtension (F θ)) w =
        iteratedFDeriv ℝ k (fun v => H (θ, v)) w :=
    ((normalizedExtension_eventuallyEq (heq θ hθ) hw).iteratedFDeriv ℝ k).eq_of_nhds
  constructor
  · intro m
    let K : Set (ℝ × (X → Amb n)) := Set.Icc (1 / 2 : ℝ) 2 ×ˢ {w | ∀ i, ‖w i‖ = 1}
    have hK : IsCompact K := isCompact_Icc.prod isCompact_units
    have hKs : K ⊆ s := fun p hp => ne_zero_of_unit hp.2
    have hb (k : ℕ) : ∃ c, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (fun v => H (p.1, v)) p.2‖ ≤ c :=
      hK.exists_bound_of_continuousOn ((hcont k).mono hKs)
    choose c hc using hb
    refine ⟨∑ k ∈ Finset.range (m + 1), |c k|, fun θ hθ => ?_⟩
    refine smoothBound_of_formula (heq θ hθ) (fun w hw => ?_) (fun w hw k hk => ?_)
    · exact (hs (θ, w) hw).comp w (contDiffAt_const.prodMk contDiffAt_id)
    · refine (hc k (θ, w) ⟨hθ, hw⟩).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
  · intro m r
    have hr : ∀ i, (r i : Amb n) ≠ 0 := ne_zero_of_unit (unit_coe r)
    have h : ContinuousOn (fun θ : ℝ =>
        iteratedFDeriv ℝ m (fun v => H (θ, v)) (fun x => (r x : Amb n)))
        (Set.Icc (1 / 2 : ℝ) 2) :=
      (hcont m).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => hr
    exact h.congr fun θ hθ => hext θ hθ _ hr m

/-- A pass without trial ratio: smoothness alone gives all further jet bounds. -/
theorem family_of_const (F : ℝ → Config X n → ℝ) (F₁ : Config X n → ℝ) {m₀ : ℕ} {C : ℝ}
    (h₁ : smoothBound F₁ m₀ C) (heq : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, F θ = F₁) :
    (∀ m : ℕ, ∃ D : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, smoothBound (F θ) m D) ∧
    ∀ (m : ℕ) (r : Config X n), ContinuousOn (fun θ =>
      iteratedFDeriv ℝ m (normalizedExtension (F θ)) (fun x => (r x : Amb n)))
        (Set.Icc (1 / 2 : ℝ) 2) := by
  refine family_of_formula F (fun p => normalizedExtension F₁ p.2) (fun p hp => ?_) ?_
  · have h : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension F₁) p.2 := by
      apply h₁.1.contDiffAt
      exact (CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
        (mem_ambientChart_univ.mpr hp)
    exact h.comp p contDiffAt_snd
  · intro θ hθ w hw
    rw [heq θ hθ, normalizedExtension, dite_eq_left hw]

end SigmaModel.CompactPassRatioJets
