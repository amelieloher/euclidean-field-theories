module

public import SigmaModel.Proofs.Hist.Trial.Factors
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# p.cpt.history/smooth: the integral over the histories (P2:L1815, L1878)

For `HistoryTrialPartition` and `HistoryTrialTests`. The reference law of collections does not
depend on the trial ratio. The integrand is the weight of a collection times a smooth function of
its inverse state. If the inverse states which carry positive weight stay in a compact set, the
integrand has jets bounded uniformly in the ratio and the collection, so the integral is smooth
near the state and its jets are continuous in the ratio (`jets_integral`).
-/

@[expose] public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryTrial

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  {d : StepData X Y (Site R R) J n} {f : TrialFactors d} {θ : ℝ}

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem undo_trial (γ : d.Collection) (r : State X Y n) :
    Collection.undo (rules := (d.trial f θ).rules) (budget := d.budget) γ r = back (trail γ) r := by
  rw [← undo_eq_back]
  unfold Collection.undo
  congr 1
  funext z g
  unfold Word.undo
  congr 1
  funext w a
  exact congrArg (fun e : State X Y n ≃ State X Y n => e.symm w) (attemptMap_ratio d.rules f θ a)

/-- The collections which are valid and avoid the excluded words. -/
def Good (E : Set d.Word) (γ : d.Collection) : Prop :=
  Collection.Valid d.cap γ ∧ ∀ g ∈ memberList γ, g ∉ E

/-- The product of the local weights of the members. -/
noncomputable def prodW (f : TrialFactors d) (θ : ℝ) (γ : d.Collection) (r : State X Y n) : ℝ :=
  ((memberList γ).map fun g => lw f θ g r).prod

/-- The weight of a collection times a function of its inverse state. -/
noncomputable def term (f : TrialFactors d) (E : Set d.Word) (g0 : State X Y n → ℝ) (θ : ℝ)
    (γ : d.Collection) (r : State X Y n) : ℝ := by
  classical
  exact if Good E γ then
    Real.exp (-d.b * (d.energy (back (trail γ) r) - d.energy r)) * g0 (back (trail γ) r) *
      prodW f θ γ r
  else 0

section Props

variable {C c₀ cPath : ℝ} {Q : ℕ} (h : TrialHyp d f C Q c₀ cPath)
include h

theorem weight_trial (hθ : θ ∈ trialRange) (E : Set d.Word) (g0 : State X Y n → ℝ)
    {r : State X Y n} (hr : r ∈ d.chart) (γ : d.Collection) :
    (d.trial f θ).weight E r γ * g0 (back (trail γ) r) = term f E g0 θ γ r := by
  classical
  have hv : Collection.Valid (rules := (d.trial f θ).rules) (budget := d.budget) d.cap γ =
      Collection.Valid d.cap γ := collectionValid_ratio d.rules f θ d.cap γ
  have hl : (fun g : d.Word => (d.trial f θ).localWeight g r) = fun g => lw f θ g r :=
    funext fun g => localWeight_trial g r
  have hprod : ((memberList γ : List d.Word).map fun g => (d.trial f θ).localWeight g r).prod =
      prodW f θ γ r :=
    congrArg (fun φ : d.Word → ℝ => ((memberList γ).map φ).prod) hl
  have hact : (d.trial f θ).active E r γ ↔
      Good E γ ∧ ∀ g ∈ memberList γ, 0 < lw f θ g r := by
    constructor
    · rintro ⟨_, hval, hm⟩
      refine ⟨⟨hv ▸ hval, fun g hg => (hm g hg).1⟩, fun g hg => ?_⟩
      rw [← localWeight_trial]
      exact (hm g hg).2
    · rintro ⟨⟨hval, hE⟩, hpos⟩
      refine ⟨hr, hv.symm ▸ hval, fun g hg => ⟨hE g hg, ?_⟩⟩
      exact (localWeight_trial (f := f) (θ := θ) g r).symm ▸ hpos g hg
  have hexp : (d.trial f θ).exponent r γ =
      -d.b * (d.energy (back (trail γ) r) - d.energy r) := by
    unfold StepData.exponent
    exact congrArg (fun z => -d.b * (d.energy z - d.energy r)) (undo_trial γ r)
  unfold term StepData.weight
  by_cases ha : (d.trial f θ).active E r γ
  · rw [ite_eq_left ha, ite_eq_left (hact.mp ha).1, hexp, ← hprod]
    exact mul_right_comm _ _ _
  · rw [ite_eq_right ha, zero_mul]
    split
    · next hg =>
      have : ∃ g ∈ memberList γ, lw f θ g r = 0 := by
        by_contra hc
        push Not at hc
        exact ha (hact.mpr ⟨hg, fun g hm => (lw_nonneg h hθ g r).lt_of_ne (hc g hm).symm⟩)
      obtain ⟨g, hm, h0⟩ := this
      unfold prodW
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨g, hm, h0⟩), mul_zero]
    · rfl

/-- Smoothness and continuity in the ratio of the integral over the collections. -/
theorem jets_integral (E : Set d.Word) (g0 : State X Y n → ℝ) (D : Set (State X Y n))
    (hD : IsOpen D) (hDc : D ⊆ d.chart) (hg0 : ContDiffOn ℝ (⊤ : ℕ∞) (lift g0) (amb D))
    (S : Set (State X Y n)) (hS : IsCompact S) (hSD : S ⊆ D)
    (K : Set (State X Y n)) (hK : IsCompact K) (hKc : K ⊆ d.chart)
    (O : Set (State X Y n)) (hO : IsOpen O) (hOK : O ⊆ K) (r0 : State X Y n) (hr0 : r0 ∈ O)
    (hpos : ∀ θ ∈ trialRange, ∀ γ : d.Collection, Collection.Valid d.cap γ → ∀ r ∈ O,
      (∀ g ∈ memberList γ, lw f θ g r ≠ 0) → back (trail γ) r ∈ S)
    (μ : Measure d.Collection) [IsFiniteMeasure μ]
    (hmeas : ∀ θ ∈ trialRange, ∀ r ∈ O,
      AEStronglyMeasurable (fun γ => term f E g0 θ γ r) μ) :
    ∃ U : Set (X ⊕ Y → Amb n), IsOpen U ∧ coords r0 ∈ U ∧
      (∀ θ ∈ trialRange,
        ContDiffOn ℝ (⊤ : ℕ∞) (lift fun r => ∫ γ, term f E g0 θ γ r ∂μ) U) ∧
      JetCont (fun θ => lift fun r => ∫ γ, term f E g0 θ γ r ∂μ) trialRange (coords r0) := by
  classical
  set A : (X ⊕ Y → Amb n) → ℝ := lift fun r => Real.exp (-d.b * d.energy r) * g0 r with hA
  set B : (X ⊕ Y → Amb n) → ℝ := lift fun r => Real.exp (d.b * d.energy r) with hB
  have hen : ContDiffOn ℝ (⊤ : ℕ∞) (lift d.energy) (amb d.chart) := (base_props h).energy.2
  have hAs : ContDiffOn ℝ (⊤ : ℕ∞) A (amb D) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (lift d.energy) (amb D) := hen.mono fun u hu => by
      obtain ⟨hn, hp⟩ := mem_amb.mp hu
      exact mem_amb.mpr ⟨hn, hDc hp⟩
    refine (((contDiffOn_const (c := -d.b)).mul h1).exp.mul hg0).congr fun u hu => ?_
    have hn := amb_sub_nonzero D hu
    simp only [hA, lift_apply _ hn]
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) B (amb d.chart) := by
    refine ((contDiffOn_const (c := d.b)).mul hen).exp.congr fun u hu => ?_
    have hn := amb_sub_nonzero _ hu
    simp only [hB, lift_apply _ hn]
  set e : d.Collection → (X ⊕ Y → Amb n) → ℝ := fun γ u => A (Phi (trail γ) u) * B u with he
  set Ω : d.Collection → Set (X ⊕ Y → Amb n) := fun γ => amb O ∩ Phi (trail γ) ⁻¹' amb D with hΩ
  have hOo : IsOpen (amb O) := isOpen_amb hO
  have hOc : amb O ⊆ amb d.chart := fun u hu => by
    obtain ⟨hn, hp⟩ := mem_amb.mp hu
    exact mem_amb.mpr ⟨hn, hKc (hOK hp)⟩
  have hΩo : ∀ γ, IsOpen (Ω γ) := fun γ =>
    ((contDiffOn_Phi h (trail γ)).1.continuousOn.mono (amb_sub_nonzero O)).isOpen_inter_preimage
      hOo (isOpen_amb hD)
  have hes : ∀ γ, ContDiffOn ℝ (⊤ : ℕ∞) (e γ) (Ω γ) := fun γ =>
    (hAs.comp ((contDiffOn_Phi h (trail γ)).1.mono fun u hu => amb_sub_nonzero O hu.1)
      fun u hu => hu.2).mul (hBs.mono fun u hu => hOc hu.1)
  set H : ℝ → d.Collection → (X ⊕ Y → Amb n) → ℝ := fun θ γ => lift (term f E g0 θ γ) with hH
  -- near a point of `amb O` the integrand is the smooth formula or vanishes
  have key : ∀ γ : d.Collection, ∀ u ∈ amb O,
      ((Good E γ ∧ Phi (trail γ) u ∈ amb S) ∧ ∀ θ ∈ trialRange,
        H θ γ =ᶠ[𝓝 u] fun w => e γ w * QQ f θ γ w) ∨ ∀ θ ∈ trialRange, H θ γ =ᶠ[𝓝 u] 0 := by
    intro γ u hu
    have hun := amb_sub_nonzero O hu
    by_cases hg : Good E γ
    · by_cases hc : Phi (trail γ) u ∈ amb S
      · refine Or.inl ⟨⟨hg, hc⟩, fun θ hθ => ?_⟩
        filter_upwards [hOo.mem_nhds hu] with w hw
        have hwn := amb_sub_nonzero O hw
        simp only [hH, he, hA, hB]
        rw [lift_apply _ hwn, lift_Phi _ _ hwn, lift_apply _ hwn, QQ_apply _ hwn]
        unfold term prodW
        have hexp : ∀ x y : ℝ, Real.exp (-d.b * (x - y)) =
            Real.exp (-d.b * x) * Real.exp (d.b * y) := fun x y => by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [ite_eq_left hg, hexp]
        ring
      · refine Or.inr fun θ hθ => ?_
        have hcont : ContinuousAt (fun w => unitDir (Phi (trail γ) w)) u := by
          have h1 := (contDiffOn_Phi h (trail γ)).1.continuousOn
          have h2 := (contDiffOn_unitDir (X := X) (Y := Y) (n := n)).continuousOn
          exact (h2.comp h1 (contDiffOn_Phi h (trail γ)).2).continuousAt
            (isOpen_nonzero.mem_nhds hun)
        have hval : ∀ w (hw : w ∈ nonzero X Y n),
            unitDir (Phi (trail γ) w) = coords (back (trail γ) (point w hw)) := fun w hw => by
          obtain ⟨hn, hp⟩ := Phi_spec (trail γ) hw
          rw [← coords_point _ hn, hp]
        have hnot : unitDir (Phi (trail γ) u) ∉ coords '' S := by
          rintro ⟨z, hz, hzu⟩
          rw [hval u hun] at hzu
          exact hc ((Phi_mem_amb _ hun).mpr (coords_injective hzu ▸ hz))
        have hev := hcont.preimage_mem_nhds
          ((hS.image continuous_coords).isClosed.isOpen_compl.mem_nhds hnot)
        filter_upwards [hOo.mem_nhds hu, hev] with w hw hw'
        have hwn := amb_sub_nonzero O hw
        obtain ⟨_, hwO⟩ := mem_amb.mp hw
        have : ∃ g ∈ memberList γ, lw f θ g (point w hwn) = 0 := by
          by_contra hcon
          push Not at hcon
          exact hw' ⟨_, hpos θ hθ γ hg.1 _ hwO hcon, (hval w hwn).symm⟩
        obtain ⟨g, hm, h0⟩ := this
        simp only [hH, Pi.zero_apply]
        rw [lift_apply _ hwn]
        unfold term prodW
        rw [ite_eq_left hg, List.prod_eq_zero (List.mem_map.mpr ⟨g, hm, h0⟩), mul_zero]
    · refine Or.inr fun θ _ => ?_
      filter_upwards [isOpen_nonzero.mem_nhds hun] with w hw
      simp only [hH, Pi.zero_apply]
      rw [lift_apply _ hw]
      unfold term
      rw [ite_eq_right hg]
  have hsm : ∀ θ ∈ trialRange, ∀ γ, ContDiffOn ℝ (⊤ : ℕ∞) (H θ γ) (amb O) := by
    intro θ hθ γ u hu
    refine ContDiffAt.contDiffWithinAt ?_
    have hun := amb_sub_nonzero O hu
    rcases key γ u hu with ⟨⟨_, hc⟩, heq⟩ | heq
    · have huΩ : u ∈ Ω γ := by
        obtain ⟨hn, hp⟩ := mem_amb.mp hc
        exact ⟨hu, mem_amb.mpr ⟨hn, hSD hp⟩⟩
      exact (((hes γ).contDiffAt ((hΩo γ).mem_nhds huΩ)).mul
        ((contDiffOn_QQ h hθ γ).contDiffAt (isOpen_nonzero.mem_nhds hun))).congr_of_eventuallyEq
        (heq θ hθ)
    · exact contDiffAt_const.congr_of_eventuallyEq (heq θ hθ)
  -- uniform bounds on unit vectors
  have hcoordsS : coords '' S ⊆ amb D := by
    rintro _ ⟨z, hz, rfl⟩
    exact coords_mem_amb (hSD hz)
  set P : d.Collection → Set (X ⊕ Y → Amb n) := fun γ =>
    units X Y n ∩ amb O ∩ Phi (trail γ) ⁻¹' amb S with hP
  have hPΩ : ∀ γ, P γ ⊆ Ω γ := fun γ u hu => by
    obtain ⟨hn, hp⟩ := mem_amb.mp hu.2
    exact ⟨hu.1.2, mem_amb.mpr ⟨hn, hSD hp⟩⟩
  have hPhi : JetBdd (fun γ : d.Collection => (Phi (trail γ) : (X ⊕ Y → Amb n) → _)) P :=
    ((jetBdd_Phi h (Fintype.card J * d.budget)).reindex
      fun γ : d.Collection => ⟨trail γ, length_trail γ⟩).mono fun γ u hu => hu.1.1
  have hAP : JetBdd (fun γ : d.Collection => A ∘ Phi (trail γ)) P := by
    have h1 : JetBdd (fun _ : Unit => A) (fun _ => coords '' S) :=
      jetBdd_finite (isOpen_amb hD) (hS.image continuous_coords) hcoordsS fun _ => hAs
    refine JetBdd.comp (h := fun _ => A) (V := fun _ => amb D) (T := fun _ => coords '' S)
      hΩo (fun _ => isOpen_amb hD)
      (fun γ => (contDiffOn_Phi h (trail γ)).1.mono fun u hu => amb_sub_nonzero O hu.1)
      (fun _ => hAs) (fun _ u hu => hu.2) hPΩ (fun γ u hu => ?_)
      (h1.reindex fun _ : d.Collection => ()) hPhi
    have hun := Phi_units (trail γ) hu.1.1
    have h2 : Phi (trail γ) u ∈ amb S := hu.2
    obtain ⟨hn, hp⟩ := mem_amb.mp h2
    exact ⟨_, hp, eq_coords_of_units hun⟩
  have hBP : JetBdd (fun _ : d.Collection => B) P := by
    have h1 : JetBdd (fun _ : Unit => B) (fun _ => coords '' K) :=
      jetBdd_finite (isOpen_amb (base_props h).domains.1) (hK.image continuous_coords)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact coords_mem_amb (hKc hz)) fun _ => hBs
    refine (h1.reindex fun _ : d.Collection => ()).mono fun γ u hu => ?_
    obtain ⟨hn, hp⟩ := mem_amb.mp hu.1.2
    exact ⟨_, hOK hp, eq_coords_of_units hu.1.1⟩
  have heP : JetBdd e P :=
    JetBdd.mul (f := fun γ => A ∘ Phi (trail γ)) (g := fun _ => B) hΩo
      (fun γ => hAs.comp ((contDiffOn_Phi h (trail γ)).1.mono fun u hu => amb_sub_nonzero O hu.1)
        fun u hu => hu.2)
      (fun γ => hBs.mono fun u hu => hOc hu.1) hPΩ hAP hBP
  have hprod : JetBdd (fun p : trialRange × d.Collection => fun u => e p.2 u * QQ f p.1.1 p.2 u)
      (fun p => P p.2) :=
    JetBdd.mul (f := fun p : trialRange × d.Collection => e p.2)
      (g := fun p => QQ f p.1.1 p.2) (U := fun p => Ω p.2) (fun p => hΩo p.2)
      (fun p => hes p.2)
      (fun p => (contDiffOn_QQ h p.1.2 p.2).mono fun u hu => amb_sub_nonzero O hu.1)
      (fun p => hPΩ p.2) (heP.reindex Prod.snd)
      ((jetBdd_QQ h).mono fun p u hu => hu.1.1)
  have hHu : JetBdd (fun p : trialRange × d.Collection => H p.1.1 p.2)
      (fun _ => units X Y n ∩ amb O) := by
    intro k
    obtain ⟨M, hM⟩ := hprod k
    refine ⟨max M 0, fun p u hu => ?_⟩
    rcases key p.2 u hu.2 with ⟨⟨_, hc⟩, heq⟩ | heq
    · rw [((heq p.1.1 p.1.2).iteratedFDeriv ℝ k).eq_of_nhds]
      exact (hM p u ⟨hu, hc⟩).trans (le_max_left _ _)
    · rw [((heq p.1.1 p.1.2).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero]
      simp
  -- a ball around the state
  have hW : IsOpen (nonzero X Y n ∩ unitDir ⁻¹' amb O) :=
    contDiffOn_unitDir.continuousOn.isOpen_inter_preimage isOpen_nonzero hOo
  have hv0 : coords r0 ∈ nonzero X Y n ∩ unitDir ⁻¹' amb O := by
    have h0 : unitDir (coords r0) = coords r0 := by
      rw [← coords_point _ (coords_mem_nonzero r0), point_coords]
    refine ⟨coords_mem_nonzero r0, ?_⟩
    change unitDir (coords r0) ∈ amb O
    rw [h0]
    exact coords_mem_amb hr0
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hv0)
  set U := Metric.ball (coords r0) ρ with hU
  have hUW : U ⊆ nonzero X Y n ∩ unitDir ⁻¹' amb O :=
    Metric.ball_subset_closedBall.trans hball
  have hUn : U ⊆ nonzero X Y n := fun u hu => (hUW hu).1
  have hUO : U ⊆ amb O := fun u hu => by
    have h1 : unitDir u ∈ amb O := (hUW hu).2
    obtain ⟨hn, hp⟩ := mem_amb.mp h1
    have hq : point (unitDir u) hn = point u (hUn hu) := coords_injective (by
      rw [coords_point, coords_point]
      funext z
      have h2 := unitDir_mem_units (hUn hu) z
      simp [unitDir, hat] at h2 ⊢
      simp [h2])
    exact mem_amb.mpr ⟨hUn hu, hq ▸ hp⟩
  have hHU : JetBdd (fun p : trialRange × d.Collection => H p.1.1 p.2) (fun _ => U) := by
    have hν : JetBdd (fun _ : trialRange × d.Collection =>
        (unitDir : (X ⊕ Y → Amb n) → _)) (fun _ => U) := by
      have h1 : JetBdd (fun _ : Unit => (unitDir : (X ⊕ Y → Amb n) → _))
          (fun _ => Metric.closedBall (coords r0) ρ) :=
        jetBdd_finite isOpen_nonzero (isCompact_closedBall _ _)
          (fun u hu => (hball hu).1) fun _ => contDiffOn_unitDir
      exact (h1.reindex fun _ : trialRange × d.Collection => ()).mono
        fun _ => Metric.ball_subset_closedBall
    have hc : JetBdd (fun p : trialRange × d.Collection => H p.1.1 p.2 ∘ unitDir)
        (fun _ => U) :=
      JetBdd.comp (U := fun _ => U) (V := fun _ => amb O)
        (T := fun _ => units X Y n ∩ amb O) (fun _ => Metric.isOpen_ball) (fun _ => hOo)
        (fun _ => contDiffOn_unitDir.mono hUn) (fun p => hsm p.1.1 p.1.2 p.2)
        (fun _ u hu => (hUW hu).2) (fun _ => subset_rfl)
        (fun _ u hu => ⟨unitDir_mem_units (hUn hu), (hUW hu).2⟩) hHu hν
    intro k
    obtain ⟨M, hM⟩ := hc k
    refine ⟨M, fun p u hu => ?_⟩
    have heq : H p.1.1 p.2 =ᶠ[𝓝 u] H p.1.1 p.2 ∘ unitDir := by
      filter_upwards [isOpen_nonzero.mem_nhds (hUn hu)] with w hw
      exact lift_unitDir _ hw
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hM p u hu
  -- differentiation under the integral
  have hHm : ∀ θ ∈ trialRange, ∀ u ∈ U, AEStronglyMeasurable (fun γ => H θ γ u) μ := by
    intro θ hθ u hu
    obtain ⟨hn, hp⟩ := mem_amb.mp (hUO hu)
    simp only [hH, lift_apply _ hn]
    exact hmeas θ hθ _ hp
  have hint : ∀ θ, (lift fun r => ∫ γ, term f E g0 θ γ r ∂μ) = fun u => ∫ γ, H θ γ u ∂μ := by
    intro θ
    funext u
    simp only [hH, lift, normalizedExtension, Function.comp_apply]
    split
    · rfl
    · simp
  have hdiff : ∀ θ ∈ trialRange, ∀ m : ℕ,
      ContDiffOn ℝ m (fun u => ∫ γ, H θ γ u ∂μ) U ∧
      (∀ γ, ∀ j ≤ m, AEStronglyMeasurable (fun _ : d.Collection =>
        iteratedFDeriv ℝ j (H θ γ) (coords r0)) μ) ∧
      AEStronglyMeasurable (fun γ => iteratedFDeriv ℝ m (H θ γ) (coords r0)) μ ∧
      iteratedFDeriv ℝ m (fun u => ∫ γ, H θ γ u ∂μ) (coords r0) =
        ∫ γ, iteratedFDeriv ℝ m (H θ γ) (coords r0) ∂μ := by
    intro θ hθ m
    have hs : ∀ γ, ContDiffOn ℝ m (H θ γ) U := fun γ =>
      ((hsm θ hθ γ).mono hUO).of_le (by exact_mod_cast le_top)
    have hj := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) μ m U (fun u γ => H θ γ u)
      Metric.isOpen_ball (hHm θ hθ) (Eventually.of_forall hs)
    obtain ⟨M, _, hM⟩ := hHU.upTo m
    have hp := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ m U (fun u γ => H θ γ u) (fun _ => M)
      Metric.isOpen_ball (integrable_const M) hj (Eventually.of_forall fun γ =>
        ⟨hs γ, fun u hu j hj => hM j hj (⟨θ, hθ⟩, γ) u hu⟩)
    have h0 : coords r0 ∈ U := Metric.mem_ball_self hρ
    exact ⟨hp.1, fun γ j _ => aestronglyMeasurable_const, hj _ h0 m le_rfl,
      ((hp.2 _ h0).1 m le_rfl).2⟩
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hρ, fun θ hθ => ?_, fun k => ?_⟩
  · rw [hint θ]
    exact contDiffOn_infty.mpr fun m => (hdiff θ hθ m).1
  have h0 : coords r0 ∈ U := Metric.mem_ball_self hρ
  obtain ⟨M, hM⟩ := hHU k
  have hc : ContinuousOn (fun θ => ∫ γ, iteratedFDeriv ℝ k (H θ γ) (coords r0) ∂μ)
      trialRange := by
    refine continuousOn_of_dominated (bound := fun _ => M)
      (fun θ hθ => (hdiff θ hθ k).2.2.1)
      (fun θ hθ => Eventually.of_forall fun γ => hM (⟨θ, hθ⟩, γ) _ h0)
      (integrable_const M) (Eventually.of_forall fun γ => ?_)
    rcases key γ _ (hUO h0) with ⟨⟨_, hcond⟩, heq⟩ | heq
    · have huΩ : coords r0 ∈ Ω γ := by
        obtain ⟨hn, hp⟩ := mem_amb.mp hcond
        exact ⟨hUO h0, mem_amb.mpr ⟨hn, hSD hp⟩⟩
      have hj : JetCont (fun θ u => e γ u * QQ f θ γ u) trialRange (coords r0) :=
        JetCont.mul (U := Ω γ) (hΩo γ) huΩ (fun _ _ => hes γ)
          (fun θ hθ => (contDiffOn_QQ h hθ γ).mono fun u hu => amb_sub_nonzero O hu.1)
          (jetCont_const _ _ _) (jetCont_QQ h γ (coords_mem_units r0))
      exact (hj k).congr fun θ hθ => ((heq θ hθ).iteratedFDeriv ℝ k).eq_of_nhds
    · refine (continuousOn_const (c := 0)).congr fun θ hθ => ?_
      rw [((heq θ hθ).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero]
      rfl
  refine hc.congr fun θ hθ => ?_
  change iteratedFDeriv ℝ k (lift fun r => ∫ γ, term f E g0 θ γ r ∂μ) (coords r0) = _
  rw [hint θ]
  exact (hdiff θ hθ k).2.2.2

end Props

end SigmaModel.HistoryTrial
